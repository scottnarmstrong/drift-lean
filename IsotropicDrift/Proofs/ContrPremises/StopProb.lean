/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.ContrTest
import IsotropicDrift.Proofs.ContrPremises.StopScales
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Proofs.ContractionStep.Tiles
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Probability.CapTail
import IsotropicDrift.Proofs.Probability.Separated
import IsotropicDrift.Foundations.DriftLimit.CubeTiling

/-!
# The stopping probability (`p.cstep#step4-mean`, Section 10)

`P[V stopped] ≤ E X_k(𝒜) ≤ r_n^{-7Υδ₁/8} ≤ ε_{n+1}/10³` for an integer-centered cube `V` of
side `H`, with `𝒜 = ℤ^d ∩ 2V` and `k = N_{n+8}`: Markov's inequality for the count of
`l.separated`, then (ii) and (iii) of `l.separated` with `u = n + 1`, `h = n`, and the
numerical comparison of `StopScales`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The lattice points of a cube form a finite set. -/
theorem exists_finset_lattice_cube (x : PDE.Vec d) (R : ℝ) :
    ∃ A : Finset (Fin d → ℤ), ∀ w, w ∈ A ↔ latticePoint w ∈ cube x R := by
  classical
  refine ⟨(Fintype.piFinset fun i => Finset.Icc ⌊x i - R / 2⌋ ⌈x i + R / 2⌉).filter
    fun w => latticePoint w ∈ cube x R, fun w => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨hl, hu⟩ := h i (Set.mem_univ i)
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · have : ⌊x i - R / 2⌋ ≤ ⌊(w i : ℝ)⌋ := Int.floor_mono hl.le
    rwa [Int.floor_intCast] at this
  · have : (w i : ℝ) ≤ ⌈x i + R / 2⌉ := hu.le.trans (Int.le_ceil _)
    exact_mod_cast this

/-- The side `H` of the contraction tiles is at most `T = r_{n+1}`. -/
theorem contrSide_le_stage_radius (p : ConstructionParams d) (n : ℕ) :
    contrSide p n ≤ p.S.r (n + 1) := by
  obtain ⟨h, _⟩ := contrSide_mul_odd p n
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  refine le_trans ?_ h.le
  exact le_mul_of_one_le_left hH.le (one_le_pow₀ (by norm_num))

/-- **`p.cstep#step4-mean`, stopping probability** (Section 10). For every integer-centered cube `V`
of side `H`, `P[V stopped] ≤ r_n^{-7Υδ₁/8} ≤ ε_{n+1}/10³`. The null-measurability of the failure
events is the measurability bookkeeping of `l.separated`(i) (it holds for the realization map by
`exists_fieldSigma_event`). -/
theorem stopped_prob_le (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run n →
      (IsLocalState p.Lam (p.S.m n) (12 * p.S.r n) (run.state n) ∧
        IsShiftCovariantState (run.state n) ∧ IsPermCovariantState (run.state n)) →
      (IsLocalEvents p.Lam (p.S.m n) (30 * p.S.r n) (good p kit run n) ∧
        IsCovariantEvents (good p kit run n)) →
      (∀ z, P {ω | ¬ good p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m n : ℝ) ^ 2)))) →
      (∀ z, densityMomentAt P (fun ω => (run.state n (X ω)).fields.rho) (p.K.upsilon p.α) z ≤
        ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α)) →
      (∀ w : Fin d → ℤ,
        NullMeasurableSet {ω | failure p run n (good p kit run n) w (X ω)} P) →
      ∀ y : Fin d → ℤ,
        P {ω | IsStopped p run n (good p kit run n) (latticePoint y) (X ω)} ≤
          ENNReal.ofReal
            (p.S.r n ^ (-(7 * (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8))) ∧
        ENNReal.ofReal (p.S.r n ^ (-(7 * (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8))) ≤
          ENNReal.ofReal (p.S.eps (n + 1) / 10 ^ 3) := by
  obtain ⟨C, hC⟩ := separated_failures hd
  refine ((hC.and_scales (fun K α S => ∀ n : ℕ,
      S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ S.eps (n + 1) / 10 ^ 3 ∧
      S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ 1)
    (fun K α _ => ⟨40, fun S hm n =>
      ⟨stop_exponent_le_eps_succ hd S hm n, stop_exponent_le_one hd S hm n⟩⟩)).mono ?_)
  intro p kit Ω _ P X ⟨hΘ, hΨ⟩ run n hRun hS hE hG hM hF y
  classical
  obtain ⟨hi, hii, hiii⟩ := hΨ run n hRun hS hE hG hM
  obtain ⟨A, hA⟩ := exists_finset_lattice_cube (latticePoint y) (2 * contrSide p n)
  obtain ⟨he, h1⟩ := hΘ n
  refine ⟨?_, ENNReal.ofReal_le_ofReal he⟩
  set k := p.S.capN (n + 8) with hk
  have hk1 : 1 ≤ k := capN_pos hd p.S (n + 8)
  by_cases hq : 0 ≤ failureBound C p n
  · have hmark := measure_isStopped_le_lintegral_count (P := P) (X := X) (p := p) (kit := kit)
      (run := run) (n := n) (x := latticePoint y) A (fun w hw => (hA w).2 hw)
      ((measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp_aemeasurable
        (aemeasurable_sepFailureCount A k hF))
    refine hmark.trans ((hii A k hk1).trans ?_)
    have hsub : ∀ w ∈ A, latticePoint w ∈ cube (latticePoint y) (61 * p.S.r (n + 1)) := by
      intro w hw
      refine DriftLimit.cube_subset_cube _ ?_ ((hA w).1 hw)
      have := contrSide_le_stage_radius p n
      have hr : 0 ≤ p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
      linarith only [this, hr]
    have h3 := hiii (n + 1) (by omega) (by omega) (by omega) A y hsub
    refine ENNReal.ofReal_le_ofReal ?_
    set x := (A.card : ℝ) * failureBound C p n with hx
    have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hq
    have hx1 : x ≤ 1 := h3.trans h1
    calc x ^ k / (k.factorial : ℝ) ≤ x ^ k :=
          div_le_self (by positivity) (by exact_mod_cast k.factorial_pos)
      _ ≤ x := pow_le_of_le_one hx0 hx1 (by omega)
      _ ≤ _ := h3
  · -- negative `q`: every failure event is null, and a stopped cube contains a failure site
    push Not at hq
    have hnull (w : Fin d → ℤ) : P {ω | failure p run n (good p kit run n) w (X ω)} = 0 := by
      have := (hi w).2
      rwa [ENNReal.ofReal_of_nonpos hq.le, nonpos_iff_eq_zero] at this
    have hsubset : {ω | IsStopped p run n (good p kit run n) (latticePoint y) (X ω)} ⊆
        ⋃ w ∈ A, {ω | failure p run n (good p kit run n) w (X ω)} := by
      intro ω ⟨W, hcard, hmem, _, hfail⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (hcard ▸ capN_pos hd p.S (n + 8))
      exact Set.mem_iUnion₂.mpr ⟨w, (hA w).2 (hmem w hw), hfail w hw⟩
    refine (measure_mono hsubset).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [hnull, Finset.sum_const_zero, zero_le]

end IsotropicDrift.Construction

end
