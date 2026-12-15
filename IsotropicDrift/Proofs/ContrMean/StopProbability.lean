/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Proofs.ContractionStep2.Realization
import IsotropicDrift.Proofs.Probability.CapTail
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.DriftLimit.CubeTiling

/-! # The probability of stopping (Section 10)

`P[V stopped] ≤ E X_k(𝒜) ≤ q^k / k! ≤ q` with `𝒜 = ℤ^d ∩ 2V`, `k = N_{n+8}` and
`q = r_n^{-7Υδ₁/8}`, from `l.separated`(ii),(iii). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction.ContrMean

variable {d : ℕ}

private theorem finite_lattice_points (x : PDE.Vec d) (R : ℝ) :
    ∃ A : Finset (Fin d → ℤ), ∀ w, w ∈ A ↔ latticePoint w ∈ cube x R := by
  classical
  let B : Finset (Fin d → ℤ) := Fintype.piFinset fun i =>
    Finset.Icc ⌊x i - R / 2⌋ ⌈x i + R / 2⌉
  refine ⟨B.filter fun w => latticePoint w ∈ cube x R, fun w => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hw
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  obtain ⟨h1, h2⟩ := hw i (mem_univ i)
  exact ⟨Int.cast_le.mp ((Int.floor_le _).trans h1.le),
    Int.cast_le.mp (h2.le.trans (Int.le_ceil _))⟩

/-- The stopping probability, from the separated-failure count of `l.separated`. -/
theorem stopped_probability_le (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d} {n : ℕ}
    (hEnv : IsRandomEnvironment a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {C : ℝ}
    (hFail : ∀ w : Fin d → ℤ,
      MeasurableSet[realSigmaOn p.Lam (p.S.m n) (cube (latticePoint w) (60 * p.S.r n))]
        {ω : RealSpace d p.Lam | failure p run n (good p kit run n) w ω.1})
    (hCount : ∀ (A : Finset (Fin d → ℤ)) (k : ℕ), 1 ≤ k →
      ∫⁻ ω, (sepFailureCount p kit run n k A (realize a bs ω) : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (((A.card : ℝ) * failureBound C p n) ^ k / k.factorial))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hCard : ∀ (A : Finset (Fin d → ℤ)) (z : Fin d → ℤ),
      (∀ w ∈ A, latticePoint w ∈ cube (latticePoint z) (61 * p.S.r (n + 1))) →
      (A.card : ℝ) * failureBound C p n ≤ q)
    (hgap : 2 * contrSide p n ≤ 61 * p.S.r (n + 1)) (y : Fin d → ℤ) :
    P {ω | IsStopped p run n (good p kit run n) (latticePoint y) (realize a bs ω)} ≤
      ENNReal.ofReal q := by
  classical
  obtain ⟨A, hA⟩ := finite_lattice_points (latticePoint y) (2 * contrSide p n)
  have hcap : 1 ≤ p.S.capN (n + 8) := capN_pos hd p.S (n + 8)
  have hnull (w : Fin d → ℤ) :
      NullMeasurableSet {ω | failure p run n (good p kit run n) w (realize a bs ω)} P := by
    obtain ⟨G, hG, hGeq⟩ := exists_fieldSigma_event_ae_eq hReal (hFail w)
    have hG' := (Foundations.fieldSigma_le hEnv _ _) _ hG
    exact hG'.nullMeasurableSet.congr hGeq
  have hmeas := aemeasurable_sepFailureCount (P := P) (X := realize a bs) (p := p) (kit := kit)
    (run := run) (h := n) A (p.S.capN (n + 8)) hnull
  have h1 := measure_isStopped_le_lintegral_count (p := p) (kit := kit) (run := run) (n := n)
    (x := latticePoint y) (P := P) (X := realize a bs) A (fun w hw => (hA w).mpr hw)
    ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0∞))).comp_aemeasurable hmeas)
  have hbig : ∀ w ∈ A, latticePoint w ∈ cube (latticePoint y) (61 * p.S.r (n + 1)) :=
    fun w hw => DriftLimit.cube_subset_cube _ hgap ((hA w).mp hw)
  have hc := hCard A y hbig
  by_cases hfb : failureBound C p n < 0
  · -- with a negative bound no single failure has positive probability
    have hmeas1 := aemeasurable_sepFailureCount (P := P) (X := realize a bs) (p := p)
      (kit := kit) (run := run) (h := n) A 1 hnull
    have h2 : P {ω | IsStopped p run n (good p kit run n) (latticePoint y) (realize a bs ω)} ≤
        ∫⁻ ω, (sepFailureCount p kit run n 1 A (realize a bs ω) : ℝ≥0∞) ∂P := by
      refine meas_le_lintegral₀ ((measurable_from_nat
        (f := fun k : ℕ => (k : ℝ≥0∞))).comp_aemeasurable hmeas1) fun ω h => ?_
      obtain ⟨W, hcard, hmem, -, hfail⟩ := h
      obtain ⟨w, hw⟩ : W.Nonempty := Finset.card_pos.mp (hcard ▸ hcap)
      have : 0 < sepFailureCount p kit run n 1 A (realize a bs ω) := by
        refine Finset.card_pos.mpr ⟨{w}, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr
            ((hA w).mpr (hmem w hw)), Finset.card_singleton w⟩, fun u hu v hv huv => ?_,
          fun u hu => ?_⟩⟩
        · rw [Finset.mem_singleton] at hu hv
          exact (huv (hu.trans hv.symm)).elim
        · rw [Finset.mem_singleton.mp hu]
          exact hfail w hw
      change (1 : ℝ≥0∞) ≤ (sepFailureCount p kit run n 1 A (realize a bs ω) : ℝ≥0∞)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this.ne'
    refine h2.trans ((hCount A 1 le_rfl).trans ?_)
    rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hfb.le
  have hc0 : 0 ≤ (A.card : ℝ) * failureBound C p n :=
    mul_nonneg (Nat.cast_nonneg _) (not_lt.mp hfb)
  refine h1.trans ((hCount A _ hcap).trans (ENNReal.ofReal_le_ofReal ?_))
  have hfac : (1 : ℝ) ≤ (p.S.capN (n + 8)).factorial := by
    exact_mod_cast Nat.factorial_pos _
  calc ((A.card : ℝ) * failureBound C p n) ^ p.S.capN (n + 8) /
        (p.S.capN (n + 8)).factorial
      ≤ ((A.card : ℝ) * failureBound C p n) ^ p.S.capN (n + 8) :=
        div_le_self (pow_nonneg hc0 _) hfac
    _ ≤ q ^ p.S.capN (n + 8) := pow_le_pow_left₀ hc0 hc _
    _ ≤ q := pow_le_of_le_one hq0 hq1 (Nat.one_le_iff_ne_zero.mp hcap)

end IsotropicDrift.Construction.ContrMean

end
