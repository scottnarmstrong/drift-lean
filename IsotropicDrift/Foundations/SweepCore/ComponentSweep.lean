/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.ComponentStage
import IsotropicDrift.Foundations.SweepCore.ObservedPotential
import IsotropicDrift.Foundations.SweepCore.ZeroBoundarySum
import IsotropicDrift.Foundations.SweepCore.Solenoidal
import IsotropicDrift.Foundations.SweepCore.Depth

import IsotropicDrift.Foundations.SweepCore.StageMeasurable

/-!
# The finite sweep on a component

The corrections at Section 8 can be accumulated separately in
each component of the sweep set because their supports are disjoint.
The iteration includes both exponents and preserves the same
supported Sobolev potential at every stage.
-/

public section

open MeasureTheory Set
open scoped ENNReal Function

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem zero_is_solenoidal : is_solenoidal (0 : Vec d → Vec d) := by
  intro φ
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero]

private theorem zero_isW10pMat {p : ℝ≥0∞} [Fact (1 ≤ p)] {W : Set (Vec d)} (hW : IsOpen W) :
    IsW10pMat p W 0 (fun _ _ _ => 0) := by
  have h := isW10pMat_sum (ι := Fin 0) (p := p) (Q := fun i => Fin.elim0 i)
    (D := fun i => Fin.elim0 i) hW (fun i => Fin.elim0 i)
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_def] using h

private theorem is_solenoidal_add {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F G : Vec d → Vec d} (hF : VecMemLp p univ F) (hG : VecMemLp p univ G)
    (hFs : is_solenoidal F) (hGs : is_solenoidal G) : is_solenoidal (fun x => F x + G x) := by
  let K : Fin 2 → Vec d → Vec d := ![F, G]
  have hm (i : Fin 2) : VecMemLp p univ (K i) := by
    fin_cases i
    · exact hF
    · exact hG
  have hs (i : Fin 2) : is_solenoidal (K i) := by
    fin_cases i
    · exact hFs
    · exact hGs
  simpa only [Fin.sum_univ_two, K, Matrix.cons_val_zero, Matrix.cons_val_one] using
    is_solenoidal_finsetSum Finset.univ hp (fun i _ => hm i) (fun i _ => hs i)

private theorem vecLpNorm_congr_ambient {p : ℝ≥0∞} (U : Set (Vec d)) {F G : Vec d → Vec d}
    (h : F =ᵐ[volume] G) : vecLpNorm p U F = vecLpNorm p U G :=
  eLpNorm_congr_ae (ae_restrict_of_ae (h.mono fun _ hx => congrArg vecEuclideanNorm hx))

/-- The current and skew potential accumulated after `k` generations,
starting with generation 9 as in Section 8. The component restriction
is implemented by the set `W` in the label sums. -/
@[expose] noncomputable def sweepIterate (n : ℕ) (Us : Set (Label d)) (VA W : Set (Vec d))
    (J : Vec d → Vec d) : ℕ → (Vec d → Vec d) × (Vec d → Mat d)
  | 0 => (0, 0)
  | k + 1 =>
    let HQ := sweepIterate n Us VA W J k
    let F := fun x => J x - HQ.1 x
    (fun x => HQ.1 x + sweepStageCurrent n (8 + (k + 1)) Us VA W F x,
      fun x => HQ.2 x + sweepStagePotential n (8 + (k + 1)) Us VA W F x)

/-- The current after each step has a measurable representative. -/
theorem measurable_sweepIterate_current (hd : 0 < d) {n : ℕ} {Us : Set (Label d)}
    {VA W : Set (Vec d)} (hU : IsHierarchy (n + 1) Us) (hBound : Bornology.IsBounded VA)
    {J : Vec d → Vec d} (hJ : Measurable J) (k : ℕ) :
    Measurable (sweepIterate n Us VA W J k).1 := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hS : (sweepStageLabels n (8 + (k + 1)) Us VA W).Finite :=
      (finite_sweep_labels hU hBound).subset (fun _ h => ⟨h.1, h.2.2.1⟩)
    have hStageM := measurable_sweepStageCurrent hd (fun β hb => (hU.1 β hb).1) hS (hJ.sub ih)
    exact ih.add hStageM

/-- The mathematical construction on one component of the sweep set,
including the (L^2) and (L^{2d}) estimate in (ii) at Section 8. -/
theorem exists_sweep_component_correction (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Us Vs : Set (Label d)),
      8 ≤ n → IsHierarchy (n + 1) Us → ballsSet Us ⊆ ballsSet Vs →
      AttachedClauseI (varthetaD d) (nominalList Us) →
      (∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs) →
      (∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
        Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius))) →
      ∀ {c : Vec d} {R : ℝ} {J : Vec d → Vec d} {VA : Set (Vec d)},
        IsActiveUnion Us Vs c R J VA → Bornology.IsBounded VA →
        ∀ (x : Vec d), let W := connectedComponentIn (sweepSet n Us VA) x
        ∀ {V : Set (Vec d)}, MeasurableSet V → VA ⊆ V →
          ∀ {F : Vec d → Vec d}, Measurable F → VecMemLp (2 * d : ℕ) V F → IsDivFreeOn V F →
          let H := (sweepIterate n Us VA W F (n - 7)).1
          let Q := (sweepIterate n Us VA W F (n - 7)).2
          ∃ DQ : Fin d → Fin d → Vec d → Vec d,
            VecMemLp (2 * d : ℕ) univ H ∧ is_solenoidal H ∧
            IsW10pMat (2 * d : ℕ) W Q DQ ∧ (∀ y, IsSkew (Q y)) ∧
            (∀ y ∉ W, H y = 0 ∧ ∀ i k, DQ i k y = 0) ∧ colDiv DQ =ᵐ[volume] H ∧
            (∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
              vecLpNorm p W (fun y => F y - H y) ≤
                ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ (2 : ℕ))) *
                  vecLpNorm p (W \ ballsSet Us) F) := by
  obtain ⟨K, hK, hstage⟩ := exists_component_stage (d := d) (by omega)
  obtain ⟨C, hC, hdepth⟩ := sweep_depth_le d hd K hK
  refine ⟨C, hC, ?_⟩
  intro n Us Vs hn hU hUV hAttach hContain hSep c R J₀ VA hAct hBound x W V hV hVA J hJm hJ hJsol
      Hfin Qfin
  let P : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)
  have hp : 1 ≤ P := by dsimp [P]; exact_mod_cast (show 1 ≤ 2 * d by omega)
  let : Fact (1 ≤ P) := ⟨hp⟩
  let A := higherUnion (nominalList Us)
  let L : ℝ≥0∞ := 1 + ENNReal.ofReal (K * (muStage d n)⁻¹)
  have hW : IsOpen W := (isOpen_sweepSet Us VA).connectedComponentIn
  have h8 : A 8 = ballsSet Us := by
    change higherUnion (nominalList Us) 8 = ballsSet Us
    rw [higherUnion_nominalList]
    congr 1
    ext β
    exact ⟨fun h => h.1, fun h => ⟨h, (hU.1 β h).2.1⟩⟩
  have hlast : A (n + 1) = ∅ := by
    change higherUnion (nominalList Us) (n + 1) = ∅
    rw [higherUnion_nominalList]
    apply subset_empty_iff.mp
    intro y hy
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hy
    obtain ⟨hm, _⟩ := mem_iUnion.mp hβ
    exact ((not_lt_of_ge (hU.1 β hm.1).2.2) hm.2).elim
  have hrun (k : ℕ) (hk : k ≤ n - 7) :
      let H := (sweepIterate n Us VA W J k).1
      let Q := (sweepIterate n Us VA W J k).2
      ∃ DQ : Fin d → Fin d → Vec d → Vec d,
        VecMemLp P univ H ∧ is_solenoidal H ∧ IsW10pMat P W Q DQ ∧
        (∀ y, IsSkew (Q y)) ∧ (∀ y ∉ W, H y = 0 ∧ ∀ i j, DQ i j y = 0) ∧
        colDiv DQ =ᵐ[volume] H ∧
        (∀ p ∈ ({2, P} : Set ℝ≥0∞), vecLpNorm p (W \ A (8 + k)) (fun y => J y - H y) ≤
          L ^ k * vecLpNorm p (W \ ballsSet Us) J) := by
    induction k with
    | zero =>
      refine ⟨fun _ _ _ => 0, fun _ => MemLp.zero, zero_is_solenoidal, zero_isW10pMat hW,
        ?_, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, ?_, ?_⟩
      · intro y
        change IsSkew (0 : Mat d)
        simp only [IsSkew, Matrix.transpose_zero, neg_zero]
      · apply Filter.Eventually.of_forall
        intro y
        change colDiv (fun _ _ _ => 0) y = 0
        funext j
        simp only [colDiv, Pi.zero_apply, Finset.sum_const_zero]
      · intro q _
        rw [Nat.add_zero, h8, pow_zero, one_mul]
        change vecLpNorm q (W \ ballsSet Us) (fun y => J y - 0) ≤ _
        simp only [sub_zero, le_refl]
    | succ k ih =>
      let H := (sweepIterate n Us VA W J k).1
      let Q := (sweepIterate n Us VA W J k).2
      obtain ⟨DQ, hH, hHs, hQ, hQsk, hQoff, hD, hN⟩ := ih (by omega)
      have hHlp (i : Fin d) : MemLp (fun y => H y i) P volume := by
        simpa only [Measure.restrict_univ] using hH i
      let F := fun y => J y - H y
      have hHm : Measurable H := measurable_sweepIterate_current (by omega) hU hBound hJm k
      have hFm : Measurable F := hJm.sub hHm
      have hF : VecMemLp P V F := fun i => (hJ i).sub ((hHlp i).restrict V)
      have hFsol : IsDivFreeOn V F := isDivFreeOn_sub_ambient hp hJ hH hJsol hHs
      let G := sweepStageCurrent n (8 + (k + 1)) Us VA W F
      let T := sweepStagePotential n (8 + (k + 1)) Us VA W F
      obtain ⟨DT, hG, hGs, hT, hTsk, hToff, hDT, hStep⟩ :=
        hstage n Us Vs hU hUV hAttach hContain hSep hAct hBound x (8 + (k + 1))
          (by omega) hV hVA hFm hF hFsol
      refine ⟨fun i j y => DQ i j y + DT i j y, ?_,
        is_solenoidal_add hp hH hG hHs hGs, isW10pMat_add hW hQ hT,
        fun y => isSkew_add (hQsk y) (hTsk y), ?_, ?_, ?_⟩
      · intro i
        exact (hH i).add (hG i)
      · intro y hy
        refine ⟨?_, fun i j => ?_⟩
        · change H y + G y = 0
          rw [show H y = 0 from (hQoff y hy).1, show G y = 0 from (hToff y hy).1, add_zero]
        · change DQ i j y + DT i j y = 0
          rw [(hQoff y hy).2 i j, (hToff y hy).2 i j, add_zero]
      · rw [colDiv_add]
        filter_upwards [hD, hDT] with y h₁ h₂
        rw [h₁, h₂]
        rfl
      · intro q hq
        have hEq : 8 + (k + 1) - 1 = 8 + k := by omega
        have h := hStep q hq
        change vecLpNorm q (W \ A (8 + (k + 1))) (fun y => F y - G y) ≤
          L * vecLpNorm q (W \ A (8 + (k + 1) - 1)) F at h
        rw [hEq] at h
        have hFW : (fun y => J y - (H y + G y)) =ᵐ[volume] fun y => F y - G y := by
          apply Filter.Eventually.of_forall
          intro y
          change J y - (H y + G y) = J y - H y - G y
          abel
        change vecLpNorm q (W \ A (8 + (k + 1))) (fun y => J y - (H y + G y)) ≤ _
        rw [vecLpNorm_congr_ambient _ hFW]
        exact h.trans ((mul_le_mul_right (hN q hq) L).trans_eq (by rw [pow_succ', mul_assoc]))
  obtain ⟨DQ, hH, hHs, hQ, hQsk, hQoff, hD, hN⟩ := hrun (n - 7) le_rfl
  refine ⟨DQ, hH, hHs, hQ, hQsk, hQoff, hD, ?_⟩
  intro p hpm
  have h := hN p hpm
  rw [show 8 + (n - 7) = n + 1 by omega, hlast, sdiff_empty] at h
  refine h.trans (mul_le_mul_left ?_ _)
  have hA : 0 ≤ K * (muStage d n)⁻¹ := by
    unfold muStage
    have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    positivity
  have hL : L = ENNReal.ofReal (1 + K * (muStage d n)⁻¹) := by
    unfold L
    rw [ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
  rw [hL, ← ENNReal.ofReal_pow (add_nonneg zero_le_one hA)]
  exact ENNReal.ofReal_le_ofReal (hdepth n hn)

end IsotropicDrift.Foundations.SweepCore
