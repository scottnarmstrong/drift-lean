/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateRecords.Cores
public import IsotropicDrift.Proofs.UpdateStep7.Iterate
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Scales

/-!
# `p.update`, Step 7: the incoming bound at `ν = 0` (Section 11)

On `𝒢_{n+1}(z)`, for `Q_r(y) ⊆ Q_{R_{-1}}`, `w` the integer point nearest to `y`: either `𝒢_n(w)`
and (H4)(b) bounds `r ‖f_0‖_{L̲^{2d}(Q_r(y))}` (as `E'` misses `⋃𝒫_n ⊆ 𝒫_n^-`, (R1)), or
`Q_r(y) ⊆ B_{b_n}(w) ⊆ 𝒫_n^-` ((R6)), where `f_0 = 0`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateStep7

open IsotropicDrift.Construction UpdateRecords PDE

variable {d : ℕ}

/-- The Euclidean norm of a vector field with locally measurable components is a.e. strongly
measurable for the normalized measure of a set. -/
theorem aestronglyMeasurable_vecEuclideanNorm {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : ∀ i, AEStronglyMeasurable (fun x => F x i) (volume.restrict U)) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (F x))
      ((volume U)⁻¹ • volume.restrict U : Measure (Vec d)) := by
  have h : AEStronglyMeasurable F (volume.restrict U) :=
    (aemeasurable_pi_iff.mpr fun i => (hF i).aemeasurable).aestronglyMeasurable
  exact (continuous_vecEuclideanNorm.comp_aestronglyMeasurable h).smul_measure _

/-- The normalized norm of a vector field is bounded by that of a scalar function dominating the
Euclidean norm almost everywhere. -/
theorem vecAvgLpNorm_le_of_ae {q : ℝ≥0∞} {U : Set (Vec d)} {F : Vec d → Vec d} {g : Vec d → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (fun x => F x i) (volume.restrict U))
    (h : ∀ᵐ x ∂(volume : Measure (Vec d)), vecEuclideanNorm (F x) ≤ |g x|) :
    vecAvgLpNorm q U F ≤ avgLpNorm q U g := by
  unfold vecAvgLpNorm avgLpNorm
  refine eLpNorm_mono_ae (aestronglyMeasurable_vecEuclideanNorm hF) ?_
  have h' : ∀ᵐ x ∂(volume : Measure (Vec d)),
      ‖vecEuclideanNorm (F x)‖ ≤ ‖g x‖ := by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact hx
  exact Measure.ae_smul_measure (ae_restrict_of_ae h') _

/-- A function vanishing a.e. on `U` has zero normalized norm on `U`. -/
theorem avgLpNorm_eq_zero_of_ae {q : ℝ≥0∞} {U : Set (Vec d)} {f : Vec d → ℝ}
    (hU : MeasurableSet U) (h : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → f x = 0) : avgLpNorm q U f = 0 := by
  unfold avgLpNorm
  have h' : f =ᵐ[((volume U)⁻¹ • volume.restrict U : Measure (Vec d))] (0 : Vec d → ℝ) := by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_restrict_iff' hU]
    exact h
  rw [eLpNorm_congr_ae h', eLpNorm_zero]

theorem vecIndicator_compl_of_mem {A : Set (Vec d)} {F : Vec d → Vec d} {x : Vec d} (hx : x ∈ A) :
    vecIndicator Aᶜ F x = 0 := by
  simp [vecIndicator, hx]

theorem vecIndicator_compl_of_notMem {A : Set (Vec d)} {F : Vec d → Vec d} {x : Vec d}
    (hx : x ∉ A) : vecIndicator Aᶜ F x = F x := by
  simp [vecIndicator, hx]

theorem measurableSet_cube' (x : Vec d) (s : ℝ) : MeasurableSet (cube x s) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem isBounded_cube'' (x : Vec d) (s : ℝ) : Bornology.IsBounded (cube x s) :=
  (Metric.isBounded_Icc (fun i => x i - s / 2) (fun i => x i + s / 2)).subset
    fun _ hy => ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩

/-- **The incoming bound at `ν = 0`** (Section 11), on `𝒢_{n+1}(z)`: for every cube `Q_r(y) ⊆
Q_{R'}`, `R' ≤ 54 T`, `r ‖f_0‖_{L̲^{2d}(Q_r(y))} ≤ d_0 = 2 ε_n L^{-5/4}`, where `f_0 = 1_{E'} e_n`
(that is, `f_0` is a.e. `e_n` off `𝒫_n^- ∪ ⋃𝒟_n` and `0` there). -/
theorem incoming_zero {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ} (hF : Facts p)
    (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) {z : Fin d → ℤ}
    (hG : good p kit run (n + 1) z ω) {R' : ℝ} (hR' : R' ≤ 54 * p.S.r (n + 1))
    {f : Vec d → Vec d} (hfloc : ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f)
    (hf : f =ᵐ[volume] vecIndicator
      (((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪ holeUnion p (run.state n ω)))ᶜ
      ((run.state n ω).residual ω (p.S.m n))) (y : Vec d)
    (hy : cube y (substepScale p n 0) ⊆ cube (latticePoint z) R') :
    ENNReal.ofReal (substepScale p n 0) *
        vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n 0)) f ≤
      ENNReal.ofReal (substepD p n 0) := by
  classical
  have hr3 : 3 ≤ p.S.r n := three_le_r p.S n
  have hT3 : 3 ≤ p.S.r (n + 1) := three_le_r p.S (n + 1)
  have hd : 3 ≤ d := hF.dim
  rw [step7_substepScale_zero] at hy ⊢
  have hrpos : 0 < p.S.r n := by linarith only [hr3]
  have hyy : y ∈ cube y (p.S.r n) :=
    (mem_cube_iff_dist hrpos).mpr (by rw [dist_self]; linarith only [hrpos])
  have hw : dist (latticePoint (fun i => round (y i))) y ≤ 1 / 2 := dist_round_le y
  set w : Fin d → ℤ := fun i => round (y i) with hwdef
  have hfmeas : ∀ i, AEStronglyMeasurable (fun x => f x i)
      (volume.restrict (cube y (p.S.r n))) := fun i =>
    ((hfloc (closure (cube y (p.S.r n))) (isBounded_cube'' y _).isCompact_closure i).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)).aestronglyMeasurable
  have hnorm0 : vecEuclideanNorm (0 : Vec d) = 0 := vecEuclideanNorm_eq_zero_iff.mpr rfl
  have hq0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < 2 * d := by omega
    exact_mod_cast this.ne'
  by_cases hgood : good p kit run n w ω
  · -- the case `𝒢_n(w)`: (H4)(b)
    have hb := hInd.h4 ω hω w hgood
    unfold GoodEventBounds at hb
    obtain ⟨-, -, hb⟩ := hb
    have hcube : cube y (p.S.r n) ⊆ cube (latticePoint w) (4 * p.S.r n) := by
      intro x hx
      rw [mem_cube_iff_dist hrpos] at hx
      rw [mem_cube_iff_dist (by linarith only [hrpos])]
      have := dist_triangle x y (latticePoint w)
      rw [dist_comm y] at this
      linarith only [hx, this, hw, hr3]
    have hb := hb y hcube
    have hR1 := r1 hF hRun hInd ω
    have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), vecEuclideanNorm (f x) ≤
        |(pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending)ᶜ.indicator
          (fun y => vecEuclideanNorm ((run.state n ω).residual ω (p.S.m n) y)) x| := by
      filter_upwards [hf] with x hx
      by_cases hxm : x ∈ pendingMaterial (holes p (run.state n ω).labels)
          (run.state n ω).pending
      · have h1 : x ∈ (RepairCtx.ofRun p (good p kit run) run ω).mask n := hR1 hxm
        have h2 : f x = 0 := by
          rw [hx]
          exact vecIndicator_compl_of_mem (Or.inl h1)
        rw [h2, hnorm0]
        exact abs_nonneg _
      · rw [indicator_of_mem hxm]
        by_cases hxu : x ∈ (RepairCtx.ofRun p (good p kit run) run ω).mask n ∪
            holeUnion p (run.state n ω)
        · have h2 : f x = 0 := by
            rw [hx]
            exact vecIndicator_compl_of_mem hxu
          rw [h2, hnorm0]
          exact abs_nonneg _
        · have h2 : f x = (run.state n ω).residual ω (p.S.m n) x := by
            rw [hx]
            exact vecIndicator_compl_of_notMem hxu
          rw [h2, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    have h1 := vecAvgLpNorm_le_of_ae (q := ((2 * d : ℕ) : ℝ≥0∞)) (U := cube y (p.S.r n)) hfmeas hae
    calc ENNReal.ofReal (p.S.r n) * vecAvgLpNorm (2 * d : ℕ) (cube y (p.S.r n)) f
        ≤ ENNReal.ofReal (p.S.r n) * avgLpNorm (2 * d : ℕ) (cube y (p.S.r n))
          ((pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending)ᶜ.indicator
            fun y => vecEuclideanNorm ((run.state n ω).residual ω (p.S.m n) y)) :=
          mul_le_mul' le_rfl h1
      _ ≤ ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))) := hb
      _ ≤ ENNReal.ofReal (substepD p n 0) := by
          apply ENNReal.ofReal_le_ofReal
          rw [substepD]
          have h0 : 0 ≤ p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)) := by
            apply mul_nonneg
            · unfold ScaleParameters.eps
              exact div_nonneg (Real.rpow_nonneg hrpos.le _) (by norm_num)
            · refine Real.rpow_nonneg ?_ _
              unfold ScaleParameters.bigL
              exact div_nonneg (by positivity) hrpos.le
          linarith only [h0]
  · -- the case of a failure: `Q_r(y) ⊆ B_{b_n}(w) ⊆ 𝒫_n^-`, where `f_0 = 0`
    have hRpos : 0 < R' := by
      have h1 := hy hyy
      have h2 := h1 ⟨0, by omega⟩ (mem_univ _)
      linarith only [h2.1, h2.2, show (0:ℝ) ≤ |y ⟨0, by omega⟩ - latticePoint z ⟨0, by omega⟩| from
        abs_nonneg _]
    have hdyz : dist y (latticePoint z) < R' / 2 := (mem_cube_iff_dist hRpos).mp (hy hyy)
    have hwz : latticePoint w ∈ cube (latticePoint z) (57 * p.S.r (n + 1)) := by
      rw [mem_cube_iff_dist (by linarith only [hT3])]
      have := dist_triangle (latticePoint w) y (latticePoint z)
      linarith only [this, hw, hdyz, hR', hT3]
    have hmask : eBall (latticePoint w) ((RepairCtx.ofRun p (good p kit run) run ω).bRad n) ⊆
        (RepairCtx.ofRun p (good p kit run) run ω).mask n := by
      by_contra hnot
      exact hgood (r6 hF hRun hInd ω z hG w hwz hnot)
    have hsq : (1 : ℝ) ≤ Real.sqrt d := sqrt_one_le (by omega)
    have hcube : cube y (p.S.r n) ⊆ (RepairCtx.ofRun p (good p kit run) run ω).mask n := by
      refine Subset.trans (fun x hx => ?_) hmask
      rw [mem_cube_iff_dist hrpos] at hx
      have h1 := euclidean_le_sqrt_mul_dist x (latticePoint w)
      have h2 := dist_triangle x y (latticePoint w)
      rw [dist_comm y] at h2
      change vecEuclideanNorm (x - latticePoint w) <
        66 * Real.sqrt d * p.S.r n
      have h3 : dist x (latticePoint w) ≤ p.S.r n := by linarith only [hx, h2, hw, hr3]
      have h4 : Real.sqrt d * dist x (latticePoint w) ≤ Real.sqrt d * p.S.r n :=
        mul_le_mul_of_nonneg_left h3 (by linarith only [hsq])
      nlinarith only [h1, h4, hsq, hrpos]
    have hzero : avgLpNorm (2 * d : ℕ) (cube y (p.S.r n)) (fun x => vecEuclideanNorm (f x)) = 0 := by
      refine avgLpNorm_eq_zero_of_ae (measurableSet_cube' _ _) ?_
      filter_upwards [hf] with x hx hxU
      have h1 : x ∈ (RepairCtx.ofRun p (good p kit run) run ω).mask n := hcube hxU
      have h2 : f x = 0 := by
        rw [hx]
        exact vecIndicator_compl_of_mem (Or.inl h1)
      rw [h2, hnorm0]
    unfold vecAvgLpNorm
    rw [hzero, mul_zero]
    exact zero_le

end IsotropicDrift.Construction.UpdateStep7

end
