/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AdjointPotential
public import IsotropicDrift.Proofs.Fill.FieldStep
import IsotropicDrift.Foundations.Extension.MeanCenter
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# An explicit adjoint step on the annulus

The multiplication term is unchanged under adjunction. The remaining
term is the negative gradient of a scalar Neumann potential with
centered source, extended by zero outside the sampling annulus.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ}

/-- The scalar source before removing its constant part. -/
@[expose] noncomputable def fillAdjointSource (ξ : Vec d → ℝ) (Z : Vec d → Vec d) : Vec d → ℝ :=
  fun x => vecDot (classicalGradient ξ x) (Z x)

/-- The chosen scalar source solution, if the variational problem is soluble. -/
@[expose] noncomputable def fillScalarNeumannGrad (A : Set (Vec d)) (f : Vec d → ℝ) : Vec d → Vec d :=
  open scoped Classical in
  if h : ∃ u : H1Function A, IsWeakSolution u f 0 then h.choose.grad else 0

/-- The selected gradient is that of the chosen weak solution. -/
theorem fillScalarNeumannGrad_eq {A : Set (Vec d)} {f : Vec d → ℝ}
    (h : ∃ u : H1Function A, IsWeakSolution u f 0) : fillScalarNeumannGrad A f = h.choose.grad := by
  rw [fillScalarNeumannGrad, dite_eq_left h]

/-- A single adjoint field step in terms of its scalar Neumann correction. -/
@[expose] noncomputable def fillAnnularAdjointStep (A : Set (Vec d)) (ξ : Vec d → ℝ)
    (Z : Vec d → Vec d) : Vec d → Vec d :=
  let g := fillAdjointSource ξ Z
  let f := fun x => g x - integralAverage A g
  fun x => (1 - ξ x) • Z x - A.indicator (fillScalarNeumannGrad A f) x

/-- The uncentered adjoint source has the magnitude bound from the cutoff
gradient. -/
theorem fillAdjointSource_lp {A : Set (Vec d)} {p : ℝ≥0∞} {ξ : Vec d → ℝ}
    {Z : Vec d → Vec d} {K : ℝ}
    (hgrad : ∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ K) (hZ : VecMemLp p A Z) :
    MemLp (fillAdjointSource ξ Z) p (volumeOn A) ∧
      eLpNorm (fillAdjointSource ξ Z) p (volumeOn A) ≤ ENNReal.ofReal K * vecLpNorm p A Z := by
  have hm : AEMeasurable (fillAdjointSource ξ Z) (volumeOn A) := by
    change AEMeasurable (fun x => ∑ i, classicalGradient ξ x i * Z x i) (volumeOn A)
    have h := Finset.aemeasurable_sum Finset.univ fun (i : Fin d) _ =>
      (measurable_fderiv_apply_const ℝ ξ (basisVec i)).aemeasurable.mul (hZ i).aemeasurable
    convert h using 1
    funext x
    simp only [Finset.sum_apply, Pi.mul_apply, classicalGradient]
  have hpt (x : Vec d) : ‖fillAdjointSource ξ Z x‖ ≤ K * vecEuclideanNorm (Z x) := by
    rw [Real.norm_eq_abs]
    exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (hgrad x) (vecEuclideanNorm_nonneg _))
  have h := (show GradMemLpOn A p Z from hZ).memLp_vecEuclideanNorm
  have hf := (h.const_mul K).mono' hm.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨hf, ?_⟩
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable _ p
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact hpt x

private theorem fillAdjointStep_norm_of_gradient {A U : Set (Vec d)} {t : ℝ≥0∞}
    (ht : 1 ≤ t) {ξ : Vec d → ℝ} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hξ : Measurable ξ) (hR : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    {Z G : Vec d → Vec d} (hZ : VecMemLp t U Z) (hG : VecMemLp t A G) :
    let V := fun x => (1 - ξ x) • Z x - A.indicator G x
    VecMemLp t U V ∧ vecLpNorm t U V ≤ vecLpNorm t U Z + vecLpNorm t A G := by
  intro V
  have hQ (i : Fin d) : MemLp (fun x => A.indicator G x i) t (volumeOn U) := by
    have eq : (fun x => A.indicator G x i) = A.indicator (fun x => G x i) := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [eq, memLp_indicator_iff_restrict hA, Measure.restrict_restrict_of_subset hAU]
    exact hG i
  have hM : MemLp (fun x => 1 - ξ x) ⊤ (volumeOn U) := by
    apply memLp_top_of_bound (measurable_const.sub hξ).aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      change ‖1 - ξ x‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hR x).2)]
      exact sub_le_self _ (hR x).1
  have hmem : VecMemLp t U V := fun i => (hM.mul (hZ i)).sub (hQ i)
  have hAeq : (fun x => vecEuclideanNorm (A.indicator G x)) =
      A.indicator (fun x => vecEuclideanNorm (G x)) := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  have hV (x : Vec d) :
      vecEuclideanNorm (V x) ≤ vecEuclideanNorm (Z x) + vecEuclideanNorm (A.indicator G x) := by
    change vecEuclideanNorm ((1 - ξ x) • Z x - A.indicator G x) ≤ _
    rw [sub_eq_add_neg]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    rw [← neg_one_smul ℝ, vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_neg, abs_one, one_mul,
      abs_of_nonneg (sub_nonneg.mpr (hR x).2)]
    exact add_le_add_left (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (sub_le_self _ (hR x).1)) _
  refine ⟨hmem, ?_⟩
  have hn : vecLpNorm t U V ≤ eLpNorm
      (fun x => vecEuclideanNorm (Z x) + vecEuclideanNorm (A.indicator G x)) t (volumeOn U) := by
    apply eLpNorm_mono (GradMemLpOn.memLp_vecEuclideanNorm hmem).aestronglyMeasurable
    intro x
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
      Real.norm_of_nonneg (add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _))]
    exact hV x
  refine hn.trans ((eLpNorm_add_le ht).trans ?_)
  rw [hAeq, eLpNorm_indicator_eq_eLpNorm_restrict hA, Measure.restrict_restrict_of_subset hAU]
  rfl

/-- Outside its sampling ball the adjoint step leaves all values unchanged. -/
theorem fillAnnularAdjointStep_eq_self {A : Set (Vec d)} {ξ : Vec d → ℝ} {Z : Vec d → Vec d}
    {x : Vec d} (hx : x ∉ A) (hξ : ξ x = 0) :
    fillAnnularAdjointStep A ξ Z x = Z x := by
  simp only [fillAnnularAdjointStep, indicator_of_notMem hx, hξ, sub_zero, one_smul]

/-- The explicit adjoint step has a uniform (L^p) bound for finite
(pge2), with a scaled cutoff gradient bound. -/
theorem fillAnnularAdjointStep_high_norm (hd : 2 ≤ d) {a b p : ℝ}
    (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Vec d) {r : ℝ}, 0 < r →
      let A := roundAnnulus z (r * a) (r * b)
      let t := ENNReal.ofReal p
      ∀ (U : Set (Vec d)), A ⊆ U → volume U ≠ ⊤ →
      ∀ (ξ : Vec d → ℝ), Measurable ξ → (∀ x, ξ x ∈ Icc (0 : ℝ) 1) →
        (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ K / r) →
        ∀ (Z : Vec d → Vec d), VecMemLp t U Z →
          VecMemLp t U (fillAnnularAdjointStep A ξ Z) ∧
            vecLpNorm t U (fillAnnularAdjointStep A ξ Z) ≤ ENNReal.ofReal C * vecLpNorm t U Z := by
  obtain ⟨C, hC, hEst⟩ := annularAdjointPotential_high_bound hd ha hab hp
  refine ⟨1 + 2 * C * K, le_add_of_nonneg_right (by positivity), ?_⟩
  intro z r hr A t U hAU hU ξ hξ hRange hGrad Z hZ
  let g := fillAdjointSource ξ Z
  let f := fun x => g x - integralAverage A g
  have hA₀ : 0 < volume A := (isOpen_roundAnnulus ..).measure_pos volume
    (roundAnnulus_nonempty (by omega) z (mul_nonneg hr.le ha.le) (mul_lt_mul_of_pos_left hab hr))
  have hAtop := ne_top_of_le_ne_top hU (measure_mono hAU)
  let : IsFiniteMeasure (volumeOn A) := isFiniteMeasure_restrict.mpr hAtop
  have hmem : VecMemLp t A Z := fun i => (hZ i).mono_measure (Measure.restrict_mono_set volume hAU)
  have h2 : (2 : ℝ≥0∞) ≤ t := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  have h1 : 1 ≤ t := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans h2
  obtain ⟨hg, hgn⟩ := fillAdjointSource_lp hGrad hmem
  have hint : IntegrableOn g A := hg.integrable h1
  have hf : MemLp f t (volumeOn A) := hg.sub (memLp_const _)
  have hfn : eLpNorm f t (volumeOn A) ≤ 2 * eLpNorm g t (volumeOn A) := by
    simpa only [sub_zero] using Foundations.Extension.eLpNorm_sub_average_le_two 0
      ((by norm_num : (1 : ℝ) ≤ 2).trans hp) hA₀ hAtop hint
  have hEx := exists_annularAdjointPotential hd ha hab z hr (hf.mono_exponent h2)
    (meanZeroOn_sub_integralAverage hint hA₀ hAtop.lt_top)
  obtain ⟨hG, hGn⟩ := hEst z hr hEx.choose hEx.choose_spec hf
  have hform : fillAnnularAdjointStep A ξ Z = fun x => (1 - ξ x) • Z x - A.indicator hEx.choose.grad x := by
    change (fun x => (1 - ξ x) • Z x - A.indicator (fillScalarNeumannGrad A f) x) = _
    rw [fillScalarNeumannGrad_eq hEx]
  rw [hform]
  obtain ⟨hm, hn⟩ := fillAdjointStep_norm_of_gradient h1 (isOpen_roundAnnulus ..).measurableSet hAU
    hξ hRange hZ hG
  refine ⟨hm, hn.trans ?_⟩
  have hmono : vecLpNorm t A Z ≤ vecLpNorm t U Z :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hAU)
  have hcost : ENNReal.ofReal (C * r) * (2 * ENNReal.ofReal (K / r)) = ENNReal.ofReal (2 * C * K) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (mul_nonneg hC hr.le)]
    congr 1
    field_simp [hr.ne']
  calc
    _ ≤ vecLpNorm t U Z + ENNReal.ofReal (C * r) * (2 * (ENNReal.ofReal (K / r) * vecLpNorm t A Z)) :=
      add_le_add le_rfl (hGn.trans (mul_le_mul_right (hfn.trans (mul_le_mul_right hgn _)) _))
    _ = vecLpNorm t U Z + ENNReal.ofReal (2 * C * K) * vecLpNorm t A Z := by
      rw [← mul_assoc 2, ← mul_assoc, hcost]
    _ ≤ vecLpNorm t U Z + ENNReal.ofReal (2 * C * K) * vecLpNorm t U Z :=
      add_le_add le_rfl (mul_le_mul_right hmono _)
    _ = _ := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

end IsotropicDrift.Construction

end
