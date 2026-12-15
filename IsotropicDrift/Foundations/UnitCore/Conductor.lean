/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.Principal
import IsotropicDrift.Foundations.CapacityCutoff.Potential
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# The potential of a closed conductor

For the potential in Section 13, solve on the closed Hilbert
subspace of zero-trace functions vanishing almost everywhere on the conductor.
The cutoff supplies the affine lift.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift
open scoped RoughDrift

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} {B G : Set (Vec d)}

private noncomputable def restrictL2 (hGB : G ⊆ B) : ScalarLp B 2 →L[ℝ] ScalarLp G 2 := by
  let hm : volumeOn G ≤ volumeOn B := Measure.restrict_mono_set _ hGB
  let T (f : ScalarLp B 2) : ScalarLp G 2 := ((Lp.memLp f).mono_measure hm).toLp f
  have hT (f : ScalarLp B 2) : T f =ᵐ[volumeOn G] f :=
    ((Lp.memLp f).mono_measure hm).coeFn_toLp
  refine LinearMap.mkContinuous
    { toFun := T
      map_add' := fun f g => ?_
      map_smul' := fun c f => ?_ } 1 fun f => ?_
  · apply Lp.ext
    filter_upwards [hT (f + g), hT f, hT g,
      ae_mono hm (Lp.coeFn_add f g), Lp.coeFn_add (T f) (T g)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, h₅]
    exact congrArg₂ (· + ·) h₂.symm h₃.symm
  · apply Lp.ext
    filter_upwards [hT (c • f), hT f,
      ae_mono hm (Lp.coeFn_smul c f), Lp.coeFn_smul c (T f)] with x h₁ h₂ h₃ h₄
    change T (c • f) x = ((c • T f : ScalarLp G 2) : Vec d → ℝ) x
    rw [h₁, h₃, h₄]
    exact congrArg (c • ·) h₂.symm
  · change ‖T f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hm)

private theorem restrictL2_toH10HilbertGraph (hB : IsOpen B) (hGB : G ⊆ B)
    (w : H10Function B) :
    restrictL2 hGB (h10Value hB (toH10HilbertGraph hB w)) =ᵐ[volumeOn G] w.toFun := by
  let hm : volumeOn G ≤ volumeOn B := Measure.restrict_mono_set _ hGB
  let f := h10Value hB (toH10HilbertGraph hB w)
  have h₁ : restrictL2 hGB f =ᵐ[volumeOn G] f :=
    ((Lp.memLp f).mono_measure hm).coeFn_toLp
  have h₂ : f =ᵐ[volumeOn G] w.toFun := by
    rw [show f = _ from h10Value_toH10HilbertGraph hB w]
    exact ae_mono hm w.toH1Function.memL2.coeFn_toLp
  exact h₁.trans h₂

private theorem exists_laxMilgram_on_submodule {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (V : Submodule ℝ X) (hV : IsClosed (V : Set X))
    {P : X →L[ℝ] X →L[ℝ] ℝ} (hP : IsCoercive P) (a : X) :
    ∃ z : V, ∀ v : V, P z v = -P a v := by
  let : CompleteSpace V := hV.completeSpace_coe
  let j := V.subtypeL
  let Q : V →L[ℝ] V →L[ℝ] ℝ := P.bilinearComp j j
  have hQ : IsCoercive Q := by
    obtain ⟨c, hc, h⟩ := hP
    exact ⟨c, hc, fun v => h (j v)⟩
  let L : V →L[ℝ] ℝ := -(P a).comp j
  let E := hQ.continuousLinearEquivOfBilin
  let z := E.symm ((toDual ℝ V).symm L)
  refine ⟨z, fun v => ?_⟩
  change Q z v = L v
  rw [← hQ.continuousLinearEquivOfBilin_apply, show E z = _ from E.apply_symm_apply _,
    toDual_symm_apply]

/-- For any lift equal to one on the conductor, the capacitary equation in
Section 13, has a solution with trace zero on the outer domain.
The equation holds against all zero-trace tests vanishing on the conductor. -/
theorem exists_conductor_potential (hd : 3 ≤ d) (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    (hGB : G ⊆ B) {A : CoeffField d} {κ M : ℝ} (hκ : 0 < κ)
    (hA : IsBoundedCoercive A B κ M) (ξ : H10Function B)
    (hξ : ∀ᵐ x ∂volumeOn G, ξ x = 1) :
    ∃ p : H10Function B,
      (∀ᵐ x ∂volumeOn G, p x = 1) ∧
      (∀ v : H10Function B, (∀ᵐ x ∂volumeOn G, v x = 0) →
        ∫ x in B, vecDot (matVecMul (A x) (p.grad x)) (v.grad x) = 0) ∧
      ∀ᵐ x ∂volumeOn B, p x ∈ Icc (0 : ℝ) 1 := by
  let R := (restrictL2 hGB).comp (h10Value hB)
  let V := R.ker
  let j := V.subtypeL
  let P := principalForm hB hA
  let zξ := toH10HilbertGraph hB ξ
  obtain ⟨z, hz⟩ := exists_laxMilgram_on_submodule V R.isClosed_ker
    (isCoercive_principalForm hd hB hBb hκ hA) zξ
  obtain ⟨w, hw⟩ := exists_toH10HilbertGraph hB (j z)
  have hwG : ∀ᵐ x ∂volumeOn G, w x = 0 := by
    have hh := restrictL2_toH10HilbertGraph hB hGB w
    rw [hw, show restrictL2 hGB (h10Value hB (j z)) = 0 from z.property] at hh
    filter_upwards [hh, Lp.coeFn_zero (α := Vec d) (E := ℝ) (p := 2) (μ := volumeOn G)] with x hx hy
    exact hx.symm.trans hy
  let p := h10Sub ξ (h10Sub (h10Sub w w) w)
  have hpval (x : Vec d) : p x = ξ x + w x := by
    change ξ x - (w x - w x - w x) = _
    ring
  have hpgrad (x : Vec d) : p.grad x = ξ.grad x + w.grad x := by
    change ξ.grad x - (w.grad x - w.grad x - w.grad x) = _
    abel
  have hpG : ∀ᵐ x ∂volumeOn G, p x = 1 := by
    filter_upwards [hξ, hwG] with x hx hy
    rw [hpval, hx, hy, add_zero]
  have heq (v : H10Function B) (hv : ∀ᵐ x ∂volumeOn G, v x = 0) :
      ∫ x in B, vecDot (matVecMul (A x) (p.grad x)) (v.grad x) = 0 := by
    let zv := toH10HilbertGraph hB v
    have hvV : zv ∈ V := by
      apply Lp.ext
      filter_upwards [restrictL2_toH10HilbertGraph hB hGB v, hv,
        Lp.coeFn_zero (α := Vec d) (E := ℝ) (p := 2) (μ := volumeOn G)] with x hx hy hzero
      exact hx.trans (hy.trans hzero.symm)
    have h := hz ⟨zv, hvV⟩
    change P (j z) zv = -(P zξ zv) at h
    rw [← hw] at h
    simp only [P, principalForm, ContinuousLinearMap.comp_apply, h10Gradient_toH10HilbertGraph,
      principalIntoDual_apply, zξ, zv] at h
    have h₁ := integrableOn_vecDot_of_memVectorL2On
      (hA.memVectorL2On_matVecMul ξ.gradMemL2) v.gradMemL2
    have h₂ := integrableOn_vecDot_of_memVectorL2On
      (hA.memVectorL2On_matVecMul w.gradMemL2) v.gradMemL2
    calc
      _ = ∫ x in B, vecDot (matVecMul (A x) (ξ.grad x)) (v.grad x) +
          vecDot (matVecMul (A x) (w.grad x)) (v.grad x) := by
        congr 1
        funext x
        rw [hpgrad]
        change vecDot ((A x).mulVec (ξ.grad x + w.grad x)) (v.grad x) = _
        rw [Matrix.mulVec_add]
        simp only [vecDot, matVecMul_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      _ = 0 := by rw [integral_add h₁ h₂, h, add_neg_cancel]
  exact ⟨p, hpG, heq, CapacityCutoff.potential_ae_mem_Icc hd hB hBb.measure_lt_top.ne
    hA hκ p hpG heq⟩

end IsotropicDrift.Foundations.UnitCore
