/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchB.Energy
import IsotropicDrift.Foundations.PatchB.Holder
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.RoughGradient.Embedding
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev

/-!
# Uniqueness of the unit-trace solution (Section 11), the analytic core

If two `H¹` solutions `u, u'` of `∇·(𝐜ᵗ∇u + u 1_D 𝐯) = 0` have the same unit trace, then
`z = u - u' ∈ H¹₀(B)` gives `Q = ∫ ∇z·𝐜ᵗ∇z = -∫_D z 𝐯·∇z`. With the Sobolev inequality on `D ⊆ E`,
Hölder's inequality, and the floor `λ` of `𝐜` on `E`, `λ ‖∇z‖²_{L²(E)} ≤ Q ≤ Λ w ‖∇z‖²_{L²(E)}`;
if `Λ w < λ` then `∇z = 0` and, as `z ∈ H¹₀`, `z = 0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE RoughDrift

variable {d : ℕ}

private theorem vecDot_flux_sub (A : Mat d) (a b F F' g : Vec d) :
    vecDot (matVecMul A a + F) g - vecDot (matVecMul A b + F') g =
      vecDot (matVecMul A (a - b)) g + vecDot (F - F') g := by
  simp only [vecDot, matVecMul, Pi.add_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
    sub_mul, add_mul, Finset.sum_add_distrib]
  ring

/-- Uniqueness of the unit-trace solution when `Λ ‖𝐯‖_{L^{2d}(D)} |D|^{1/(2d)} < λ`. -/
theorem unique_of_energy (hd : 3 ≤ d) {B E D : Set (Vec d)} (hDm : MeasurableSet D)
    (hDE : D ⊆ E) (hEB : E ⊆ B) (hBfin : volume B ≠ ⊤)
    {A : Vec d → Mat d} {μ Mc lam Λ : ℝ} (hμ : 0 < μ) (hA : IsBoundedCoercive A B μ Mc)
    (hfloor : ∀ᵐ x ∂volume.restrict E, ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (A x) v)) (hΛ : 0 ≤ Λ)
    (hSob : ∀ z : H10Function B,
      (eLpNorm z.toFun (sobolevTwoStar d) (volume.restrict D)).toReal ≤
        Λ * (vecLpNorm 2 E z.grad).toReal)
    {vv : Vec d → Vec d} (hvv : VecMemLp (2 * d : ℕ) D vv)
    (hsmall : Λ * ((vecLpNorm (2 * d : ℕ) D vv).toReal *
      (volume D).toReal ^ (1 / (2 * (d : ℝ)))) < lam)
    {u u' : Vec d → ℝ} {Du Du' : Vec d → Vec d}
    (hu : IsDirichletSolution B A (vecIndicator D (fun x => u x • vv x)) (fun _ => 0)
      (fun _ => 1) (fun _ => 0) u Du)
    (hu' : IsDirichletSolution B A (vecIndicator D (fun x => u' x • vv x)) (fun _ => 0)
      (fun _ => 1) (fun _ => 0) u' Du') :
    u' =ᵐ[volume.restrict B] u ∧ Du' =ᵐ[volume.restrict B] Du := by
  obtain ⟨-, -, -, huL2, hDuL2, huw, hWu, hequ⟩ := hu
  obtain ⟨-, -, -, hu'L2, hDu'L2, hu'w, hWu', hequ'⟩ := hu'
  obtain ⟨z, hz1, hz2⟩ := exists_h10_of_isW10pIn (isW10pIn_comb hWu hWu' (-1))
  have hzu : ∀ᵐ x ∂volume.restrict B, z.toFun x = u x - u' x := by
    filter_upwards [hz1] with x hx
    rw [hx]
    ring
  have hzg : ∀ᵐ x ∂volume.restrict B, z.grad x = Du x - Du' x := by
    filter_upwards [hz2] with x hx
    rw [hx]
    simp only [sub_zero, neg_smul, one_smul]
    abel
  obtain ⟨i1, -, e1⟩ := hequ z
  obtain ⟨j1, -, e2⟩ := hequ' z
  simp only [zero_mul, integral_zero] at e1 e2
  have hDB : D ⊆ B := hDE.trans hEB
  have hDfin : volume D ≠ ⊤ := ((measure_mono hDB).trans_lt hBfin.lt_top).ne
  have hgE : MemVectorL2On B z.grad := z.toH1Function.gradMemL2
  have hP1 : IntegrableOn (fun x => vecDot (matVecMul (A x) (z.grad x)) (z.grad x)) B :=
    integrableOn_vecDot_of_memVectorL2On (hA.memVectorL2On_matVecMul hgE) hgE
  have hdiff : ∀ᵐ x ∂volume.restrict B,
      vecDot (matVecMul (A x) (Du x) + vecIndicator D (fun y => u y • vv y) x) (z.grad x) -
        vecDot (matVecMul (A x) (Du' x) + vecIndicator D (fun y => u' y • vv y) x) (z.grad x) =
      vecDot (matVecMul (A x) (z.grad x)) (z.grad x) +
        vecDot (vecIndicator D (fun y => z.toFun y • vv y) x) (z.grad x) := by
    filter_upwards [hzu, hzg] with x h1 h2
    rw [vecDot_flux_sub, ← h2]
    congr 2
    by_cases hx : x ∈ D
    · simp only [vecIndicator, hx, ite_true, h1, sub_smul]
    · simp [vecIndicator, hx]
  have hP2 : IntegrableOn
      (fun x => vecDot (vecIndicator D (fun y => z.toFun y • vv y) x) (z.grad x)) B := by
    refine ((i1.sub j1).sub hP1).congr ?_
    filter_upwards [hdiff] with x hx
    simp only [Pi.sub_apply]
    linarith only [hx]
  have hQ : ∫ x in B, vecDot (matVecMul (A x) (z.grad x)) (z.grad x) =
      -∫ x in B, vecDot (vecIndicator D (fun y => z.toFun y • vv y) x) (z.grad x) := by
    have h0 := integral_sub i1 j1
    rw [e1, e2, sub_zero, integral_congr_ae hdiff, integral_add hP1 hP2] at h0
    linarith only [h0]
  obtain ⟨hlow1, hlow2⟩ := form_lower_bound hEB hμ hA hfloor hgE
  have hzLp : MemLp z.toFun (sobolevTwoStar d) (volume.restrict D) :=
    (memLp_iff.mpr ((eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd z).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        hgE.memLp_vecEuclideanNorm.eLpNorm_lt_top))).mono_measure
      (Measure.restrict_mono_set _ hDB)
  have hgD : VecMemLp 2 D z.grad := fun i =>
    (hgE i).mono_measure (Measure.restrict_mono_set _ hDB)
  have hP2eq : ∫ x in B, vecDot (vecIndicator D (fun y => z.toFun y • vv y) x) (z.grad x) =
      ∫ x in D, vecDot (z.toFun x • vv x) (z.grad x) := by
    have hfun : (fun x => vecDot (vecIndicator D (fun y => z.toFun y • vv y) x) (z.grad x)) =
        D.indicator (fun x => vecDot (z.toFun x • vv x) (z.grad x)) := by
      funext x
      by_cases hx : x ∈ D <;> simp [vecIndicator, hx, vecDot]
    rw [hfun, setIntegral_indicator hDm, inter_eq_right.mpr hDB]
  have hHold := abs_integral_smul_dot_le hd hDm hDfin hzLp hvv hgD
  have hgEE : MemVectorL2On E z.grad := fun i =>
    (hgE i).mono_measure (Measure.restrict_mono_set _ hEB)
  have haD : (vecLpNorm 2 D z.grad).toReal ≤ (vecLpNorm 2 E z.grad).toReal :=
    ENNReal.toReal_mono hgEE.memLp_vecEuclideanNorm.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hDE))
  have hs := hSob z
  have hs0 : 0 ≤ (eLpNorm z.toFun (sobolevTwoStar d) (volume.restrict D)).toReal :=
    ENNReal.toReal_nonneg
  have ha0 : 0 ≤ (vecLpNorm 2 E z.grad).toReal := ENNReal.toReal_nonneg
  have haD0 : 0 ≤ (vecLpNorm 2 D z.grad).toReal := ENNReal.toReal_nonneg
  have hw0 : 0 ≤ (vecLpNorm (2 * d : ℕ) D vv).toReal *
      (volume D).toReal ^ (1 / (2 * (d : ℝ))) :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hup : |∫ x in D, vecDot (z.toFun x • vv x) (z.grad x)| ≤
      Λ * ((vecLpNorm (2 * d : ℕ) D vv).toReal * (volume D).toReal ^ (1 / (2 * (d : ℝ)))) *
        (vecLpNorm 2 E z.grad).toReal ^ 2 := by
    refine hHold.trans ?_
    calc _ ≤ (Λ * (vecLpNorm 2 E z.grad).toReal) *
          ((vecLpNorm (2 * d : ℕ) D vv).toReal * (volume D).toReal ^ (1 / (2 * (d : ℝ)))) *
            (vecLpNorm 2 E z.grad).toReal := by gcongr
      _ = _ := by ring
  have hQup : ∫ x in B, vecDot (matVecMul (A x) (z.grad x)) (z.grad x) ≤
      Λ * ((vecLpNorm (2 * d : ℕ) D vv).toReal * (volume D).toReal ^ (1 / (2 * (d : ℝ)))) *
        (vecLpNorm 2 E z.grad).toReal ^ 2 := by
    rw [hQ, hP2eq]
    exact (neg_le_abs _).trans hup
  have ha2 : (vecLpNorm 2 E z.grad).toReal ^ 2 ≤ 0 := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    nlinarith only [mul_pos (sub_pos.mpr hsmall) hneg, hlow1, hQup]
  have hQ0 : ∫ x in B, vecDot (matVecMul (A x) (z.grad x)) (z.grad x) ≤ 0 := by
    have : (vecLpNorm 2 E z.grad).toReal ^ 2 = 0 := le_antisymm ha2 (sq_nonneg _)
    rw [this, mul_zero] at hQup
    exact hQup
  have hb2 : (vecLpNorm 2 B z.grad).toReal ^ 2 ≤ 0 := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    nlinarith only [mul_pos hμ hneg, hlow2, hQ0]
  have hint0 : ∫ x in B, vecNormSq (z.grad x) = 0 := by
    rw [← sq_toReal_vecLpNorm_two hgE]
    exact le_antisymm hb2 (sq_nonneg _)
  have hnn : 0 ≤ᵐ[volume.restrict B] fun x => vecNormSq (z.grad x) :=
    Filter.Eventually.of_forall fun x => vecNormSq_nonneg _
  have hgrad0 : ∀ᵐ x ∂volume.restrict B, z.grad x = 0 := by
    have := (integral_eq_zero_iff_of_nonneg_ae hnn
      (integrableOn_vecDot_of_memVectorL2On hgE hgE)).mp hint0
    filter_upwards [this] with x hx
    exact vecNormSq_eq_zero hx
  have hnormLp : ‖z.toH1Function.gradMemL2.toHilbertVectorLp‖ = 0 := by
    have h := setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp hgE
    rw [hint0] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h.symm
  have hz0 := ae_eq_zero_of_grad_norm_zero hd z hnormLp
  refine ⟨?_, ?_⟩
  · filter_upwards [hzu, hz0] with x h1 h2
    have : z.toFun x = 0 := h2
    linarith only [h1, this]
  · filter_upwards [hzg, hgrad0] with x h1 h2
    have : Du x - Du' x = 0 := h1 ▸ h2
    exact (sub_eq_zero.mp this).symm

end IsotropicDrift.Foundations.PatchB

end
