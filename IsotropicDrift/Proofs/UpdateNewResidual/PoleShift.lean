/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFlat
public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Proofs.UpdateWeights.CurrentField
import IsotropicDrift.Proofs.UpdateWeights.CurrentMollifier

/-!
# Moving the pole of the smooth current (Section 11)

`|S Φ_S(x - y) - S Φ_S(x' - y)| ≤ K S^{-d} |x - x'|`: the mollifier `Φ_S` has `|∇Φ_S| ≤ C S^{-d-1}`.
The change of pole costs `K S^{-d} |x - x'| ‖g‖_{L¹}` in `S Φ_S * g`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations.NewtonForms

variable {d : ℕ} {Φ : Vec d → ℝ}

/-- The Lipschitz bound of the kernel `S Φ_S(x - y)` in the pole `x`. -/
theorem newres_kernel_lip (hΦ : MollifierSpec Φ) (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {S : ℝ}, 0 < S → ∀ (x x' y : Vec d),
      |S * mollifierScaled Φ S (x - y) - S * mollifierScaled Φ S (x' - y)| ≤
        K * S ^ (-(d : ℝ)) * vecEuclideanNorm (x - x') := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_currentField_bounds hΦ hd
  refine ⟨d * C₀, by positivity, fun {S} hS x x' y => ?_⟩
  set f : Vec d → ℝ := fun w => S * mollifierScaled Φ S (x - w) with hf
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_const.mul ((contDiff_mollifierScaled hΦ S).comp (contDiff_const.sub contDiff_id))
  have hxc : x ∈ euclideanClosedBall x (2 * S) :=
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
      (by rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; positivity)
  have hgrad := (hbd hS x ⟨0, by omega⟩ x hxc).2.2.1
  set h : Vec d := x - x' with hh
  have hfy : S * mollifierScaled Φ S (x' - y) = f (y + h) := by
    simp only [hf, hh]; congr 2; abel
  have hfy0 : S * mollifierScaled Φ S (x - y) = f y := rfl
  rw [hfy, hfy0, abs_sub_comm]
  -- the segment
  set g : ℝ → ℝ := fun t => f (y + t • h) with hg
  have hderiv : ∀ t : ℝ, HasDerivAt g (fderiv ℝ f (y + t • h) h) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => y + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add y
    exact ((hfs.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t h1
  have hbound : ∀ t : ℝ, ‖fderiv ℝ f (y + t • h) h‖ ≤ d * C₀ * S ^ (-(d : ℝ)) * vecEuclideanNorm h := by
    intro t
    have hdec : ∀ L : Vec d →L[ℝ] ℝ, L h = ∑ j, h j * L (basisVec j) := by
      intro L
      conv_lhs => rw [← sum_smul_basisVec h]
      simp [map_sum]
    rw [hdec, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |h j * fderiv ℝ f (y + t • h) (basisVec j)|
        ≤ ∑ _j : Fin d, vecEuclideanNorm h * (C₀ * S ^ (-(d : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (abs_apply_le_vecEuclideanNorm h j) (hgrad j _) (abs_nonneg _)
            (vecEuclideanNorm_nonneg _)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := 1)
    (f' := fun t => fderiv ℝ f (y + t • h) h) (C := d * C₀ * S ^ (-(d : ℝ)) * vecEuclideanNorm h)
    (fun t _ => (hderiv t).hasDerivWithinAt) (fun t _ => hbound t) 1 ⟨zero_le_one, le_rfl⟩
  simpa [hg] using this

private theorem newres_kernel_integrable {S : ℝ} (hΦ : MollifierSpec Φ) (x : Vec d)
    {B' : Set (Vec d)} {g : Vec d → ℝ} (hg : Integrable g (volume.restrict B'))
    (hk0 : ∀ y ∉ B', mollifierScaled Φ S (x - y) = 0) (hB' : Bornology.IsBounded B') :
    Integrable (fun y => mollifierScaled Φ S (x - y) * g y) volume := by
  have hk : Continuous (fun y => mollifierScaled Φ S (x - y)) :=
    (contDiff_mollifierScaled hΦ S).continuous.comp (continuous_const.sub continuous_id)
  have hcs : HasCompactSupport (fun y => mollifierScaled Φ S (x - y)) :=
    HasCompactSupport.intro hB'.isCompact_closure fun y hy =>
      hk0 y fun hyB => hy (subset_closure hyB)
  obtain ⟨C, hC⟩ := hk.bounded_above_of_compact_support hcs
  have hint : IntegrableOn (fun y => mollifierScaled Φ S (x - y) * g y) B' volume :=
    hg.bdd_mul hk.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by simpa using hC y)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hint
  intro y hy
  by_contra hyB
  exact hy (by simp only [hk0 y hyB, zero_mul])

/-- **Moving the pole** (Section 11): `|S Φ_S * g (x) - S Φ_S * g (x')| ≤ K S^{-d} |x - x'| ‖g‖_{L¹(B')}`
when both kernels live in the bounded measurable set `B'`. -/
theorem newres_pole_shift (hΦ : MollifierSpec Φ) (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {S : ℝ}, 0 < S → ∀ (x x' : Vec d) {B' : Set (Vec d)},
      MeasurableSet B' → Bornology.IsBounded B' → ∀ {g : Vec d → ℝ},
      Integrable g (volume.restrict B') →
      (∀ y ∉ B', mollifierScaled Φ S (x - y) = 0) → (∀ y ∉ B', mollifierScaled Φ S (x' - y) = 0) →
      |S * (∫ y, mollifierScaled Φ S (x - y) * g y) - S * ∫ y, mollifierScaled Φ S (x' - y) * g y| ≤
        K * S ^ (-(d : ℝ)) * vecEuclideanNorm (x - x') * ∫ y in B', |g y| := by
  obtain ⟨K, hK, hlip⟩ := newres_kernel_lip hΦ hd
  refine ⟨K, hK, fun {S} hS x x' B' hB'm hB'b g hg hk0 hk0' => ?_⟩
  have i1 := newres_kernel_integrable hΦ x hg hk0 hB'b
  have i2 := newres_kernel_integrable hΦ x' hg hk0' hB'b
  have hset : ∀ (k : Vec d → ℝ), (∀ y ∉ B', k y * g y = 0) →
      ∫ y, k y * g y = ∫ y in B', k y * g y := fun k hk =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hk).symm
  have e1 := hset (fun y => mollifierScaled Φ S (x - y)) fun y hy => by rw [hk0 y hy, zero_mul]
  have e2 := hset (fun y => mollifierScaled Φ S (x' - y)) fun y hy => by rw [hk0' y hy, zero_mul]
  rw [e1, e2]
  have j1 : IntegrableOn (fun y => S * (mollifierScaled Φ S (x - y) * g y)) B' volume :=
    i1.integrableOn.const_mul S
  have j2 : IntegrableOn (fun y => S * (mollifierScaled Φ S (x' - y) * g y)) B' volume :=
    i2.integrableOn.const_mul S
  have hcomb : S * (∫ y in B', mollifierScaled Φ S (x - y) * g y) -
      S * ∫ y in B', mollifierScaled Φ S (x' - y) * g y =
      ∫ y in B', (S * mollifierScaled Φ S (x - y) - S * mollifierScaled Φ S (x' - y)) * g y := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub j1 j2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [hcomb, ← Real.norm_eq_abs]
  have hgabs : IntegrableOn (fun y => K * S ^ (-(d : ℝ)) * vecEuclideanNorm (x - x') * |g y|) B'
      volume := (hg.abs).const_mul _
  refine (norm_integral_le_of_norm_le hgabs (ae_restrict_of_forall_mem hB'm fun y _ => ?_)).trans
    (le_of_eq ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hlip hS x x' y) (abs_nonneg _)
  · rw [integral_const_mul]

end IsotropicDrift.Construction

end
