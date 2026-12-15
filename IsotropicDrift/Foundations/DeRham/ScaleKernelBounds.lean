/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.CancellationScales
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Off-diagonal regularity of the cancelled affine mixture

The derivative scale kernel has order zero. A compact profile forces the
scale to be at least the off-diagonal distance divided by a fixed length.
This gives the uniform first-slot kernel difference used for the adjoint
Calderón–Zygmund estimate in the skew-potential construction.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Spatial kernel of the truncated affine mixture. The factor (t^{-d})
is the source change-of-variables Jacobian, and (t^{-1}) is the time weight. -/
@[expose] noncomputable def affineScaleKernel {d : ℕ} (ε : ℝ)
    (k : Vec d → ℝ) (x z : Vec d) : ℝ :=
  ∫ t in Ioc ε 1, t⁻¹ ^ (d + 1) * k (x + t⁻¹ • (x - z))

private theorem affineScale_active_distance {d : ℕ} {k : Vec d → ℝ}
    {R M t : ℝ} (ht : 0 < t) {x z : Vec d}
    (hx : vecEuclideanNorm x ≤ R)
    (hk : ∀ y, k y ≠ 0 → vecEuclideanNorm y ≤ M)
    (hne : k (x + t⁻¹ • (x - z)) ≠ 0) :
    vecEuclideanNorm (x - z) ≤ t * (R + M) := by
  let y : Vec d := x + t⁻¹ • (x - z)
  have he : x - z = t • (y - x) := by
    rw [show y - x = t⁻¹ • (x - z) by dsimp only [y]; abel,
      smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [he, vecEuclideanNorm_smul, abs_of_pos ht]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  have h := vecEuclideanNorm_add_le y (-x)
  rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h
  exact h.trans (by linarith only [hk y hne, hx])

private theorem integrableOn_affineScale_integrand {d : ℕ} {k : Vec d → ℝ}
    (hk : Continuous k) {ε : ℝ} (hε : 0 < ε) (x z : Vec d) :
    IntegrableOn (fun t : ℝ => t⁻¹ ^ (d + 1) * k (x + t⁻¹ • (x - z))) (Ioc ε 1) := by
  have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc ε 1) :=
    continuousOn_id.inv₀ (fun _ ht => (hε.trans_le ht.1).ne')
  have h : ContinuousOn (fun t : ℝ => t⁻¹ ^ (d + 1) *
      k (x + t⁻¹ • (x - z))) (Icc ε 1) := by
    fun_prop
  exact (h.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem abs_affineScale_integrand_diff_le {d : ℕ} {k : Vec d → ℝ}
    {L t : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (ht' : t ≤ 1)
    (hk : ∀ u v, |k u - k v| ≤ L * vecEuclideanNorm (u - v))
    (x x' z : Vec d) :
    |t⁻¹ ^ (d + 1) * k (x + t⁻¹ • (x - z)) -
      t⁻¹ ^ (d + 1) * k (x' + t⁻¹ • (x' - z))| ≤
        (2 * L * vecEuclideanNorm (x - x')) * t ^ (-((d : ℝ) + 2)) := by
  have he : (x + t⁻¹ • (x - z)) - (x' + t⁻¹ • (x' - z)) = (1 + t⁻¹) • (x - x') := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hk _ _) (by positivity)).trans ?_
  rw [he, vecEuclideanNorm_smul, abs_of_nonneg (by positivity : 0 ≤ 1 + t⁻¹)]
  have h₁ : 1 + t⁻¹ ≤ 2 * t⁻¹ := by
    have hi := (one_le_inv₀ ht).2 ht'
    linarith only [hi]
  calc
    _ ≤ t⁻¹ ^ (d + 1) * (L * ((2 * t⁻¹) * vecEuclideanNorm (x - x'))) := by
      gcongr
      exact vecEuclideanNorm_nonneg _
    _ = _ := by
      have hpow : t ^ (-((d : ℝ) + 2)) = t⁻¹ ^ (d + 1) * t⁻¹ := by
        rw [Real.rpow_neg ht.le, show (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← inv_pow, show d + 2 = (d + 1) + 1 by omega, pow_succ]
      rw [hpow]
      ring

private theorem integral_Ioi_rpow_scale_le {d : ℕ} {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi a, t ^ (-((d : ℝ) + 2))) ≤ (a ^ (d + 1))⁻¹ := by
  have hlt : -((d : ℝ) + 2) < -1 := by linarith only [Nat.cast_nonneg (α := ℝ) d]
  rw [integral_Ioi_rpow_of_lt hlt ha,
    show -((d : ℝ) + 2) + 1 = -((d : ℝ) + 1) by ring,
    Real.rpow_neg ha.le, show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, neg_div_neg_eq]
  exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ d + 1 by omega))

/-- Away from the diagonal, the first-variable kernel difference has the
Calderón–Zygmund bound, uniformly over positive lower truncations. -/
theorem abs_affineScaleKernel_sub_left_le {d : ℕ} {k : Vec d → ℝ}
    (hkc : Continuous k) {ε L R M : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hD : 0 < R + M)
    (hk : ∀ y, k y ≠ 0 → vecEuclideanNorm y ≤ M)
    (hLip : ∀ u v, |k u - k v| ≤ L * vecEuclideanNorm (u - v))
    {x x' z : Vec d} (hx : vecEuclideanNorm x ≤ R) (hx' : vecEuclideanNorm x' ≤ R)
    (hz : 0 < vecEuclideanNorm (x - z))
    (hgap : 2 * vecEuclideanNorm (x - x') ≤ vecEuclideanNorm (x - z)) :
    |affineScaleKernel ε k x z - affineScaleKernel ε k x' z| ≤
      (2 * L * (2 * (R + M)) ^ (d + 1)) *
        vecEuclideanNorm (x - x') / vecEuclideanNorm (x - z) ^ (d + 1) := by
  let r := vecEuclideanNorm (x - z)
  let a := r / (2 * (R + M))
  let T : ℝ := 2 * L * vecEuclideanNorm (x - x')
  let g : ℝ → ℝ := fun t =>
    t⁻¹ ^ (d + 1) * k (x + t⁻¹ • (x - z)) -
      t⁻¹ ^ (d + 1) * k (x' + t⁻¹ • (x' - z))
  have ha : 0 < a := div_pos hz (by positivity)
  have hT : 0 ≤ T :=
    mul_nonneg (mul_nonneg (by norm_num) hL) (vecEuclideanNorm_nonneg _)
  have hminor : r / 2 ≤ vecEuclideanNorm (x' - z) := by
    have h := vecEuclideanNorm_add_le (x - x') (x' - z)
    rw [show x - x' + (x' - z) = x - z by abel] at h
    linarith only [h, hgap]
  have hcut : ∀ t ∈ Ioc ε 1, |g t| ≤ (Ici a).indicator
      (fun u => T * u ^ (-((d : ℝ) + 2))) t := by
    intro t ht
    have ht₀ := hε.trans ht.1
    by_cases hta : t ∈ Ici a
    · rw [indicator_of_mem hta]
      exact abs_affineScale_integrand_diff_le hL ht₀ ht.2 hLip x x' z
    · have hta' : t < a := lt_of_not_ge hta
      have hlow : t * (R + M) < r / 2 := by
        change t < r / (2 * (R + M)) at hta'
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * (R + M))).mp hta'
        linarith only [h]
      have hkle (w : Vec d) (hw : vecEuclideanNorm w ≤ R)
          (hwz : r / 2 ≤ vecEuclideanNorm (w - z)) :
          k (w + t⁻¹ • (w - z)) = 0 := by
        by_contra hne
        exact (not_le_of_gt hlow) (hwz.trans (affineScale_active_distance ht₀ hw hk hne))
      have hxz : r / 2 ≤ vecEuclideanNorm (x - z) := by change r / 2 ≤ r; linarith
      rw [indicator_of_notMem hta]
      simp only [g, hkle x hx hxz, hkle x' hx' hminor, mul_zero, sub_self, abs_zero, le_refl]
  have hg := (integrableOn_affineScale_integrand hkc hε x z).sub
    (integrableOn_affineScale_integrand hkc hε x' z)
  have hlt : -((d : ℝ) + 2) < -1 := by linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hi : IntegrableOn (fun t : ℝ => T * t ^ (-((d : ℝ) + 2))) (Ici a) := by
    rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
    exact (integrableOn_Ioi_rpow_of_lt hlt ha).const_mul _
  have hfull : Integrable ((Ici a).indicator (fun t : ℝ => T * t ^ (-((d : ℝ) + 2)))) :=
    hi.integrable_indicator measurableSet_Ici
  unfold affineScaleKernel
  rw [← integral_sub (integrableOn_affineScale_integrand hkc hε x z)
    (integrableOn_affineScale_integrand hkc hε x' z)]
  change |∫ t in Ioc ε 1, g t| ≤ _
  calc
    _ ≤ ∫ t in Ioc ε 1, |g t| := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := volume.restrict (Ioc ε 1)) g)
    _ ≤ ∫ t in Ioc ε 1, (Ici a).indicator (fun t => T * t ^ (-((d : ℝ) + 2))) t :=
      setIntegral_mono_on hg.norm hfull.integrableOn measurableSet_Ioc hcut
    _ ≤ ∫ t, (Ici a).indicator (fun t => T * t ^ (-((d : ℝ) + 2))) t :=
      setIntegral_le_integral hfull (ae_of_all _ (indicator_nonneg fun t ht =>
        mul_nonneg hT (Real.rpow_nonneg (ha.le.trans ht) _)))
    _ ≤ T * (a ^ (d + 1))⁻¹ := by
      rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_Ioi_rpow_scale_le ha) hT
    _ = _ := by
      dsimp only [a, r, T]
      rw [div_pow, inv_div]
      ring

end IsotropicDrift.Foundations.DeRham
