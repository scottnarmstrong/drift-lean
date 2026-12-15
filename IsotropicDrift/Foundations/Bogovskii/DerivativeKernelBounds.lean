/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Off-diagonal bounds in the derivative kernel

The change from segment time to ray distance expresses a derivative
using the corresponding coordinate derivative of the centre density.
The bounds keep the multiplier separate, so they apply to truncations.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Scalar ray integral of a centre density. For the derivative of a
scalar affine average the exponent is the dimension minus one. -/
@[expose] noncomputable def scalarRayIntegral {d : ℕ} (n : ℕ)
    (b : ℝ → ℝ) (g : Vec d → ℝ) (x z : Vec d) : ℝ :=
  ∫ v in Ioi (0 : ℝ), b v * (1 + v) ^ n * g (x + v • (x - z))

private theorem scalarRayIntegrand_eq_zero {d : ℕ} {g : Vec d → ℝ} {c x z : Vec d}
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hg : ∀ y ∉ euclideanBall c R, g y = 0)
    (hx : x ∈ euclideanBall c R) (hxz : q ≤ vecEuclideanNorm (x - z))
    {v : ℝ} (hv : 2 * R / q < v) :
    g (x + v • (x - z)) = 0 := by
  apply hg
  intro hy
  have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
  have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
  have hv' : 0 ≤ v := (div_nonneg (by positivity) hq.le).trans hv.le
  have htri := vecEuclideanNorm_add_le (x + v • (x - z) - c) (-(x - c))
  rw [show x + v • (x - z) - c + -(x - c) = v • (x - z) by abel,
    vecEuclideanNorm_smul, abs_of_nonneg hv', vecEuclideanNorm_neg] at htri
  have hb := mul_le_mul_of_nonneg_left hxz hv'
  have hfar := (div_lt_iff₀ hq).mp hv
  linarith only [hx', hy', htri, hb, hfar]

private theorem scalarRayIntegral_eq_integral_Ioc {d : ℕ} {g : Vec d → ℝ}
    {c x z : Vec d} {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hg : ∀ y ∉ euclideanBall c R, g y = 0)
    (hx : x ∈ euclideanBall c R) (hxz : q ≤ vecEuclideanNorm (x - z))
    (n : ℕ) (b : ℝ → ℝ) :
    scalarRayIntegral n b g x z =
      ∫ v in Ioc (0 : ℝ) (2 * R / q), b v * (1 + v) ^ n * g (x + v • (x - z)) := by
  unfold scalarRayIntegral
  let L := 2 * R / q
  let F : ℝ → ℝ := fun v => b v * (1 + v) ^ n * g (x + v • (x - z))
  have hEq : EqOn F ((Ioc 0 L).indicator F) (Ioi 0) := by
    intro v hv
    by_cases h : v ≤ L
    · exact (indicator_of_mem (show v ∈ Ioc 0 L from ⟨hv, h⟩) F).symm
    · rw [indicator_of_notMem (fun hv' => h hv'.2)]
      dsimp only [F]
      rw [scalarRayIntegrand_eq_zero hR hq hg hx hxz (lt_of_not_ge h), mul_zero]
  change (∫ v in Ioi (0 : ℝ), F v) = ∫ v in Ioc (0 : ℝ) L, F v
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (fun _ h => h.1)]

private theorem integrableOn_scalarRayIntegrand {d : ℕ} {g : Vec d → ℝ}
    (hg : Continuous g) {b : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ v > 0, |b v| ≤ 1)
    (n : ℕ) (x z : Vec d) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (fun v => b v * ((1 + v) ^ n * g (x + v • (x - z)))) (Ioc 0 L) := by
  have hcont : Continuous (fun v : ℝ => (1 + v) ^ n * g (x + v • (x - z))) := by fun_prop
  have hint : IntegrableOn (fun v : ℝ => (1 + v) ^ n * g (x + v • (x - z))) (Ioc 0 L) :=
    (hcont.continuousOn.intervalIntegrable_of_Icc hL).1
  exact hint.bdd_mul hb.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc
    (fun v hv => by simpa only [Real.norm_eq_abs] using hb₁ v hv.1))

private theorem abs_setIntegral_le_mul_of_bound {L B : ℝ} (hL : 0 ≤ L) {F : ℝ → ℝ}
    (hInt : IntegrableOn F (Ioc 0 L)) (hB : ∀ v ∈ Ioc 0 L, |F v| ≤ B) :
    |∫ v in Ioc (0 : ℝ) L, F v| ≤ L * B := by
  calc
    |∫ v in Ioc (0 : ℝ) L, F v| ≤ ∫ v in Ioc (0 : ℝ) L, |F v| :=
      by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ ≤ ∫ _ in Ioc (0 : ℝ) L, B :=
      setIntegral_mono_on hInt.norm (integrableOn_const (by simp [Real.volume_Ioc]))
        measurableSet_Ioc hB
    _ = L * B := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hL, smul_eq_mul]

private theorem abs_mul_rayWeight_le {b : ℝ → ℝ} (hb : ∀ v > 0, |b v| ≤ 1)
    {L v a B : ℝ} (hL : 1 ≤ L) (hv : v ∈ Ioc 0 L) (ha : |a| ≤ B) (n : ℕ) :
    |b v * (1 + v) ^ n * a| ≤ (2 * L) ^ n * B := by
  have hvL : 1 + v ≤ 2 * L := by linarith only [hL, hv.2]
  have hv0 : 0 ≤ 1 + v := by have := hv.1; positivity
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hv0 n)]
  refine mul_le_mul ?_ ha (abs_nonneg _) (by positivity)
  calc
    _ ≤ 1 * (2 * L) ^ n :=
      mul_le_mul (hb _ hv.1) (pow_le_pow_left₀ hv0 hvL _) (by positivity) zero_le_one
    _ = _ := one_mul _

/-- A finite ray cutoff gives a pointwise bound even on the diagonal. -/
theorem abs_scalarRayIntegral_le_of_weight_support {d : ℕ} {g : Vec d → ℝ}
    (hgc : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {b : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ v > 0, |b v| ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hbL : ∀ v > L, b v = 0)
    (n : ℕ) (x z : Vec d) :
    |scalarRayIntegral n b g x z| ≤ L * ((1 + L) ^ n * M) := by
  unfold scalarRayIntegral
  let F (v : ℝ) := b v * (1 + v) ^ n * g (x + v • (x - z))
  have hcut : EqOn F ((Ioc 0 L).indicator F) (Ioi 0) := by
    intro v hv
    by_cases h : v ≤ L
    · exact (indicator_of_mem (show v ∈ Ioc 0 L from ⟨hv, h⟩) F).symm
    · rw [indicator_of_notMem (fun hv' => h hv'.2)]
      simp only [F, hbL v (lt_of_not_ge h), zero_mul]
  change |∫ v in Ioi (0 : ℝ), F v| ≤ _
  rw [setIntegral_congr_fun measurableSet_Ioi hcut, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (fun _ h => h.1)]
  have hInt : IntegrableOn F (Ioc 0 L) := by
    simpa only [F, mul_assoc] using integrableOn_scalarRayIntegrand hgc hb hb₁ n x z hL
  apply abs_setIntegral_le_mul_of_bound hL hInt
  intro v hv
  have hv₀ : 0 ≤ 1 + v := by have := hv.1; positivity
  have hvL : 1 + v ≤ 1 + L := add_le_add_right hv.2 1
  dsimp only [F]
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hv₀ n)]
  refine mul_le_mul ?_ (hM _) (abs_nonneg _) (by positivity)
  calc
    _ ≤ 1 * (1 + L) ^ n :=
      mul_le_mul (hb₁ _ hv.1) (pow_le_pow_left₀ hv₀ hvL _) (by positivity) zero_le_one
    _ = _ := one_mul _

/-- Scalar ray kernels are jointly measurable with measurable weights
and continuous density. -/
theorem measurable_scalarRayIntegral {d : ℕ} {g : Vec d → ℝ}
    (hgc : Continuous g) (n : ℕ) {b : ℝ → ℝ} (hb : Measurable b) :
    Measurable (Function.uncurry (scalarRayIntegral n b g)) := by
  let F (q : (Vec d × Vec d) × ℝ) := b q.2 * (1 + q.2) ^ n *
    g (q.1.1 + q.2 • (q.1.1 - q.1.2))
  have hm : Measurable F := by unfold F; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

private theorem rayScale_eq (n : ℕ) (R q B : ℝ) :
    (2 * R / q) * ((2 * (2 * R / q)) ^ n * B) =
      (2 : ℝ) ^ n * (2 * R) ^ (n + 1) * B / q ^ (n + 1) := by
  simp only [mul_pow, pow_succ (2 * R) n, pow_succ q n, div_eq_mul_inv, mul_inv]
  ring

/-- The size bound with a positive lower bound on the source separation.
For exponent dimension minus one this gives the kernel of order minus
the dimension. -/
theorem abs_scalarRayIntegral_le {d : ℕ} {g : Vec d → ℝ} (hgc : Continuous g)
    {c x z : Vec d} {R q M : ℝ} (hR : 0 < R) (hq : 0 < q) (hqR : q ≤ 2 * R)
    (hg : ∀ y ∉ euclideanBall c R, g y = 0) (hM : ∀ y, |g y| ≤ M)
    (hx : x ∈ euclideanBall c R) (hxz : q ≤ vecEuclideanNorm (x - z))
    (n : ℕ) {b : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ v > 0, |b v| ≤ 1) :
    |scalarRayIntegral n b g x z| ≤
      (2 : ℝ) ^ n * (2 * R) ^ (n + 1) * M / q ^ (n + 1) := by
  let L := 2 * R / q
  have hL : 1 ≤ L := (le_div_iff₀ hq).mpr (by simpa only [one_mul] using hqR)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  rw [scalarRayIntegral_eq_integral_Ioc hR hq hg hx hxz]
  have hInt : IntegrableOn (fun v => b v * (1 + v) ^ n * g (x + v • (x - z))) (Ioc 0 L) := by
    simpa only [mul_assoc] using integrableOn_scalarRayIntegrand hgc hb hb₁ n x z hL0
  calc
    _ ≤ L * ((2 * L) ^ n * M) :=
      abs_setIntegral_le_mul_of_bound hL0 hInt
        (fun v hv => abs_mul_rayWeight_le hb₁ hL hv (hM _) n)
    _ = _ := rayScale_eq n R q M

private theorem rayPoint_dist_le {d : ℕ} (x x' z z' : Vec d) {v : ℝ} (hv : 0 ≤ v) :
    vecEuclideanNorm (x + v • (x - z) - (x' + v • (x' - z'))) ≤
      (1 + v) * (vecEuclideanNorm (x - x') + vecEuclideanNorm (z - z')) := by
  rw [show x + v • (x - z) - (x' + v • (x' - z')) =
      (1 + v) • (x - x') + v • (-(z - z')) by
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, vecEuclideanNorm_neg,
    abs_of_nonneg (by positivity : 0 ≤ 1 + v), abs_of_nonneg hv, mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith : v ≤ 1 + v)
    (vecEuclideanNorm_nonneg (z - z'))) _

/-- The joint difference bound with a common lower bound on the two
separations. Perturbing one endpoint at a time gives the estimates for
both the kernel and its transpose. -/
theorem abs_scalarRayIntegral_sub_le {d : ℕ} {g : Vec d → ℝ} (hgc : Continuous g)
    {c x x' z z' : Vec d} {R q M : ℝ} (hR : 0 < R) (hq : 0 < q) (hqR : q ≤ 2 * R)
    (hg : ∀ y ∉ euclideanBall c R, g y = 0) (hM₀ : 0 ≤ M)
    (hM : ∀ y y', |g y - g y'| ≤ M * vecEuclideanNorm (y - y'))
    (hx : x ∈ euclideanBall c R) (hx' : x' ∈ euclideanBall c R)
    (hxz : q ≤ vecEuclideanNorm (x - z)) (hxz' : q ≤ vecEuclideanNorm (x' - z'))
    (n : ℕ) {b : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ v > 0, |b v| ≤ 1) :
    |scalarRayIntegral n b g x z - scalarRayIntegral n b g x' z'| ≤
      (2 : ℝ) ^ (n + 1) * (2 * R) ^ (n + 2) * (M *
        (vecEuclideanNorm (x - x') + vecEuclideanNorm (z - z'))) / q ^ (n + 2) := by
  let L := 2 * R / q
  have hL : 1 ≤ L := (le_div_iff₀ hq).mpr (by simpa only [one_mul] using hqR)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let Δ := vecEuclideanNorm (x - x') + vecEuclideanNorm (z - z')
  have hm : 0 ≤ M * Δ := mul_nonneg hM₀
    (add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _))
  let F (x z : Vec d) (v : ℝ) := b v * (1 + v) ^ n * g (x + v • (x - z))
  have hInt (y w : Vec d) : IntegrableOn (F y w) (Ioc 0 L) := by
    simpa only [F, mul_assoc] using integrableOn_scalarRayIntegrand hgc hb hb₁ n y w hL0
  rw [scalarRayIntegral_eq_integral_Ioc hR hq hg hx hxz,
    scalarRayIntegral_eq_integral_Ioc hR hq hg hx' hxz']
  change |(∫ v in Ioc (0 : ℝ) L, F x z v) - (∫ v in Ioc (0 : ℝ) L, F x' z' v)| ≤ _
  rw [← integral_sub (hInt x z) (hInt x' z')]
  calc
    _ ≤ L * ((2 * L) ^ (n + 1) * (M * Δ)) := by
      apply abs_setIntegral_le_mul_of_bound hL0 ((hInt x z).sub (hInt x' z'))
      intro v hv
      have hvL : 1 + v ≤ 2 * L := by linarith only [hL, hv.2]
      have hdiff : |g (x + v • (x - z)) - g (x' + v • (x' - z'))| ≤ (2 * L) * (M * Δ) := by
        calc
          _ ≤ M * ((1 + v) * Δ) :=
            (hM _ _).trans (mul_le_mul_of_nonneg_left (rayPoint_dist_le x x' z z' hv.1.le) hM₀)
          _ = (1 + v) * (M * Δ) := mul_left_comm _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right hvL hm
      simp only [Pi.sub_apply, F, ← mul_sub]
      exact (abs_mul_rayWeight_le hb₁ hL hv hdiff n).trans_eq (by rw [pow_succ]; ring)
    _ = _ := rayScale_eq (n + 1) R q (M * Δ)

end IsotropicDrift.Foundations.Bogovskii
