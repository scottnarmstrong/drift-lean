/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.UniformPerforated
public import IsotropicDrift.Foundations.Poincare.AnnularSobolev
import IsotropicDrift.Foundations.Poincare.SmoothDensity
import PDEFoundation.Measure.LpLimitBound
import PDEFoundation.Measure.LpPower
import PDEFoundation.Measure.EuclideanFieldNormTendsto
import IsotropicDrift.Foundations.Neumann.AnnulusGeometry
import SobolevStatements.ConvexSobolevPoincare
import PDEFoundation.Measure.BallVolume

/-!
# Uniform critical Sobolev–Poincaré on separated perforated shells

The separated round-hole fill for the annular Poincaré estimates also transfers the critical norm
bound to the perforated shell with the same ordinary-norm scaling.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {U : Set (Vec d)}

private theorem eLpNormOn_sub_average_le_two {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hvol : 0 < volume U) (hfin : volume U < ∞)
    {f : Vec d → ℝ} (hf : IntegrableOn f U) (c : ℝ) :
    eLpNormOn U p (fun x => f x - integralAverage U f) ≤
      2 * eLpNormOn U p (fun x => f x - c) := by
  let μ := normalizedVolumeOn U
  let : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hvol hfin
  let b := fun x => f x - c
  have hfi : Integrable f μ := hf.smul_measure (ENNReal.inv_ne_top.mpr hvol.ne')
  have hbi : Integrable b μ := hfi.sub (integrable_const _)
  have hDiff : (∫ x, b x ∂μ) = integralAverage U f - c := by
    change (∫ x, f x - c ∂μ) = _
    rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_normalizedVolumeOn_eq_integralAverage]
  have hm : ‖integralAverage U f - c‖ₑ ≤ eLpNorm b p μ := by
    rw [← hDiff]
    refine (enorm_integral_le_lintegral_enorm b).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hbi.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le hp
  have heq : (fun x => f x - integralAverage U f) =
      b - (fun _ => integralAverage U f - c) := by
    funext x
    simp only [b, Pi.sub_apply]
    ring
  have hn : eLpNorm (fun x => f x - integralAverage U f) p μ ≤ 2 * eLpNorm b p μ := by
    rw [heq, two_mul]
    apply (eLpNorm_sub_le hp).trans
    rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (MeasureTheory.IsProbabilityMeasure.ne_zero μ)]
    rw [measure_univ, ENNReal.one_rpow, mul_one]
    exact add_le_add le_rfl hm
  rw [eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hvol hfin,
    eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hvol hfin, mul_left_comm]
  exact mul_le_mul_right hn _

private theorem eLpNorm_energy_eq {G : Vec d → Vec d} (hG : GradMemLpOn U 2 G) :
    euclideanFieldELpNormOn U 2 G =
      ENNReal.ofReal (Real.sqrt (∫ x in U, vecNormSq (G x))) := by
  have h := hG.memLp_vecEuclideanNorm
  apply (ENNReal.toReal_eq_toReal_iff' h.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hsq := toReal_eLpNorm_two_sq_eq_integral_sq h
  simp only [vecEuclideanNorm_sq] at hsq
  rw [← hsq, Real.sqrt_sq ENNReal.toReal_nonneg]

private theorem smooth_perforated_sobolev {U W : Set (Vec d)}
    (hW : IsOpen W) (hne : W.Nonempty) (hWU : W ⊆ U) (hUfin : volume U < ∞)
    {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hP : ∀ v : H1Function U,
      eLpNormOn U p (fun x => v x - integralAverage U v) ≤ C * euclideanFieldELpNormOn U 2 v.grad)
    {E : ℝ} (hE : 0 ≤ E) (u : H1Function W)
    (v : H1Function U) (hv : EqOn v.toFun u.toFun W)
    (hvE : (∫ x in U, vecNormSq (v.grad x)) ≤ E * ∫ x in W, vecNormSq (u.grad x)) :
    eLpNormOn W p (fun x => u x - integralAverage W u) ≤
      2 * C * ENNReal.ofReal (Real.sqrt E) * euclideanFieldELpNormOn W 2 u.grad := by
  have hWfin := (measure_mono (μ := volume) hWU).trans_lt hUfin
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWfin.ne
  have hvC : euclideanFieldELpNormOn U 2 v.grad ≤
      ENNReal.ofReal (Real.sqrt E) * euclideanFieldELpNormOn W 2 u.grad := by
    rw [eLpNorm_energy_eq v.gradMemL2, eLpNorm_energy_eq u.gradMemL2,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hE]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hvE)
  let c := integralAverage U v
  have hva : (fun x => u x - c) =ᵐ[volumeOn W] fun x => v x - c := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    exact congrArg (fun a : ℝ => a - c) (hv hx).symm
  calc
    _ ≤ 2 * eLpNormOn W p (fun x => u x - c) :=
      eLpNormOn_sub_average_le_two hp (hW.measure_pos _ hne) hWfin
        (u.memL2.integrable (by norm_num)) c
    _ = 2 * eLpNormOn W p (fun x => v x - c) := by rw [eLpNormOn_congr_ae hva]
    _ ≤ 2 * eLpNormOn U p (fun x => v x - c) :=
      mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hWU)) _
    _ ≤ 2 * (C * euclideanFieldELpNormOn U 2 v.grad) := mul_le_mul_right (hP v) _
    _ ≤ 2 * (C * (ENNReal.ofReal (Real.sqrt E) * euclideanFieldELpNormOn W 2 u.grad)) :=
      mul_le_mul_right (mul_le_mul_right hvC _) _
    _ = _ := by ac_rfl

private theorem perforated_sobolev_of_smooth_extension (hd : 3 ≤ d)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUC : HasC1Boundary U)
    {ι : Type*} [Fintype ι] (z : ι → Vec d) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {q : ℝ} (hq : 1 < q)
    (hsub : ∀ i, euclideanClosedBall (z i) (q * r i) ⊆ U)
    (hdj : Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
      (euclideanClosedBall (z j) (q * r j)))
    {P : ℝ≥0∞} (hPfin : P ≠ ∞) {E : ℝ} (hE : 0 ≤ E)
    (hP : ∀ u : H1Function U, eLpNormOn U (ENNReal.ofReal (sobolevConjugate d 2))
      (fun y => u y - integralAverage U u) ≤ P * euclideanFieldELpNormOn U 2 u.grad)
    (hExt : ∀ F : Vec d → ℝ, ContDiff ℝ 1 F →
      ∃ w : H1Function U, EqOn w.toFun F (perforated U z r) ∧
        (∫ y in U, vecNormSq (w.grad y)) ≤ E * ∫ y in perforated U z r,
          vecNormSq (classicalGradient F y))
    (u : H1Function (perforated U z r)) :
    let W := perforated U z r
    eLpNormOn W (ENNReal.ofReal (sobolevConjugate d 2)) (fun y => u y - integralAverage W u) ≤
      (2 * P * ENNReal.ofReal (Real.sqrt E)) * euclideanFieldELpNormOn W 2 u.grad := by
  cases d with
  | zero => omega
  | succ n =>
    let W := perforated U z r
    let p := ENNReal.ofReal (sobolevConjugate (n + 1) 2)
    let C := 2 * P * ENNReal.ofReal (Real.sqrt E)
    have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hPfin) ENNReal.ofReal_ne_top
    have hUfin := hUb.measure_lt_top (μ := volume)
    have hWo : IsOpen W := isOpen_perforated hU z r
    have hWU : W ⊆ U := sdiff_subset
    have hWb := hUb.subset hWU
    have hWfin := hWb.measure_lt_top (μ := volume)
    have hsub' (i : ι) := closedBall_subset_enlarged (z i) (hr i) hq
    have hWC : HasC1Boundary W := hasC1Boundary_perforated hUC hU z r hr (fun i => (hsub' i).trans (hsub i))
      (fun _ _ hij => (hdj hij).mono (hsub' _) (hsub' _))
    by_cases hn : W.Nonempty
    · obtain ⟨F, hF, hfv, hfg⟩ := exists_h1_smooth_approximation hWo hWb hWC u
      let v (k : ℕ) : H1Function W := H1Function.ofContDiffOnIsSobolevRegularDomain
        ⟨hWo.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hWb⟩
        ((hF k).of_le (by simp))
      have hp : 1 ≤ p := by
        apply ENNReal.one_le_ofReal.mpr
        have hd' : (2 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 < n + 1 by omega)
        unfold sobolevConjugate
        rw [le_div_iff₀ (sub_pos.mpr hd')]
        linarith
      have hb (k : ℕ) :
          eLpNormOn W p (fun y => v k y - integralAverage W (v k)) ≤
            C * euclideanFieldELpNormOn W 2 (v k).grad := by
        obtain ⟨w, hw, hwE⟩ := hExt (F k) ((hF k).of_le (by simp))
        exact smooth_perforated_sobolev hWo hn hWU hUfin hp hP hE (v k) w hw hwE
      let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWfin.ne
      have ht := tendsto_centered_eLpNorm_two (hWo.measure_pos _ hn) hWfin
        u.memL2 (fun k => (v k).memL2) hfv
      have ht' := tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) ht
      have hG := tendsto_eLpNorm_vecEuclideanNorm_of_sub (p := (2 : ℝ≥0∞))
        (by norm_num) (fun k i => (v k).gradMemL2 i) u.gradMemL2 hfg
      have hlim := ENNReal.Tendsto.const_mul hG (Or.inr hC)
      have hLpF (k : ℕ) : MemLpOn W p (fun y => v k y - integralAverage W (v k)) :=
        (hb k).trans_lt (ENNReal.mul_lt_top hC.lt_top (v k).gradMemL2.memLp_vecEuclideanNorm.eLpNorm_lt_top)
      exact (memLp_and_eLpNorm_le_of_tendstoInMeasure _ _ hLpF ht' _ _
        (ENNReal.mul_ne_top hC u.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_ne_top) hlim hb).2
    · have he : W = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      have hz : eLpNormOn W p (fun y => u y - integralAverage W u) = 0 := by
        unfold eLpNormOn volumeOn
        rw [he, Measure.restrict_empty, eLpNorm_measure_zero]
      change eLpNormOn W p _ ≤ _
      rw [hz]
      exact bot_le

/-- Critical whole-ball Sobolev–Poincaré in ordinary norms, uniformly in the
center and radius. This is the scale-invariant form of EllipticRegularityLean's convex bound. -/
theorem exists_critical_sobolev_poincare_on_euclideanBall (hd : 3 ≤ d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (x : Vec d) (R : ℝ), 0 < R →
      ∀ u : H1Function (euclideanBall x R),
        eLpNormOn (euclideanBall x R) (ENNReal.ofReal (sobolevConjugate d 2))
          (fun y => u y - integralAverage (euclideanBall x R) u) ≤
          C * euclideanFieldELpNormOn (euclideanBall x R) 2 u.grad := by
  obtain ⟨C, hC, hbound⟩ := exists_convexSobolevPoincare_constant d (by omega)
  let V := volume (euclideanBall (0 : Vec d) 1)
  let K : ℝ := C * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) * 2
  let k : ℝ := -(1 / (d : ℝ))
  have hV₀ : V ≠ 0 := (volume_euclideanBall_pos (0 : Vec d) zero_lt_one).ne'
  have hVt : V ≠ ∞ := volume_euclideanBall_ne_top (0 : Vec d) zero_le_one
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd₀ : 0 < (d : ℝ) := by positivity
  have hK : 0 ≤ K := by
    dsimp only [K]
    have h₁ : 0 < (d : ℝ) - 1 := by linarith
    have h₂ : 0 < (d : ℝ) - 2 := by linarith
    positivity
  refine ⟨ENNReal.ofReal K * V ^ k,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by rw [show k = -(1 / (d : ℝ)) by rfl, ENNReal.rpow_neg, ENNReal.inv_ne_top]; exact
        (ENNReal.rpow_pos (zero_lt_iff.mpr hV₀) hVt).ne'), fun x R hR u => ?_⟩
  let U := euclideanBall x R
  have hU₀ := volume_euclideanBall_pos x hR
  have hUt := (volume_euclideanBall_ne_top x hR.le).lt_top
  have hn := hbound 2 (by norm_num) hd' U (2 * R) (isOpenBoundedConvexDomain_euclideanBall x hR)
    ⟨x, center_mem_euclideanBall x hR⟩ (hasEuclideanDiameterLE_euclideanBall x hR)
  let v : W1pFunction U (ENNReal.ofReal 2) :=
    ⟨u.toFun, u.grad, by simpa only [ENNReal.ofReal_ofNat] using u.memL2,
      by simpa only [ENNReal.ofReal_ofNat] using u.gradMemL2, u.hasWeakGradient⟩
  have hb : eLpMeanNormOn U (ENNReal.ofReal (sobolevConjugate d 2))
      (fun y => u y - integralAverage U u) ≤
      ENNReal.ofReal (C * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) * (2 * R)) *
        euclideanFieldELpMeanNormOn U 2 u.grad := by
    simpa only [v, ENNReal.ofReal_ofNat] using hn v
  have hKscale : C * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) * (2 * R) = K * R := by
    dsimp only [K]
    ring
  rw [hKscale, ENNReal.ofReal_mul hK] at hb
  have hR₀ := (ENNReal.ofReal_pos.mpr hR).ne'
  have hpow : volume U ^ k * ENNReal.ofReal R = V ^ k := by
    have he : (d : ℝ) * k = -1 := by dsimp only [k]; field_simp [hd₀.ne']
    dsimp only [U]
    rw [volume_euclideanBall_eq_unit_mul_of_pos x hR,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hVt,
      ENNReal.ofReal_pow hR.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, he,
      ENNReal.rpow_neg_one, mul_comm ((ENNReal.ofReal R)⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel hR₀ ENNReal.ofReal_ne_top, mul_one]
  rw [eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hU₀ hUt,
    euclideanFieldELpNormOn_eq_volume_rpow_mul hU₀ hUt]
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [toReal_one_div_ofReal_sobolevConjugate (by norm_num : (0 : ℝ) < 2) hd',
    ENNReal.rpow_add _ _ hU₀.ne' hUt.ne]
  simp only [one_div, ENNReal.ofReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  calc
    _ = ENNReal.ofReal K * (volume U ^ k * ENNReal.ofReal R) *
        (volume U ^ (2 : ℝ)⁻¹ * euclideanFieldELpMeanNormOn U 2 u.grad) := by
      dsimp only [U, k]
      simp only [one_div]
      ring
    _ = _ := by rw [hpow]

/-- Critical Sobolev–Poincaré on a shell with separated collared round holes.
The coefficient is dimension- and ratio-dependent, with no scale factor. -/
theorem exists_uniform_critical_sobolev_poincare_on_perforated_roundAnnulus (hd : 3 ≤ d)
    {Q q : ℝ} (hQ : 1 < Q) (hq : 1 < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ roundAnnulus x R (Q * R)) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ u : H1Function (perforated (roundAnnulus x R (Q * R)) z r),
        eLpNormOn (perforated (roundAnnulus x R (Q * R)) z r)
          (ENNReal.ofReal (sobolevConjugate d 2))
          (fun y => u y - integralAverage (perforated (roundAnnulus x R (Q * R)) z r) u) ≤
          C * euclideanFieldELpNormOn (perforated (roundAnnulus x R (Q * R)) z r) 2 u.grad := by
  obtain ⟨P, hPfin, hP⟩ := exists_critical_sobolev_poincare_on_roundAnnulus hd hQ
  obtain ⟨E, hE, hExt⟩ := exists_smooth_energy_extension_perforated (by omega : 2 ≤ d) hq
  refine ⟨2 * P * ENNReal.ofReal (Real.sqrt E),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hPfin) ENNReal.ofReal_ne_top,
    fun {ι} _ x R hR z r hr hsub hdj u => ?_⟩
  let U := roundAnnulus x R (Q * R)
  have hQR : R < Q * R := lt_mul_of_one_lt_left hR hQ
  have hU := isOpen_roundAnnulus x R (Q * R)
  have hUb : Bornology.IsBounded U :=
    (isOpenBoundedConvexDomain_euclideanBall x (hR.trans hQR)).isBoundedDomain.isBounded.subset sdiff_subset
  have hUC : HasC1Boundary U := by
    unfold U roundAnnulus
    rw [← Neumann.roundAnnulus_eq_ball_sdiff_closedBall x hR.le (hR.trans hQR)]
    exact Neumann.hasC1Boundary_roundAnnulus x hR hQR
  exact perforated_sobolev_of_smooth_extension hd hU hUb hUC z r hr hq hsub hdj hPfin hE
    (hP x R hR) (hExt hU hUb z r hr hsub hdj) u

/-- Critical Sobolev–Poincaré on a ball with separated collared round holes.
The coefficient is dimension- and ratio-dependent, with no scale factor. -/
theorem exists_uniform_critical_sobolev_poincare_on_perforated_ball (hd : 3 ≤ d)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ euclideanBall x R) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ u : H1Function (perforated (euclideanBall x R) z r),
        eLpNormOn (perforated (euclideanBall x R) z r)
          (ENNReal.ofReal (sobolevConjugate d 2))
          (fun y => u y - integralAverage (perforated (euclideanBall x R) z r) u) ≤
          C * euclideanFieldELpNormOn (perforated (euclideanBall x R) z r) 2 u.grad := by
  obtain ⟨P, hPfin, hP⟩ := exists_critical_sobolev_poincare_on_euclideanBall hd
  obtain ⟨E, hE, hExt⟩ := exists_smooth_energy_extension_perforated (by omega : 2 ≤ d) hq
  refine ⟨2 * P * ENNReal.ofReal (Real.sqrt E),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hPfin) ENNReal.ofReal_ne_top,
    fun {ι} _ x R hR z r hr hsub hdj u => ?_⟩
  have hU := isOpenBoundedConvexDomain_euclideanBall x hR
  exact perforated_sobolev_of_smooth_extension hd hU.isOpen hU.isBoundedDomain.isBounded
    (hasC1Boundary_euclideanBall x R) z r hr hq hsub hdj hPfin hE (hP x R hR)
    (hExt hU.isOpen hU.isBoundedDomain.isBounded z r hr hsub hdj) u

end IsotropicDrift.Foundations.Poincare
