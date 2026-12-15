/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
public import PDEFoundation.Sobolev.W1p.Basic
public import PDEFoundation.Analysis.Newtonian.Defs
import IsotropicDrift.Foundations.CZ.NewtonLp
import IsotropicDrift.Foundations.CZ.TruncatedNewton
import IsotropicDrift.Foundations.NewtonForms.FarKernel
import PDEFoundation.Sobolev.WeakDerivative.Algebra

/-! # The Calderón–Zygmund estimate for the full Newton potential

For compactly supported `F ∈ L^p`, `p ≥ 2`, the derivative `∂ᵢ(Γ * F)` of the
Newtonian potential has a weak gradient on the whole space with
`‖∇∂ᵢ(Γ * F)‖_{L^p} ≤ C(d) p ‖F‖_{L^p}`. This is the `W^{2,p}` estimate for the
potential of `-Δ w = F`; the paper uses `p = 2d` (and `p = 2`). It is obtained
from the uniform estimate for the truncated kernel by letting the truncation
radius tend to infinity.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- The derivative `∂ᵢ(Γ * F)` of the Newtonian potential of `F`, given by the
absolutely convergent kernel `-newtonKernel`. -/
@[expose] noncomputable def newtonPotentialDeriv (i : Fin d) (F : Vec d → ℝ) (x : Vec d) :
    ℝ :=
  -∫ y, newtonKernel (x - y) i * F y

private theorem integrable_of_support {F : Vec d → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hF : MemLp F p volume) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : ∀ x ∉ euclideanClosedBall (0 : Vec d) ρ, F x = 0) : Integrable F volume := by
  have hK := isCompact_euclideanClosedBall (0 : Vec d) hρ
  have h := (hF.locallyIntegrable hp).integrableOn_isCompact hK
  refine (integrableOn_iff_integrable_of_support_subset
    (s := euclideanClosedBall (0 : Vec d) ρ) fun x hx => ?_).mp h
  by_contra hn
  exact hx (hs x hn)

private theorem integral_kernel_smooth_parts {F k : Vec d → ℝ} (hF : Integrable F volume)
    (hk : ContDiff ℝ 1 k) {M : ℝ} (hM : ∀ z, |k z| ≤ M) (j : Fin d)
    (hM' : ∀ z, |euclideanCoordDeriv j k z| ≤ M)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    (∫ x, (∫ y, k (x - y) * F y) * euclideanCoordDeriv j ψ x) =
      -∫ x, (∫ y, euclideanCoordDeriv j k (x - y) * F y) * ψ x := by
  have hDψ : Continuous (euclideanCoordDeriv j ψ) :=
    (contDiff_euclideanCoordDeriv hψ j).continuous
  have hDψc : HasCompactSupport (euclideanCoordDeriv j ψ) :=
    hasCompactSupport_euclideanCoordDeriv hψc j
  have hDk : Continuous (euclideanCoordDeriv j k) :=
    (hk.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hprod {q χ : Vec d → ℝ} (hq : Continuous q) (hqM : ∀ z, |q z| ≤ M)
      (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
      Integrable (fun w : Vec d × Vec d => q (w.1 - w.2) * F w.2 * χ w.1)
        (volume.prod volume) := by
    have hχi : Integrable χ (volume : Measure (Vec d)) :=
      hχ.integrable_of_hasCompactSupport hχc
    have h := hχi.mul_prod hF
    have hqm : AEStronglyMeasurable (fun w : Vec d × Vec d => q (w.1 - w.2))
        (volume.prod volume) :=
      (hq.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have h' := h.bdd_mul (c := M) hqm
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact hqM _)
    refine h'.congr (Eventually.of_forall fun w => ?_)
    ring
  have hswap {q χ : Vec d → ℝ} (hq : Continuous q) (hqM : ∀ z, |q z| ≤ M)
      (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
      (∫ x, (∫ y, q (x - y) * F y) * χ x) = ∫ y, F y * ∫ x, q (x - y) * χ x := by
    calc (∫ x, (∫ y, q (x - y) * F y) * χ x)
        = ∫ x, ∫ y, q (x - y) * F y * χ x :=
          integral_congr_ae (Eventually.of_forall fun x =>
            (integral_mul_const (χ x) fun y => q (x - y) * F y).symm)
      _ = ∫ y, ∫ x, q (x - y) * F y * χ x := integral_integral_swap (hprod hq hqM hχ hχc)
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          change (∫ x, q (x - y) * F y * χ x) = F y * ∫ x, q (x - y) * χ x
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hswap hk.continuous hM hDψ hDψc, hswap hDk hM' hψ.continuous hψc, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change F y * (∫ x, k (x - y) * euclideanCoordDeriv j ψ x) =
    -(F y * ∫ x, euclideanCoordDeriv j k (x - y) * ψ x)
  rw [← mul_neg]
  congr 1
  have hky : ContDiff ℝ 1 (fun x => k (x - y)) := hk.comp (contDiff_id.sub contDiff_const)
  have hder (x : Vec d) : fderiv ℝ (fun x => k (x - y)) x (basisVec j) =
      euclideanCoordDeriv j k (x - y) := by
    unfold euclideanCoordDeriv
    rw [show (fun x => k (x - y)) = fun x => k (x + -y) by simp only [sub_eq_add_neg],
      fderiv_comp_add_right, ← sub_eq_add_neg]
  have h1 : Integrable (fun x => fderiv ℝ (fun x => k (x - y)) x (basisVec j) * ψ x) := by
    simp only [hder]
    exact ((hDk.comp (continuous_id.sub continuous_const)).mul
      hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have h2 : Integrable (fun x => k (x - y) * fderiv ℝ ψ x (basisVec j)) :=
    (hky.continuous.mul hDψ).integrable_of_hasCompactSupport hDψc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := basisVec j) h1 h2
    ((hky.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left)
    (fun x _ => hky.differentiable one_ne_zero x) (fun x _ => hψ.differentiable (by simp) x)
  simp only [hder] at h
  exact h

/-- The `W^{2,p}` estimate for the Newtonian potential: the derivative
`∂ᵢ(Γ * F)` of the potential of a compactly supported `F ∈ L^p`, `p ≥ 2`, is
locally integrable and has a weak gradient on the whole space with an `L^p`
bound `C(d) p ‖F‖_p`. -/
theorem exists_newtonPotentialDeriv_weakGradient_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ (i : Fin d) {F : Vec d → ℝ},
      MemLp F (ENNReal.ofReal p) volume → HasCompactSupport F →
        LocallyIntegrable (newtonPotentialDeriv i F) volume ∧
        ∃ G : Vec d → Vec d,
          HasWeakGradientOn univ (newtonPotentialDeriv i F) G ∧
          GradMemLpOn univ (ENNReal.ofReal p) G ∧
          eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * p) * eLpNorm F (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hCZ⟩ := CZ.exists_eLpNorm_truncated_newton_second_derivative_le d hd
  obtain ⟨B, hB, hfar⟩ := exists_coordDeriv_fundamentalPotential_radialMollifier_le d hd
  refine ⟨C, hC, fun {p} hp i {F} hF hFc => ?_⟩
  have : NeZero d := ⟨by omega⟩
  let q := ENNReal.ofReal p
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp1
  have hFi : Integrable F volume := by
    have h := (hF.locallyIntegrable hq).integrableOn_isCompact hFc.isCompact
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport F)).mp h
  let P := fun S : ℝ => fundamentalPotential (radialMollifier (d := d) S)
  have hP {S : ℝ} (hS : 0 < S) : ContDiff ℝ (⊤ : ℕ∞) (P S) :=
    contDiff_fundamentalPotential hd (contDiff_radialMollifier d S)
      (hasCompactSupport_radialMollifier d hS)
  let K := fun S : ℝ => euclideanCoordDeriv i (truncatedFundamental (radialMollifier (d := d) S))
  let H := fun S : ℝ => fun x => ∫ y, K S (x - y) * F y
  let k := fun S : ℝ => euclideanCoordDeriv i (P S)
  let Q := fun S : ℝ => fun x => ∫ y, k S (x - y) * F y
  let D := fun (S : ℝ) (x : Vec d) (j : Fin d) =>
    ∫ y, euclideanCoordDeriv j (k S) (x - y) * F y
  let M := fun S : ℝ => B * S ^ (1 - (d : ℝ)) + B * S ^ (-(d : ℝ))
  have hk {S : ℝ} (hS : 0 < S) : ContDiff ℝ (⊤ : ℕ∞) (k S) :=
    contDiff_euclideanCoordDeriv (hP hS) i
  have hk0 {S : ℝ} (hS : 0 < S) (z : Vec d) : |k S z| ≤ M S :=
    ((hfar hS i i z).1).trans
      (le_add_of_nonneg_right (mul_nonneg hB (Real.rpow_nonneg hS.le _)))
  have hk1 {S : ℝ} (hS : 0 < S) (j : Fin d) (z : Vec d) :
      |euclideanCoordDeriv j (k S) z| ≤ M S :=
    ((hfar hS i j z).2).trans
      (le_add_of_nonneg_left (mul_nonneg hB (Real.rpow_nonneg hS.le _)))
  -- the far part: pointwise integrability, measurability and bounds
  have hQint {S : ℝ} (hS : 0 < S) (x : Vec d) {r : Vec d → ℝ} (hr : Continuous r)
      (hrM : ∀ z, |r z| ≤ M S) : Integrable (fun y => r (x - y) * F y) volume :=
    hFi.bdd_mul (c := M S) (hr.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact hrM _)
  have hQmeas {r : Vec d → ℝ} (hr : Continuous r) :
      AEStronglyMeasurable (fun x => ∫ y, r (x - y) * F y) volume := by
    have h : AEStronglyMeasurable (fun w : Vec d × Vec d => r (w.1 - w.2) * F w.2)
        (volume.prod volume) :=
      (hr.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        hFi.aestronglyMeasurable.comp_snd
    exact h.integral_prod_right'
  have hQbound {S : ℝ} (hS : 0 < S) {r : Vec d → ℝ} {c : ℝ} (hrc : ∀ z, |r z| ≤ c)
      (x : Vec d) : |∫ y, r (x - y) * F y| ≤ c * ∫ y, |F y| := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hFi.abs.const_mul c) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hrc _) (abs_nonneg _)
  have hQloc {S : ℝ} (hS : 0 < S) {r : Vec d → ℝ} (hr : Continuous r)
      (hrM : ∀ z, |r z| ≤ M S) :
      LocallyIntegrable (fun x => ∫ y, r (x - y) * F y) volume :=
    (locallyIntegrable_const (M S * ∫ y, |F y|)).mono (hQmeas hr)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hQbound hS hrM x).trans (le_abs_self _))
  -- decomposition of the derivative of the potential
  have hH {S : ℝ} (hS : 0 < S) : MemLp (H S) q volume ∧ ∃ G : Vec d → Vec d,
      HasWeakGradientOn univ (H S) G ∧ GradMemLpOn univ q G ∧
        eLpNorm (fun x => vecEuclideanNorm (G x)) q volume ≤
          ENNReal.ofReal (C * p) * eLpNorm F q volume := by
    have heq : H S = (K S) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F := by
      funext x
      change (∫ y, K S (x - y) * F y) = ∫ t, K S t * F (x - t)
      rw [← integral_sub_left_eq_self (fun t => K S t * F (x - t)) volume x]
      simp only [sub_sub_cancel]
    rw [heq]
    exact hCZ hS hp i hF
  have hsplit {S : ℝ} (hS : 0 < S) :
      newtonPotentialDeriv i F =ᵐ[volume] fun x => H S x + Q S x := by
    have hex : ∀ᵐ x ∂volume, Integrable (fun y => K S (x - y) * F y) volume := by
      have h := (hFi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
        (CZ.integrable_truncated_newton_gradient hd hS i)).prod_right_ae
      filter_upwards [h] with x hx
      refine hx.congr (Eventually.of_forall fun y => ?_)
      exact mul_comm _ _
    filter_upwards [hex] with x hx
    have hQx := hQint hS x (hk hS).continuous (hk0 hS)
    have hae : (fun y => -(newtonKernel (x - y) i * F y)) =ᵐ[volume] fun y =>
        K S (x - y) * F y + k S (x - y) * F y := by
      filter_upwards [(countable_singleton x).ae_notMem volume] with y hy
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h => hy h.symm
      have hder : K S (x - y) = -newtonKernel (x - y) i - k S (x - y) := by
        change fderiv ℝ (fundamental - P S) (x - y) (basisVec i) = _
        rw [fderiv_sub (hasFDerivAt_fundamental hd hxy).differentiableAt
          ((hP hS).differentiable (by simp) _), sub_apply]
        change classicalGradient fundamental (x - y) i - _ = _
        rw [classicalGradient_fundamental hd hxy, Pi.neg_apply]
        rfl
      rw [hder]
      ring
    change -(∫ y, newtonKernel (x - y) i * F y) = H S x + Q S x
    rw [← integral_neg, integral_congr_ae hae, integral_add hx hQx]
  have hHloc {S : ℝ} (hS : 0 < S) : LocallyIntegrable (H S) volume :=
    (hH hS).1.locallyIntegrable hq
  have hloc : LocallyIntegrable (newtonPotentialDeriv i F) volume := by
    have h := (hHloc one_pos).add (hQloc one_pos (hk one_pos).continuous (hk0 one_pos))
    exact h.congr (hsplit one_pos).symm
  -- weak gradients of both parts
  have hQw {S : ℝ} (hS : 0 < S) : HasWeakGradientOn univ (Q S) (D S) := by
    intro j ψ hψ hψc _
    simp only [Measure.restrict_univ]
    exact integral_kernel_smooth_parts hFi ((hk hS).of_le (by simp)) (hk0 hS) j (hk1 hS j) hψ hψc
  have hDcont {S : ℝ} (hS : 0 < S) (j : Fin d) :
      Continuous (euclideanCoordDeriv j (k S)) :=
    (contDiff_euclideanCoordDeriv (hk hS) j).continuous
  have hDloc {S : ℝ} (hS : 0 < S) (j : Fin d) :
      LocallyIntegrable (fun x => D S x j) volume :=
    hQloc hS (hDcont hS j) (hk1 hS j)
  have htotal {S : ℝ} (hS : 0 < S) {G : Vec d → Vec d}
      (hw : HasWeakGradientOn univ (H S) G) (hG : GradMemLpOn univ q G) :
      HasWeakGradientOn univ (newtonPotentialDeriv i F) (G + D S) := by
    have hu (f : Vec d → ℝ) (hf : LocallyIntegrable f volume) :
        LocallyIntegrable f (volumeOn (univ : Set (Vec d))) := by
      simpa only [volumeOn, Measure.restrict_univ] using hf
    have hGl (j : Fin d) : LocallyIntegrable (fun x => G x j) (volumeOn (univ : Set (Vec d))) := by
      have h : MemLp (fun x => G x j) q (volumeOn (univ : Set (Vec d))) := hG j
      exact h.locallyIntegrable hq
    have h := hw.add (hQw hS) (hu _ (hHloc hS))
      (hu _ (hQloc hS (hk hS).continuous (hk0 hS))) hGl (fun j => hu _ (hDloc hS j))
    intro j ψ hψ hψc hψs
    have hj := h j ψ hψ hψc hψs
    simp only [Measure.restrict_univ] at hj ⊢
    rw [← hj]
    refine integral_congr_ae ?_
    filter_upwards [hsplit hS] with x hx
    rw [hx, Pi.add_apply]
  obtain ⟨-, G₁, hw₁, hG₁, -⟩ := hH one_pos
  let G := G₁ + D 1
  have hGweak : HasWeakGradientOn univ (newtonPotentialDeriv i F) G := htotal one_pos hw₁ hG₁
  have hGm : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) volume := by
    refine (measurable_vecEuclideanNorm.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j => ?_)).aestronglyMeasurable
    have h₁ : AEMeasurable (fun x => G₁ x j) volume := by
      have h := (hG₁ j).aestronglyMeasurable.aemeasurable
      simpa only [volumeOn, Measure.restrict_univ] using h
    exact h₁.add (hQmeas (hDcont one_pos j)).aemeasurable
  -- the bound on every ball, from large truncation radii
  have hball (n : ℕ) :
      eLpNorm (fun x => vecEuclideanNorm (G x)) q
          (volume.restrict (euclideanBall (0 : Vec d) (n + 1))) ≤
        ENNReal.ofReal (C * p) * eLpNorm F q volume := by
    let V := euclideanBall (0 : Vec d) (n + 1)
    have hV : IsOpen V := isOpen_euclideanBall _ _
    have : IsFiniteMeasure (volume.restrict V) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (Metric.isBounded_ball.subset
          (euclideanBall_subset_supBall (by positivity : (0 : ℝ) < n + 1))).measure_lt_top⟩
    let m : ℝ≥0∞ := (volume.restrict V) univ ^ q.toReal⁻¹
    have hm : m ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (measure_ne_top _ _)
    let e : ℝ → ℝ := fun S => (d : ℝ) * (B * S ^ (-(d : ℝ)) * ∫ y, |F y|)
    have hstep : ∀ S : ℝ, 0 < S →
        eLpNorm (fun x => vecEuclideanNorm (G x)) q (volume.restrict V) ≤
          ENNReal.ofReal (C * p) * eLpNorm F q volume + m * ENNReal.ofReal (e S) := by
      intro S hS
      obtain ⟨-, GS, hwS, hGS, hnS⟩ := hH hS
      have hw := htotal hS hwS hGS
      have hae : ∀ᵐ x ∂volume.restrict V, G x = (GS + D S) x := by
        have hco (j : Fin d) : (fun x => G x j) =ᵐ[volume.restrict V]
            fun x => (GS + D S) x j := by
          have hloc' {T : ℝ} (hT : 0 < T) {R : Vec d → Vec d} (hR : GradMemLpOn univ q R) :
              LocallyIntegrableOn (fun x => (R + D T) x j) V volume := by
            have h : MemLp (fun x => R x j) q volume := by
              simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using hR j
            exact ((h.locallyIntegrable hq).add (hDloc hT j)).locallyIntegrableOn _
          exact HasWeakPartialDerivOn.ae_eq hV (hloc' one_pos hG₁) (hloc' hS hGS)
            ((hGweak.restrict hV (subset_univ V)) j) ((hw.restrict hV (subset_univ V)) j)
        filter_upwards [ae_all_iff.mpr hco] with x hx
        exact funext hx
      have hDb (x : Vec d) : vecEuclideanNorm (D S x) ≤ e S := by
        have hc (j : Fin d) : |D S x j| ≤ B * S ^ (-(d : ℝ)) * ∫ y, |F y| :=
          hQbound hS (fun z => (hfar hS i j z).2) x
        refine (vecEuclideanNorm_le_sum_abs (D S x)).trans ?_
        refine (Finset.sum_le_sum fun j _ => hc j).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hGSm : AEStronglyMeasurable (fun x => vecEuclideanNorm (GS x))
          (volume.restrict V) := by
        refine (measurable_vecEuclideanNorm.comp_aemeasurable
          (aemeasurable_pi_iff.mpr fun j => ?_)).aestronglyMeasurable
        have h : AEMeasurable (fun x => GS x j) volume := by
          have h := (hGS j).aestronglyMeasurable.aemeasurable
          simpa only [volumeOn, Measure.restrict_univ] using h
        exact h.restrict
      have hle : eLpNorm (fun x => vecEuclideanNorm (G x)) q (volume.restrict V) ≤
          eLpNorm ((fun x => vecEuclideanNorm (GS x)) + fun _ => e S) q (volume.restrict V) := by
        refine eLpNorm_mono_ae_real hGm.restrict ?_
        filter_upwards [hae] with x hx
        rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), hx, Pi.add_apply, Pi.add_apply]
        exact (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl (hDb x))
      refine hle.trans ((eLpNorm_add_le hq).trans (add_le_add ?_ ?_))
      · exact (eLpNorm_restrict_le _ _ _ _).trans hnS
      · have he : 0 ≤ e S := mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (mul_nonneg hB
          (Real.rpow_nonneg hS.le _)) (integral_nonneg fun y => abs_nonneg _))
        have h := eLpNorm_le_of_ae_bound (μ := volume.restrict V) (p := q)
          (f := fun _ : Vec d => e S) (C := e S) aestronglyMeasurable_const
          (Eventually.of_forall fun _ => (Real.norm_of_nonneg he).le)
        exact h
    have hlim : Tendsto (fun S : ℝ => ENNReal.ofReal (C * p) * eLpNorm F q volume +
        m * ENNReal.ofReal (e S)) atTop
        (𝓝 (ENNReal.ofReal (C * p) * eLpNorm F q volume + m * ENNReal.ofReal 0)) := by
      refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr hm))
      refine ENNReal.tendsto_ofReal ?_
      have h : Tendsto (fun S : ℝ => S ^ (-(d : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by exact_mod_cast (show 0 < d by omega))
      have h' := ((h.const_mul B).mul_const (∫ y, |F y|)).const_mul (d : ℝ)
      simpa only [mul_zero, zero_mul] using h'
    rw [ENNReal.ofReal_zero, mul_zero, add_zero] at hlim
    exact ge_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono hstep)
  have hnorm : eLpNorm (fun x => vecEuclideanNorm (G x)) q volume ≤
      ENNReal.ofReal (C * p) * eLpNorm F q volume := by
    have hmono : Monotone fun n : ℕ => euclideanBall (0 : Vec d) (n + 1) := by
      intro a b hab x hx
      have ha : (0 : ℝ) < a + 1 := by positivity
      have hb : (0 : ℝ) < b + 1 := by positivity
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hb]
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt ha] at hx
      exact hx.trans_le (by exact_mod_cast Nat.add_le_add_right hab 1)
    have hunion : (⋃ n : ℕ, euclideanBall (0 : Vec d) (n + 1)) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (vecEuclideanNorm (x - 0))
      refine ⟨n, ?_⟩
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : (0 : ℝ) < n + 1)]
      linarith only [hn]
    have hqt : q.toReal = p := ENNReal.toReal_ofReal hp0.le
    have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hrw (μ : Measure (Vec d)) (hm : AEStronglyMeasurable
        (fun x => vecEuclideanNorm (G x)) μ) :
        eLpNorm (fun x => vecEuclideanNorm (G x)) q μ ^ p =
          ∫⁻ x, ‖vecEuclideanNorm (G x)‖ₑ ^ p ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top hm, hqt,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hpow : eLpNorm (fun x => vecEuclideanNorm (G x)) q volume ^ p ≤
        (ENNReal.ofReal (C * p) * eLpNorm F q volume) ^ p := by
      rw [hrw volume hGm, ← setLIntegral_univ, ← hunion,
        setLIntegral_iUnion_of_directed _ hmono.directed_le]
      refine iSup_le fun n => ?_
      rw [← hrw _ hGm.restrict]
      exact ENNReal.rpow_le_rpow (hball n) hp0.le
    exact (ENNReal.rpow_le_rpow_iff hp0).mp hpow
  refine ⟨hloc, G, hGweak, fun j => ?_, hnorm⟩
  have hmem : MemLp (fun x => vecEuclideanNorm (G x)) q volume :=
    hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top)
  have hj : AEStronglyMeasurable (fun x => G x j) volume := by
    have h₁ : AEMeasurable (fun x => G₁ x j) volume := by
      have h := (hG₁ j).aestronglyMeasurable.aemeasurable
      simpa only [volumeOn, Measure.restrict_univ] using h
    exact (h₁.add (hQmeas (hDcont one_pos j)).aemeasurable).aestronglyMeasurable
  have h : MemLp (fun x => G x j) q volume :=
    hmem.mono hj (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact abs_apply_le_vecEuclideanNorm (G x) j)
  simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using h

end IsotropicDrift.Foundations.NewtonForms
