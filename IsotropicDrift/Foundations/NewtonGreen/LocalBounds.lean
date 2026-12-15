/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenGradient
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import PDEFoundation.Measure.EuclideanFieldMeasurability

/-! # Local norms for Dirichlet Green gradients

Section 9 of an earlier version. The integration set can
be a cell or a small source region inside a much larger solve ball.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE

noncomputable section

variable {d : ℕ}

/-- A measurable function dominated by a Newtonian gradient profile on a subset of
a ball has the corresponding subcritical (L^q) bound. -/
theorem eLpNorm_le_of_newton_profile (hd : 2 ≤ d) {q : ℝ} (hq : 0 < q)
    (hsub : ((d : ℝ) - 1) * q < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Vec d) {R A : ℝ}, 0 < R → 0 ≤ A →
      ∀ {s : Set (Vec d)}, MeasurableSet s → s ⊆ euclideanBall x R → ∀ {f : Vec d → ℝ},
      Measurable f → (∀ y ∈ s, y ≠ x → |f y| ≤ A * vecEuclideanNorm (y - x) ^ (1 - (d : ℝ))) →
      eLpNorm f (ENNReal.ofReal q) (volume.restrict s) ≤
        ENNReal.ofReal (C * A * R ^ (1 - (d : ℝ) + (d : ℝ) / q)) := by
  let _ : NeZero d := ⟨by omega⟩
  have ha : 0 < newtonConst d := newtonConst_pos (by omega)
  obtain ⟨C, hC, h⟩ := eLpNorm_newtonKernel_ball hd hq hsub
  refine ⟨C / newtonConst d, div_nonneg hC ha.le, fun x R A hR hA s hsm hS f hf hbound => ?_⟩
  let g : Vec d → ℝ := fun y => vecEuclideanNorm (newtonKernel (y - x))
  have hcoeff : 0 ≤ A / newtonConst d := div_nonneg hA ha.le
  have hmono : eLpNorm f (ENNReal.ofReal q) (volume.restrict s) ≤
      eLpNorm ((A / newtonConst d) • g) (ENNReal.ofReal q) (volume.restrict s) := by
    apply eLpNorm_mono_ae_real hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hsm, ae_restrict_of_ae ((countable_singleton x).ae_notMem
      (volume : Measure (Vec d)))] with y hy hy'
    have hyx : y ≠ x := hy'
    rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul]
    refine (hbound y hy hyx).trans_eq ?_
    change _ = A / newtonConst d * vecEuclideanNorm (newtonKernel (y - x))
    rw [vecEuclideanNorm_newtonKernel_of_ne (sub_ne_zero.mpr hyx)]
    field_simp
  refine hmono.trans (eLpNorm_const_smul_le.trans ?_)
  have hg := (eLpNorm_mono_measure g (Measure.restrict_mono_set volume hS)).trans
    (h x R hR)
  have hm : ‖A / newtonConst d‖ₑ * eLpNorm g (ENNReal.ofReal q) (volume.restrict s) ≤
      ‖A / newtonConst d‖ₑ * ENNReal.ofReal (C * R ^ (1 - (d : ℝ) + (d : ℝ) / q)) := by gcongr
  refine hm.trans_eq ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hcoeff, ← ENNReal.ofReal_mul hcoeff]
  congr 1
  ring

/-- The (L^q) norm of a Green gradient component over a small interior source region
scales with the size of that region. Use (q=2d/(2d-1)) for the (D^{1/2}) factor. -/
theorem eLpNorm_ballGreenDeriv_on_poles_le (hd : 2 ≤ d) {q : ℝ} (hq : 0 < q)
    (hsub : ((d : ℝ) - 1) * q < d) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x : Vec d) {R D : ℝ}, 0 < R → 0 < D →
      x ∈ euclideanClosedBall c R → ∀ {s : Set (Vec d)}, MeasurableSet s →
      s ⊆ euclideanClosedBall c (θ * R) → s ⊆ euclideanBall x D → ∀ i : Fin d,
      eLpNorm (ballGreenDeriv c R i x) (ENNReal.ofReal q) (volume.restrict s) ≤
        ENNReal.ofReal (C * D ^ (1 - (d : ℝ) + (d : ℝ) / q)) := by
  obtain ⟨Cg, hCg, hg⟩ := abs_ballGreenDeriv_le d hd hθ₀ hθ₁
  obtain ⟨Cn, hCn, hn⟩ := eLpNorm_le_of_newton_profile hd hq hsub
  refine ⟨Cn * Cg, mul_nonneg hCn hCg, fun c x R D hR hD hx s hsm hs hs' i => ?_⟩
  have hm : Measurable (fun y : Vec d => newtonKernel (x - y) i) :=
    ((measurable_pi_apply i).comp measurable_newtonKernel).comp (measurable_const.sub measurable_id)
  apply hn x hD hCg hsm hs' (hm.neg.sub (measurable_ballGreenImageDeriv c x R i))
  intro y hy hyx
  rw [vecEuclideanNorm_sub_comm y x]
  exact hg c x y hR hx (hs hy) hyx.symm i

/-- The Green gradient integrated in the evaluation variable has (L^1) norm
bounded by (C R) for an interior pole. -/
theorem integral_abs_ballGreenDeriv_le (hd : 2 ≤ d) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c p : Vec d) {R : ℝ}, 0 < R →
      p ∈ euclideanClosedBall c (θ * R) → ∀ i : Fin d,
      IntegrableOn (fun x => ballGreenDeriv c R i x p) (euclideanBall c R) ∧
      (∫ x in euclideanBall c R, |ballGreenDeriv c R i x p|) ≤ C * R := by
  obtain ⟨Cg, hCg, hg⟩ := abs_ballGreenDeriv_le d hd hθ₀ hθ₁
  obtain ⟨Cn, hCn, hn⟩ := eLpNorm_le_of_newton_profile hd (q := 1) one_pos (by simp)
  refine ⟨Cn * Cg * 2, by positivity, fun c p R hR hp i => ?_⟩
  have hsub : euclideanBall c R ⊆ euclideanBall p (2 * R) := by
    intro x hx
    have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
    have hp' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ₀ hR.le)).mp hp
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * R)]
    have htri := vecEuclideanNorm_add_le (x - c) (c - p)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c p] at htri
    have hscale := mul_le_mul_of_nonneg_right hθ₁.le hR.le
    linarith
  have hm₁ : Measurable (fun x : Vec d => newtonKernel (x - p) i) :=
    ((measurable_pi_apply i).comp measurable_newtonKernel).comp (measurable_id.sub measurable_const)
  have hm₂ : Measurable (fun x : Vec d => ballGreenImageDeriv c R i x p) :=
    (measurable_fderiv_apply_const ℝ _ (basisVec i, 0)).comp
      (measurable_id.prodMk measurable_const)
  have h := hn p (by positivity : 0 < 2 * R) hCg (measurableSet_euclideanBall c R) hsub
    (hm₁.neg.sub hm₂) (fun x hx hxp =>
      hg c x p hR ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mpr
        ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx).le) hp hxp i)
  change eLpNorm (fun x => ballGreenDeriv c R i x p) (ENNReal.ofReal 1)
    (volume.restrict (euclideanBall c R)) ≤ _ at h
  simp only [ENNReal.ofReal_one, div_one, sub_add_cancel, Real.rpow_one] at h
  have hi : IntegrableOn (fun x => ballGreenDeriv c R i x p) (euclideanBall c R) :=
    memLp_one_iff_integrable.mp (h.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable] at h
  simp_rw [Real.enorm_eq_ofReal_abs] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  simpa only [mul_assoc] using hreal

/-- The source-variable integral used in Section 9 of an earlier version, is bounded
by (C R) uniformly over evaluation points in the closed solve ball. -/
theorem integral_abs_ballGreenDeriv_on_poles_le (hd : 2 ≤ d) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x : Vec d) {R : ℝ}, 0 < R →
      x ∈ euclideanClosedBall c R → ∀ {s : Set (Vec d)}, MeasurableSet s →
      s ⊆ euclideanClosedBall c (θ * R) → ∀ i : Fin d,
      IntegrableOn (ballGreenDeriv c R i x) s ∧
        (∫ p in s, |ballGreenDeriv c R i x p|) ≤ C * R := by
  obtain ⟨C, hC, h⟩ := eLpNorm_ballGreenDeriv_on_poles_le hd (q := 1) one_pos (by simp)
    hθ₀ hθ₁
  refine ⟨C * 2, by positivity, fun c x R hR hx s hsm hs i => ?_⟩
  have hsub : s ⊆ euclideanBall x (2 * R) := by
    intro p hp
    have hp' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le
      (mul_nonneg hθ₀ hR.le)).mp (hs hp)
    have hx' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hx
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * R)]
    have htri := vecEuclideanNorm_add_le (p - c) (c - x)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c x] at htri
    have hscale := mul_lt_mul_of_pos_right hθ₁ hR
    linarith
  have hb := h c x hR (by positivity : 0 < 2 * R) hx hsm hs hsub i
  simp only [ENNReal.ofReal_one, div_one, sub_add_cancel, Real.rpow_one] at hb
  have hi : IntegrableOn (ballGreenDeriv c R i x) s :=
    memLp_one_iff_integrable.mp (hb.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable] at hb
  simp_rw [Real.enorm_eq_ofReal_abs] at hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)] at hb
  simpa only [mul_assoc] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

/-- The Euclidean Green-gradient mass over the source support is O(R) uniformly
over the evaluation point, as used at Section 9 of an earlier version. -/
theorem integral_ballGreenGradient_on_poles_le (hd : 3 ≤ d) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x : Vec d) {R : ℝ}, 0 < R →
      x ∈ euclideanClosedBall c R → ∀ {s : Set (Vec d)}, MeasurableSet s →
      s ⊆ euclideanClosedBall c (θ * R) →
      IntegrableOn (fun p => vecEuclideanNorm (fun i => ballGreenDeriv c R i x p)) s ∧
        (∫ p in s, vecEuclideanNorm (fun i => ballGreenDeriv c R i x p)) ≤ C * R := by
  obtain ⟨C, hC, h⟩ := integral_abs_ballGreenDeriv_on_poles_le (by omega : 2 ≤ d) hθ₀ hθ₁
  refine ⟨d * C, by positivity, fun c x R hR hx s hsm hs => ?_⟩
  let g (p : Vec d) : Vec d := fun i => ballGreenDeriv c R i x p
  have hi (i : Fin d) : IntegrableOn (fun p => |g p i|) s :=
    (h c x hR hx hsm hs i).1.abs
  have hsum : IntegrableOn (fun p => ∑ i : Fin d, |g p i|) s :=
    integrable_finsetSum _ fun i _ => hi i
  have hm : IntegrableOn (fun p => vecEuclideanNorm (g p)) s :=
    hsum.mono' (aestronglyMeasurable_vecEuclideanNorm_of_coord
      (fun i => (h c x hR hx hsm hs i).1.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact vecEuclideanNorm_le_sum_abs _)
  refine ⟨hm, ?_⟩
  calc
    _ ≤ ∫ p in s, ∑ i : Fin d, |g p i| := integral_mono hm hsum (fun p => vecEuclideanNorm_le_sum_abs (g p))
    _ = ∑ i : Fin d, ∫ p in s, |g p i| := integral_finsetSum _ (fun i _ => hi i)
    _ ≤ ∑ _ : Fin d, C * R := Finset.sum_le_sum fun i _ => (h c x hR hx hsm hs i).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end

end IsotropicDrift.Foundations.NewtonGreen
