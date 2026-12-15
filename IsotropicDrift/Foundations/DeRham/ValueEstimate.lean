/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelLp
import IsotropicDrift.Foundations.Potentials.Young

/-!
# Strong Lp estimates of the undifferentiated skew operator

The truncated order-one majorant in Section 4 of an earlier version (e.homotopy) followed by
Young's inequality gives the value part of the Sobolev estimate.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE Potentials

/-- A pointwise order-one majorant on the integrand bounds the absolute
value of its integral by the nonnegative convolution. -/
theorem enorm_integral_le_truncatedRayMajorant {d : ℕ} {f F : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) {r C : ℝ} (hC : 0 ≤ C)
    (hK : AEStronglyMeasurable (truncatedRayMajorant (d := d) r) volume)
    (x : Vec d) (hF : ∀ᵐ z ∂volume,
      |F z| ≤ C * (truncatedRayMajorant r (x - z) * |f z|)) :
    ‖∫ z, F z‖ₑ ≤ ENNReal.ofReal C *
      ∫⁻ w, ‖truncatedRayMajorant r w‖ₑ * ‖f (x - w)‖ₑ := by
  let K := truncatedRayMajorant (d := d) r
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal C * (‖K (x - z)‖ₑ * ‖f z‖ₑ) := by
      apply lintegral_mono_ae
      filter_upwards [hF] with z hz
      have hk : 0 ≤ K (x - z) := truncatedRayMajorant_nonneg _ _
      change ‖F z‖ₑ ≤ ENNReal.ofReal C * (‖K (x - z)‖ₑ * ‖f z‖ₑ)
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal hk, Real.enorm_eq_ofReal_abs (f z),
        ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal hz
    _ = _ := by
      have hpull := ((volume : Measure (Vec d)).measurePreserving_sub_left x).lintegral_comp_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding
        (fun z => ENNReal.ofReal C * (‖K z‖ₑ * ‖f (x - z)‖ₑ))
      change (∫⁻ z, ENNReal.ofReal C * (‖K (x - z)‖ₑ * ‖f (x - (x - z))‖ₑ)) = _ at hpull
      simp only [sub_sub_cancel] at hpull
      rw [hpull, lintegral_const_mul'']
      exact hK.enorm.mul (hf.enorm.comp_quasiMeasurePreserving
        ((volume : Measure (Vec d)).measurePreserving_sub_left x).quasiMeasurePreserving)

/-- Young's inequality for an order-one majorant also applies on an observation
set with restricted volume. -/
theorem eLpNorm_le_of_truncatedRayMajorant {d : ℕ} {p r C : ℝ}
    (hp : 1 ≤ p) {μ : Measure (Vec d)} (hμ : μ ≤ volume)
    {f T : Vec d → ℝ}
    (hK : MemLp (truncatedRayMajorant (d := d) r) 1 volume)
    (hf : AEStronglyMeasurable f volume) (hT : AEStronglyMeasurable T μ)
    (hdom : ∀ᵐ x ∂μ, ‖T x‖ₑ ≤ ENNReal.ofReal C *
      ∫⁻ w, ‖truncatedRayMajorant r w‖ₑ * ‖f (x - w)‖ₑ) :
    eLpNorm T (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal C * (eLpNorm (truncatedRayMajorant (d := d) r) 1 volume *
        eLpNorm f (ENNReal.ofReal p) volume) := by
  let G : Vec d → ℝ≥0∞ := fun x => ∫⁻ w, ‖truncatedRayMajorant r w‖ₑ * ‖f (x - w)‖ₑ
  have hG : eLpNorm G (ENNReal.ofReal p) volume ≤
      eLpNorm (truncatedRayMajorant (d := d) r) 1 volume * eLpNorm f (ENNReal.ofReal p) volume := by
    simpa only [ENNReal.ofReal_one] using
      eLpNorm_lintegral_convolution_enorm_le le_rfl hp hp (p := 1) (r := p) (q := p)
        (by simp) hK.aestronglyMeasurable hf
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := G) (ENNReal.ofReal p)
    hT (hdom.mono fun x hx => by simpa only [enorm_eq_self] using hx)).trans ?_
  exact mul_le_mul_right ((eLpNorm_mono_measure G hμ).trans hG) _

/-- The value operator is bounded on every finite Lp with p ≥ 1, with the
truncated kernel's L¹ norm displayed explicitly. The enclosing ball need
only contain the two supports, so this bound also serves star-shaped patches. -/
theorem memLp_skewHomotopy_and_eLpNorm_le {d : ℕ} {θ : Vec d → ℝ}
    {J : Vec d → Vec d} {c : Vec d} {R M p : ℝ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hR : 0 < R) (hM : 0 ≤ M)
    (hθ : Measurable θ) (hJm : Measurable J)
    (hθB : Function.support θ ⊆ euclideanBall c R) (hθM : ∀ y, |θ y| ≤ M)
    (hJB : Function.support J ⊆ euclideanBall c R)
    (hJ : MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume)
    (i j : Fin d) :
    MemLp (fun x => skewHomotopy θ J x i j) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => skewHomotopy θ J x i j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (2 * (M * (2 * R)^2 * (4 * R)^(d - 2))) *
          (eLpNorm (truncatedRayMajorant (d := d) (3 * R)) 1 volume *
            eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume) := by
  let K := truncatedRayMajorant (d := d) (3 * R)
  let F := fun z => vecEuclideanNorm (J z)
  let C : ℝ := 2 * (M * (2 * R)^2 * (4 * R)^(d - 2))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK : MemLp K 1 volume := by
    have hdim : 0 < d := by omega
    simpa only [ENNReal.ofReal_one] using
      (memLp_truncatedRayMajorant hdim (r := 3 * R) (q := 1) (by positivity) zero_lt_one
        (by rw [mul_one]; linarith))
  have hmajor (x : Vec d) : ‖skewHomotopy θ J x i j‖ₑ ≤ ENNReal.ofReal C *
      ∫⁻ w, ‖K w‖ₑ * ‖F (x - w)‖ₑ := by
    by_cases hx : x ∈ euclideanBall c R
    · apply enorm_integral_le_truncatedRayMajorant hJ.aestronglyMeasurable hC hK.aestronglyMeasurable
      exact ae_of_all _ fun z => by
        rw [abs_of_nonneg (vecEuclideanNorm_nonneg (J z)), mul_comm (K (x - z))]
        exact ray_entry_bound hd hR hM hx hθB hθM hJB i j
    · have hout : skewHomotopy θ J x = 0 :=
        skewHomotopy_eq_zero_of_notMem_segmentRegion θ J (by
          rintro ⟨y, hy, z, hz, hseg⟩
          exact hx ((convex_euclideanBall c R).segment_subset (hθB hy) (hJB hz) hseg))
      rw [hout]
      simp only [Matrix.zero_apply, enorm_zero, zero_le]
  have hHm : AEStronglyMeasurable (fun x => skewHomotopy θ J x i j) volume := (measurable_skewHomotopy_apply hθ hJm i j).aestronglyMeasurable
  have hb := eLpNorm_le_of_truncatedRayMajorant hp le_rfl hK hJ.aestronglyMeasurable
    hHm (ae_of_all _ hmajor)
  refine ⟨?_, hb⟩
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hK.eLpNorm_lt_top hJ.eLpNorm_lt_top))

end IsotropicDrift.Foundations.DeRham
