/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayValueTail
public import IsotropicDrift.Foundations.DeRham.SupportedValues
import PDEFoundation.Measure.BallVolume
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The pointwise representative of the supported homotopy

For (p>d), including the solve-ball exponent (2d), the finite-ray
approximations converge uniformly in the observation point. The
integral values used in the exterior estimates of Section 4 of an earlier version are therefore
the continuous representative of the Sobolev potential.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem tendsto_eLpNorm_ball_indicator_to_zero {d : ℕ} (hd : 0 < d)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) {g : Vec d → ℝ} (hg : MemLp g q volume)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hrt : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((euclideanBall 0 (r n)).indicator g) q volume) atTop (𝓝 0) := by
  let c := volume (euclideanBall (0 : Vec d) 1)
  have hc := volume_euclideanBall_ne_top (0 : Vec d) zero_le_one
  have hp : Tendsto (fun n => ((r n) ^ d)) atTop (𝓝 0) := by
    simpa only [zero_pow hd.ne'] using hrt.pow d
  have hp' : Tendsto (fun n => ENNReal.ofReal ((r n) ^ d)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp
  have hm := ENNReal.Tendsto.mul_const hp' (Or.inr hc)
  rw [zero_mul] at hm
  have hm' : Tendsto (fun n => volume (euclideanBall (0 : Vec d) (r n))) atTop (𝓝 0) := by
    simpa only [volume_euclideanBall_eq_unit_mul_of_pos (0 : Vec d) (hr _), c] using hm
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg.eLpNorm_indicator_le hq hqt hε
  filter_upwards [(tendsto_order.1 hm').2 _ hδ] with n hn
  exact h _ (measurableSet_euclideanBall _ _) hn.le

private theorem norm_pair_order_one_le {d : ℕ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f g : Vec d → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) (x : Vec d) :
    eLpNorm (fun z => g (x - z) * |f z|) 1 volume ≤ eLpNorm f p volume * eLpNorm g q volume := by
  have h := eLpNorm_convolution_integrand_le (p := p) (q := q) (r := 1)
    (L := ContinuousLinearMap.mul ℝ ℝ) hf.norm.aestronglyMeasurable hg.aestronglyMeasurable x
  have hnorm : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by simp
  change eLpNorm (fun z => ‖f z‖ * g (x - z)) 1 volume ≤ _ at h
  have he : (fun z => ‖f z‖ * g (x - z)) = fun z => g (x - z) * |f z| := by
    funext z
    rw [Real.norm_eq_abs, mul_comm]
  rw [he, eLpNorm_norm _ hf.aestronglyMeasurable] at h
  calc
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm f p volume * eLpNorm g q volume :=
      h.trans_eq (by ac_rfl)
    _ ≤ 1 * eLpNorm f p volume * eLpNorm g q volume :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (by positivity)) (by positivity)
    _ = _ := by rw [one_mul]

private theorem integrable_pair_order_one {d : ℕ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f g : Vec d → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) (x : Vec d) :
    Integrable (fun z => g (x - z) * |f z|) := by
  have h := ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℝ ℝ) hf.norm hg x
  change Integrable (fun z => ‖f z‖ * g (x - z)) at h
  simpa only [mul_comm, Real.norm_eq_abs] using h

private theorem enorm_error_le_tail_majorant {d : ℕ} (hd : 2 ≤ d)
    {θ f : Vec d → ℝ} (hθ : Continuous θ) (hfI : Integrable f)
    {K : Set (Vec d)} (hK : IsCompact K) (hf₀ : ∀ z ∉ K, f z = 0)
    {c : Vec d} {R M V : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hV : 0 < V)
    (hθB : Function.support θ ⊆ euclideanBall c R) (hθM : ∀ x, |θ x| ≤ M)
    (hfB : Function.support f ⊆ euclideanBall c R) (i : Fin d) (x : Vec d)
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hfp : MemLp f p volume)
    (hG : MemLp (truncatedRayMajorant (d := d) (3 * R)) q volume) :
    ‖rayComponent θ f i x - truncatedRayComponent θ f K V i x‖ₑ ≤
      ENNReal.ofReal (M * (2 * R) ^ 2 * (4 * R) ^ (d - 2)) *
        (eLpNorm f p volume *
          eLpNorm ((euclideanBall (0 : Vec d) (4 * R / V)).indicator (truncatedRayMajorant (3 * R))) q volume) := by
  let g := (euclideanBall (0 : Vec d) (4 * R / V)).indicator (truncatedRayMajorant (3 * R))
  let A := M * (2 * R) ^ 2 * (4 * R) ^ (d - 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hgp : MemLp g q volume := hG.indicator (measurableSet_euclideanBall _ _)
  have hgI := integrable_pair_order_one hfp hgp x
  have hgn (w : Vec d) : 0 ≤ g w := indicator_nonneg (fun _ _ => truncatedRayMajorant_nonneg _ _) _
  rw [rayComponent_sub_truncatedRayComponent_eq_tail hθ hfI hK hf₀ hR hM hV hd hθB hθM hfB i x
    (integrable_pair_order_one hfp hG x)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal A * ‖g (x - z) * |f z|‖ₑ := by
      apply lintegral_mono
      intro z
      change ‖∫ v in Ioi V, rayValueIntegrand θ f i x z v‖ₑ ≤ ENNReal.ofReal A * ‖g (x - z) * |f z|‖ₑ
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hA, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (hgn _) (abs_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      exact abs_integral_le_integral_abs.trans
        ((integral_abs_rayValueTail_le hd hθ hR hM hV hθB hθM hfB x z i).trans_eq (mul_assoc _ _ _))
    _ = ENNReal.ofReal A * eLpNorm (fun z => g (x - z) * |f z|) 1 volume := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        eLpNorm_one_eq_lintegral_enorm hgI.aestronglyMeasurable]
    _ ≤ _ := mul_le_mul_right (norm_pair_order_one_le hfp hgp x) _

/-- For finite (p>d), the scalar ray operator has a continuous
pointwise representative given by the kernel integral at every point. -/
theorem continuous_rayComponent {d : ℕ} (hd : 2 ≤ d) {θ f : Vec d → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (hf : Integrable f)
    (hfc : HasCompactSupport f) {c : Vec d} {R p : ℝ} (hR : 0 < R) (hp : (d : ℝ) < p)
    (hθB : Function.support θ ⊆ euclideanBall c R) (hfB : Function.support f ⊆ euclideanBall c R)
    (hfp : MemLp f (ENNReal.ofReal p) volume) (i : Fin d) :
    Continuous (rayComponent θ f i) := by
  have hp₁ : 1 < p := by
    have hh : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpq := Real.HolderConjugate.conjExponent hp₁
  let q := Real.conjExponent p
  let : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hq₁ : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hqp : -(d : ℝ) < (1 - d) * q := by
    dsimp only [q, Real.conjExponent]
    rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hp₁)]
    linarith only [hp]
  let G := truncatedRayMajorant (d := d) (3 * R)
  have hG : MemLp G (ENNReal.ofReal q) volume :=
    memLp_truncatedRayMajorant (by omega) (by positivity) hpq.symm.pos hqp
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM₀ := (norm_nonneg _).trans (hM 0)
  let V (n : ℕ) : ℝ := (n : ℝ) + 1
  have hV (n : ℕ) : 0 < V n := by dsimp only [V]; positivity
  let K := tsupport f
  let T n := truncatedRayComponent θ f K (V n) i
  have hT (n : ℕ) : Continuous (T n) :=
    (show Differentiable ℝ (T n) from fun x =>
      (differentiableAt_truncatedRayComponent_and_fderiv_eq hθ hf hfc.isCompact i x).1).continuous
  apply TendstoUniformly.continuous (F := T) (p := atTop) ?_ (Frequently.of_forall hT)
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  let r (n : ℕ) := 4 * R / V n
  have hr (n : ℕ) : 0 < r n := div_pos (by positivity) (hV n)
  have hrt : Tendsto r atTop (𝓝 0) := by
    simpa only [r, V, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * R)
  have hlim := tendsto_eLpNorm_ball_indicator_to_zero (by omega : 0 < d) hq₁ ENNReal.ofReal_ne_top hG hr hrt
  let A := ENNReal.ofReal (M * (2 * R) ^ 2 * (4 * R) ^ (d - 2))
  let N := eLpNorm f (ENNReal.ofReal p) volume
  have ht := ENNReal.Tendsto.const_mul (a := A)
    (ENNReal.Tendsto.const_mul (a := N) hlim (Or.inr hfp.eLpNorm_lt_top.ne))
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at ht
  have hb : ∀ᶠ n in atTop, A * (N * eLpNorm ((euclideanBall 0 (r n)).indicator G)
      (ENNReal.ofReal q) volume) < ENNReal.ofReal ε :=
    (tendsto_order.1 ht).2 _ (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [hb] with n hn x
  have herror := enorm_error_le_tail_majorant hd hθ.continuous hf hfc.isCompact
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx) hR hM₀ (hV n) hθB
    (fun y => by simpa only [Real.norm_eq_abs] using hM y) hfB i x hfp hG
  rw [Real.dist_eq]
  have hh := herror.trans_lt hn
  rw [Real.enorm_eq_ofReal_abs] at hh
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hh

/-- For the manuscript's exponent (p>d), the skew kernel gives a
continuous matrix representative, with its integral defined at every point. -/
theorem continuous_skewHomotopy {d : ℕ} (hd : 2 ≤ d) {θ : Vec d → ℝ} {J : Vec d → Vec d}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hJm : Measurable J) (hJc : HasCompactSupport J)
    {c : Vec d} {R p : ℝ} (hR : 0 < R) (hp : (d : ℝ) < p)
    (hθB : Function.support θ ⊆ euclideanBall c R) (hJB : Function.support J ⊆ euclideanBall c R)
    (hJ : MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume) :
    Continuous (skewHomotopy θ J) := by
  have hp₁ : 1 < p := by
    have hh : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpq := Real.HolderConjugate.conjExponent hp₁
  let q := Real.conjExponent p
  let : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hqp : -(d : ℝ) < (1 - d) * q := by
    dsimp only [q, Real.conjExponent]
    rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hp₁)]
    linarith only [hp]
  have hG : MemLp (truncatedRayMajorant (d := d) (3 * R)) (ENNReal.ofReal q) volume :=
    memLp_truncatedRayMajorant (by omega) (by positivity) hpq.symm.pos hqp
  let f (j : Fin d) := fun z => J z j
  have hfi (j : Fin d) : Integrable (f j) := integrable_coordinate_of_memLp_compact hp₁.le hJm hJc hJ j
  have hfc (j : Fin d) : HasCompactSupport (f j) := hJc.comp_left (g := fun v : Vec d => v j) rfl
  have hfB (j : Fin d) : Function.support (f j) ⊆ euclideanBall c R := fun z hz =>
    hJB (fun h => hz (congrFun h j))
  have hfp (j : Fin d) : MemLp (f j) (ENNReal.ofReal p) volume :=
    hJ.mono ((measurable_pi_apply j).comp hJm).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact abs_apply_le_vecEuclideanNorm _ _)
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hsec (i j : Fin d) (x : Vec d) : Integrable (fun z => rayKernel θ x z i * f j z) :=
    integrable_rayComponent_section_of_majorant hd hθ.continuous (hfi j) hR ((norm_nonneg _).trans (hM 0))
      hθB (fun y => by simpa only [Real.norm_eq_abs] using hM y) (hfB j) i x
      (integrable_pair_order_one (hfp j) hG x)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have he : (fun x => skewHomotopy θ J x i j) = fun x => rayComponent θ (f j) i x - rayComponent θ (f i) j x :=
    funext fun x => integral_sub (hsec i j x) (hsec j i x)
  rw [he]
  exact (continuous_rayComponent hd hθ hθc (hfi j) (hfc j) hR hp hθB (hfB j) (hfp j) i).sub
    (continuous_rayComponent hd hθ hθc (hfi i) (hfc i) hR hp hθB (hfB i) (hfp i) j)

end IsotropicDrift.Foundations.DeRham
