/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenGradient
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Green gradient potentials of (L^{2d}) sources

Section 9 of an earlier version. The Newton part uses the global
translation estimate. The regular part uses the Hessian bound and the
diameter of the evaluation ball.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE

noncomputable section

variable {d : ℕ}

local notation "p₀" => (2 * (d : ℝ))
local notation "q₀" => ((2 * (d : ℝ)) / (2 * (d : ℝ) - 1))

private theorem q_conj (hd : 2 ≤ d) : Real.HolderConjugate p₀ q₀ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.HolderConjugate.conjExponent (by linarith : 1 < p₀)

private theorem dim_div_q (hd : 2 ≤ d) : (d : ℝ) / q₀ = d - 1 / 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  field_simp

private theorem measurable_kernel_component (i : Fin d) :
    Measurable (fun x : Vec d => newtonKernel x i) :=
  (measurable_pi_apply i).comp measurable_newtonKernel

private theorem reflected_ball (x : Vec d) {R : ℝ} (hR : 0 < R) :
    (fun y : Vec d => x - y) ⁻¹' euclideanBall 0 R = euclideanBall x R := by
  ext y
  rw [mem_preimage, mem_euclideanBall_iff_vecEuclideanNorm_lt hR,
    mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_zero, vecEuclideanNorm_sub_comm]

private theorem poles_subset_eval_ball {c x : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hx : x ∈ euclideanClosedBall c R) :
    euclideanBall c (θ * R) ⊆ euclideanBall x (2 * R) := by
  intro y hy
  have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hθ hR)).mp hy
  have hx' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hx
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * R)]
  have htri := vecEuclideanNorm_add_le (y - c) (c - x)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c x] at htri
  have hscale : θ * R ≤ R := by nlinarith
  linarith

private theorem eLpNorm_newton_pole_ball (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x : Vec d) (R θ : ℝ), 0 < R → 0 < θ → θ ≤ 1 →
      x ∈ euclideanClosedBall c R → ∀ i : Fin d,
      eLpNorm (fun y => newtonKernel (x - y) i) (ENNReal.ofReal q₀)
          (volume.restrict (euclideanBall c (θ * R))) ≤
        ENNReal.ofReal (C * R ^ (1 / 2 : ℝ)) := by
  have hq := (q_conj hd).symm.pos
  have hsub : ((d : ℝ) - 1) * q₀ < d := by
    rw [← lt_div_iff₀ hq, dim_div_q hd]
    linarith
  obtain ⟨C, hC, h⟩ := eLpNorm_newtonKernel_ball hd hq hsub
  refine ⟨C * (2 : ℝ) ^ (1 / 2 : ℝ), by positivity, fun c x R θ hR hθ hθ' hx i => ?_⟩
  have h2R : 0 < 2 * R := by positivity
  have htr := (Measure.measurePreserving_sub_left volume x).restrict_preimage_emb
    (Homeomorph.subLeft x).measurableEmbedding (euclideanBall 0 (2 * R))
  rw [reflected_ball x h2R] at htr
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (poles_subset_eval_ball hR hθ hθ' hx))).trans ?_
  change eLpNorm ((fun z => newtonKernel z i) ∘ (fun y : Vec d => x - y)) _ _ ≤ _
  rw [eLpNorm_comp_measurePreserving (measurable_kernel_component i).aestronglyMeasurable htr]
  refine (eLpNorm_mono_real (measurable_kernel_component i).aestronglyMeasurable
    (fun z => abs_apply_le_vecEuclideanNorm (newtonKernel z) i)).trans ?_
  have h0 := h 0 (2 * R) h2R
  simp only [sub_zero] at h0
  refine h0.trans_eq ?_
  rw [show 1 - (d : ℝ) + d / q₀ = 1 / 2 by rw [dim_div_q hd]; ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le, mul_assoc]

private theorem eLpNorm_newton_pole_sub (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x x' : Vec d) (i : Fin d) (s : Set (Vec d)),
      eLpNorm (fun y => newtonKernel (x' - y) i - newtonKernel (x - y) i) (ENNReal.ofReal q₀)
        (volume.restrict s) ≤ ENNReal.ofReal (C * vecEuclideanNorm (x' - x) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := eLpNorm_newtonKernel_sub_halfHolder hd
  refine ⟨C, hC, fun x x' i s => ?_⟩
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  have hfun : (fun y => newtonKernel (x' - y) i - newtonKernel (x - y) i) =
      (fun z => newtonKernel (z - (x - x')) i - newtonKernel z i) ∘ (fun y => x - y) := by
    funext y
    simp only [Function.comp_apply, show x - y - (x - x') = x' - y by abel]
  rw [hfun, eLpNorm_comp_measurePreserving _ (Measure.measurePreserving_sub_left volume x)]
  · simpa only [vecEuclideanNorm_sub_comm x x'] using h (x - x') i
  · exact ((measurable_kernel_component i).comp (measurable_id.sub measurable_const) |>.sub
      (measurable_kernel_component i)).aestronglyMeasurable

private theorem eLpNorm_of_ball_bound {q M R θ : ℝ} {c : Vec d} (hq : 0 < q)
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {f : Vec d → ℝ} (hf : Measurable f) (hbound : ∀ y ∈ euclideanBall c (θ * R), |f y| ≤ M) :
    eLpNorm f (ENNReal.ofReal q) (volume.restrict (euclideanBall c (θ * R))) ≤
      ENNReal.ofReal
        ((volume (euclideanBall (0 : Vec d) 1)).toReal ^ q⁻¹ * R ^ ((d : ℝ) / q) * M) := by
  have ha := ae_restrict_of_forall_mem (μ := volume) (measurableSet_euclideanBall c (θ * R)) hbound
  have hvol : volume (euclideanBall c (θ * R)) ≤ volume (euclideanBall c R) :=
    measure_mono (euclideanBall_mono (mul_nonneg hθ.le hR.le) (by nlinarith))
  have hn := volume_euclideanBall_ne_top c hR.le
  have hB := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal q) hf.aestronglyMeasurable ha
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le] at hB
  refine hB.trans ((show _ ≤ volume (euclideanBall c R) ^ q⁻¹ * ENNReal.ofReal M by
    gcongr).trans_eq ?_)
  rw [← ENNReal.ofReal_toReal hn, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hq.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    volume_euclideanBall_toReal_eq_unit_mul_of_pos c hR,
    Real.mul_rpow (pow_nonneg hR.le _) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast, ← Real.rpow_mul hR.le, div_eq_mul_inv (d : ℝ)]
  congr 1
  ring

private theorem mem_pole_closed {c y : Vec d} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hy : y ∈ euclideanBall c (θ * R)) : y ∈ euclideanClosedBall c (θ * R) :=
  (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ.le hR.le)).mpr
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hθ hR)).mp hy).le

/-- A Green gradient component has (L^q) norm at most (C R^{1/2}) in the interior
pole variable for (q=2d/(2d-1)), uniformly in the evaluation point. -/
theorem eLpNorm_ballGreenDeriv_le (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x : Vec d) {R : ℝ}, 0 < R → x ∈ euclideanClosedBall c R →
      ∀ i : Fin d, eLpNorm (ballGreenDeriv c R i x) (ENNReal.ofReal q₀)
        (volume.restrict (euclideanBall c (θ * R))) ≤ ENNReal.ofReal (C * R ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cn, hCn, hn⟩ := eLpNorm_newton_pole_ball hd
  obtain ⟨Ci, hCi, hi⟩ := abs_ballGreenImageDeriv_le d hθ.le hθ'
  let V := (volume (euclideanBall (0 : Vec d) 1)).toReal ^ q₀⁻¹
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨Cn + V * Ci, add_nonneg hCn (mul_nonneg hV hCi), fun c x R hR hx i => ?_⟩
  have hq := (q_conj hd).symm.pos
  have hp : 1 ≤ ENNReal.ofReal q₀ := by simpa using (q_conj hd).symm.lt.le
  have hI := eLpNorm_of_ball_bound hq hR hθ hθ'.le (measurable_ballGreenImageDeriv c x R i)
    (fun y hy => hi c x y hR hx (mem_pole_closed hR hθ hy) i)
  have hI' : eLpNorm (ballGreenImageDeriv c R i x) (ENNReal.ofReal q₀)
      (volume.restrict (euclideanBall c (θ * R))) ≤ ENNReal.ofReal (V * Ci * R ^ (1 / 2 : ℝ)) := by
    refine hI.trans_eq ?_
    change ENNReal.ofReal (V * R ^ ((d : ℝ) / q₀) * (Ci * R ^ (1 - (d : ℝ)))) = _
    congr 1
    calc
      _ = V * Ci * (R ^ ((d : ℝ) / q₀) * R ^ (1 - (d : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hR, dim_div_q hd, show (d : ℝ) - 1 / 2 + (1 - d) = 1 / 2 by ring]
  change eLpNorm (-(fun y => newtonKernel (x - y) i) - ballGreenImageDeriv c R i x) _ _ ≤ _
  refine (eLpNorm_sub_le hp).trans ?_
  rw [eLpNorm_neg]
  refine (add_le_add (hn c x R θ hR hθ hθ'.le hx i) hI').trans_eq ?_
  have hR' := Real.rpow_nonneg hR.le (1 / 2 : ℝ)
  rw [← ENNReal.ofReal_add (mul_nonneg hCn hR') (mul_nonneg (mul_nonneg hV hCi) hR'), add_mul]

private theorem distance_le_diameter {c x x' : Vec d} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ euclideanClosedBall c R) (hx' : x' ∈ euclideanClosedBall c R) :
    vecEuclideanNorm (x' - x) ≤ 2 * R := by
  have h := vecEuclideanNorm_add_le (x' - c) (c - x)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c x] at h
  have hm := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hx
  have hm' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hx'
  linarith

private theorem eLpNorm_image_sub_bound (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x x' : Vec d) {R : ℝ}, 0 < R →
      x ∈ euclideanClosedBall c R → x' ∈ euclideanClosedBall c R → ∀ i : Fin d,
      eLpNorm (ballGreenImageDeriv c R i x' - ballGreenImageDeriv c R i x) (ENNReal.ofReal q₀)
        (volume.restrict (euclideanBall c (θ * R))) ≤
        ENNReal.ofReal (C * vecEuclideanNorm (x' - x) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Ci, hCi, hi⟩ := abs_ballGreenImageDeriv_sub_le d hθ.le hθ'
  let V := (volume (euclideanBall (0 : Vec d) 1)).toReal ^ q₀⁻¹
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨V * Ci * (2 : ℝ) ^ (1 / 2 : ℝ), by positivity, fun c x x' R hR hx hx' i => ?_⟩
  let δ := vecEuclideanNorm (x' - x)
  have hδ : 0 ≤ δ := vecEuclideanNorm_nonneg _
  have hmax (y : Vec d) : max δ (vecEuclideanNorm (y - y)) = δ := by
    simp only [sub_self]
    have hz : vecEuclideanNorm (0 : Vec d) = 0 := by simp [vecEuclideanNorm, vecNormSq, vecDot]
    rw [hz, max_eq_left hδ]
  have hI := eLpNorm_of_ball_bound (q_conj hd).symm.pos hR hθ hθ'.le
    ((measurable_ballGreenImageDeriv c x' R i).sub (measurable_ballGreenImageDeriv c x R i))
    (fun y hy => by
      have h := hi c x x' y y hR hx hx' (mem_pole_closed hR hθ hy) (mem_pole_closed hR hθ hy) i
      rwa [hmax y] at h)
  refine hI.trans (ENNReal.ofReal_le_ofReal ?_)
  change V * R ^ ((d : ℝ) / q₀) * (Ci * R ^ (-(d : ℝ)) * δ) ≤ _
  have hs : δ ≤ (2 * R) ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := by
    calc
      δ = δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hδ (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hδ (distance_le_diameter hR hx hx') (by norm_num))
        (Real.rpow_nonneg hδ _)
  calc
    _ = V * Ci * R ^ (-(1 / 2 : ℝ)) * δ := by
      calc
        _ = V * Ci * (R ^ ((d : ℝ) / q₀) * R ^ (-(d : ℝ))) * δ := by ring
        _ = _ := by
          rw [← Real.rpow_add hR, dim_div_q hd, show (d : ℝ) - 1 / 2 + -d = -(1 / 2) by ring]
    _ ≤ V * Ci * R ^ (-(1 / 2 : ℝ)) * ((2 * R) ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
      calc
        _ = V * Ci * (2 : ℝ) ^ (1 / 2 : ℝ) *
            (R ^ (-(1 / 2 : ℝ)) * R ^ (1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ) := by ring
        _ = _ := by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, mul_one]

/-- The Green gradient difference has (L^q) norm at most (C |x'-x|^{1/2})
in the interior pole variable for (q=2d/(2d-1)). -/
theorem eLpNorm_ballGreenDeriv_sub_le (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c x x' : Vec d) {R : ℝ}, 0 < R →
      x ∈ euclideanClosedBall c R → x' ∈ euclideanClosedBall c R → ∀ i : Fin d,
      eLpNorm (ballGreenDeriv c R i x' - ballGreenDeriv c R i x) (ENNReal.ofReal q₀)
        (volume.restrict (euclideanBall c (θ * R))) ≤
        ENNReal.ofReal (C * vecEuclideanNorm (x' - x) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cn, hCn, hn⟩ := eLpNorm_newton_pole_sub hd
  obtain ⟨Ci, hCi, hi⟩ := eLpNorm_image_sub_bound hd hθ hθ'
  refine ⟨Cn + Ci, add_nonneg hCn hCi, fun c x x' R hR hx hx' i => ?_⟩
  let n : Vec d → ℝ := fun y => newtonKernel (x' - y) i - newtonKernel (x - y) i
  let v := ballGreenImageDeriv c R i x' - ballGreenImageDeriv c R i x
  have he : ballGreenDeriv c R i x' - ballGreenDeriv c R i x = -n - v := by
    funext y
    simp only [ballGreenDeriv, Pi.sub_apply, Pi.neg_apply, n, v]
    ring
  have hp : 1 ≤ ENNReal.ofReal q₀ := by simpa using (q_conj hd).symm.lt.le
  rw [he]
  refine (eLpNorm_sub_le hp).trans ?_
  rw [eLpNorm_neg]
  refine (add_le_add (hn x x' i _) (hi c x x' hR hx hx' i)).trans_eq ?_
  have hδ := Real.rpow_nonneg (vecEuclideanNorm_nonneg (x' - x)) (1 / 2 : ℝ)
  rw [← ENNReal.ofReal_add (mul_nonneg hCn hδ) (mul_nonneg hCi hδ), add_mul]

/-- Hölder's inequality with an explicit real upper bound on the kernel norm. -/
theorem abs_integral_mul_le_of_eLpNorm {μ : Measure (Vec d)} {p q M : ℝ}
    (hpq : Real.HolderConjugate p q) {f k : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ)
    (hk : eLpNorm k (ENNReal.ofReal q) μ ≤ ENNReal.ofReal M) (hM : 0 ≤ M) :
    |∫ y, k y * f y ∂μ| ≤ M * (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  have hk' : MemLp k (ENNReal.ofReal q) μ := hk.trans_lt ENNReal.ofReal_lt_top
  have hp : MemLp (k * f) 1 μ := hk'.mul hf
  have hb : eLpNorm (k * f) 1 μ ≤ eLpNorm k (ENNReal.ofReal q) μ * eLpNorm f (ENNReal.ofReal p) μ :=
    eLpNorm_smul_le_mul_eLpNorm hk'.aestronglyMeasurable hf.aestronglyMeasurable
  have h := enorm_integral_le_lintegral_enorm (μ := μ) (k * f)
  rw [← eLpNorm_one_eq_lintegral_enorm hp.aestronglyMeasurable] at h
  have hm : eLpNorm k (ENNReal.ofReal q) μ * eLpNorm f (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ := by gcongr
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (h.trans (hb.trans hm))
  simpa only [Pi.mul_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
    Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using ht

/-- The evaluation derivative kernel integrated against an interior scalar load. -/
def ballGreenGradientPotential (c : Vec d) (R θ : ℝ) (f : Vec d → ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  ∫ y in euclideanBall c (θ * R), ballGreenDeriv c R i x y * f y

/-- The uniform and half-Hölder bounds on the ball Green gradient potential of an
(L^{2d}) interior source. The same constant controls both bounds componentwise. -/
theorem ballGreenGradientPotential_bounds (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal p₀) (volume.restrict (euclideanBall c (θ * R))) →
      ∀ i : Fin d,
      (∀ x ∈ euclideanClosedBall c R, |ballGreenGradientPotential c R θ f i x| ≤
        C * R ^ (1 / 2 : ℝ) *
          (eLpNorm f (ENNReal.ofReal p₀) (volume.restrict (euclideanBall c (θ * R)))).toReal) ∧
      (∀ x ∈ euclideanClosedBall c R, ∀ x' ∈ euclideanClosedBall c R,
        |ballGreenGradientPotential c R θ f i x' - ballGreenGradientPotential c R θ f i x| ≤
          C * vecEuclideanNorm (x' - x) ^ (1 / 2 : ℝ) *
            (eLpNorm f (ENNReal.ofReal p₀) (volume.restrict (euclideanBall c (θ * R)))).toReal) := by
  obtain ⟨Cb, hCb, hb⟩ := eLpNorm_ballGreenDeriv_le hd hθ hθ'
  obtain ⟨Cd, hCd, hdiff⟩ := eLpNorm_ballGreenDeriv_sub_le hd hθ hθ'
  refine ⟨max Cb Cd, hCb.trans (le_max_left _ _), fun c R hR f hf i => ⟨?_, ?_⟩⟩
  · intro x hx
    exact abs_integral_mul_le_of_eLpNorm (q_conj hd) hf
      ((hb c x hR hx i).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _))))
      (mul_nonneg (hCb.trans (le_max_left _ _)) (Real.rpow_nonneg hR.le _))
  · intro x hx x' hx'
    let μ : Measure (Vec d) := volume.restrict (euclideanBall c (θ * R))
    let _ : ENNReal.HolderConjugate (ENNReal.ofReal q₀) (ENNReal.ofReal p₀) :=
      (q_conj hd).symm.ennrealOfReal
    have hintegrable (z : Vec d) (hz : z ∈ euclideanClosedBall c R) :
        Integrable (fun y => ballGreenDeriv c R i z y * f y) μ := by
      have hm : MemLp (ballGreenDeriv c R i z) (ENNReal.ofReal q₀) μ :=
        (hb c z hR hz i).trans_lt ENNReal.ofReal_lt_top
      exact memLp_one_iff_integrable.mp (hm.fun_mul hf)
    have hrewrite :
        ballGreenGradientPotential c R θ f i x' - ballGreenGradientPotential c R θ f i x =
          ∫ y, (ballGreenDeriv c R i x' - ballGreenDeriv c R i x) y * f y ∂μ := by
      simp only [ballGreenGradientPotential, Pi.sub_apply, sub_mul]
      rw [integral_sub (hintegrable x' hx') (hintegrable x hx)]
    rw [hrewrite]
    have hr := Real.rpow_nonneg (vecEuclideanNorm_nonneg (x' - x)) (1 / 2 : ℝ)
    exact abs_integral_mul_le_of_eLpNorm (q_conj hd) hf
      ((hdiff c x x' hR hx hx' i).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)))
      (mul_nonneg (hCb.trans (le_max_left _ _)) hr)

end

end IsotropicDrift.Foundations.NewtonGreen
