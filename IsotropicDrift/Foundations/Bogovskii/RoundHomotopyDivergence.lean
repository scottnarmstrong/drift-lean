/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundHomotopySobolev
public import IsotropicDrift.Foundations.Bogovskii.SkewSegmentIdentity
import IsotropicDrift.Foundations.Bogovskii.CurrentKernel

/-!
# Ambient column divergence of the supported round potential

For the Bogovskiĭ operators and Section 4 of an earlier version. The solenoidality condition concerns
the current extended by zero to the ambient space.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- For a supported solenoidal current, the pointwise round homotopy
has ambient column divergence equal to the original current. -/
theorem has_column_divergence_roundHomotopy {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq : (d : ℝ) < q) {c : Vec d} {R : ℝ} (hR : 0 < R)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c R) (hθone : (∫ x, θ x) = 1)
    {J : Vec d → Vec d}
    (hJ : ∀ i : Fin d, MemLp (fun x => J x i) (ENNReal.ofReal q) (volumeOn (euclideanBall c R)))
    (hsol : DeRham.is_solenoidal ((euclideanBall c R).indicator J)) :
    DeRham.has_column_divergence (roundHomotopy c R θ J) ((euclideanBall c R).indicator J) := by
  let U := euclideanBall c R
  let hU := isOpen_euclideanBall c R
  let p := ENNReal.ofReal q
  have hq₂ : 2 < q := (show (2 : ℝ) ≤ d by exact_mod_cast hd).trans_lt hq
  let : IsFiniteMeasure (volumeOn U) :=
    (isOpenBoundedConvexDomain_euclideanBall c hR).isFiniteMeasure_volumeOn
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mpr (by linarith)
  let S (i : Fin d) := (hJ i).aestronglyMeasurable.aemeasurable
  let G : Vec d → Vec d := fun x i => (S i).mk _ x
  have hGm (i : Fin d) : Measurable (fun x => G x i) := (S i).measurable_mk
  have hde (i : Fin d) : (fun x => J x i) =ᵐ[volumeOn U] fun x => G x i := (S i).ae_eq_mk
  let F := U.indicator G
  have hFe (i : Fin d) : (fun x => F x i) =ᵐ[volume] (fun x => U.indicator J x i) := by
    have h := (ae_restrict_iff' hU.measurableSet).mp (hde i)
    filter_upwards [h] with x hx
    by_cases hxU : x ∈ U
    · simp only [F, indicator_of_mem hxU, hx hxU]
    · simp only [F, indicator_of_notMem hxU]
  have hsolF : DeRham.is_solenoidal F := by
    intro φ
    rw [← hsol φ]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hFe] with x hx
    simp_rw [hx]
    rfl
  have hFc (i : Fin d) : (fun x => F x i) = U.indicator (fun x => G x i) := by
    funext x
    by_cases hx : x ∈ U
    · simp only [F, indicator_of_mem hx]
    · simp only [F, indicator_of_notMem hx, Pi.zero_apply]
  have hFm (i : Fin d) : Measurable (fun x => F x i) := by
    rw [hFc]
    exact (hGm i).indicator hU.measurableSet
  have hGi (i : Fin d) : IntegrableOn (fun x => G x i) U :=
    ((memLp_congr_ae (hde i)).mp (hJ i)).integrable hp
  have hF (i : Fin d) : Integrable (fun x => F x i) := by
    rw [hFc]
    exact (hGi i).integrable_indicator hU.measurableSet
  have hθzero (x : Vec d) (hx : x ∉ U) : θ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (hθs hs))
  have hFmom (i k : Fin d) : Integrable (fun z => F z i * z k) := by
    let M := R + vecEuclideanNorm c
    have hb (z : Vec d) (hz : z ∈ U) : |z k| ≤ M := by
      have h := vecEuclideanNorm_add_le (z - c) c
      rw [sub_add_cancel] at h
      exact (abs_apply_le_vecEuclideanNorm _ _).trans
        (h.trans (add_le_add_left ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hz).le _))
    have hm : IntegrableOn (fun z => G z i * z k) U :=
      (hGi i).mul_bdd (continuous_apply k).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
        exact hb z hz)
    have he : (fun z => F z i * z k) = U.indicator (fun z => G z i * z k) := by
      funext z
      rw [congrFun (hFc i) z]
      change (U.indicator (fun z => G z i) z) * z k = _
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    rw [he]
    exact hm.integrable_indicator hU.measurableSet
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθmom (i : Fin d) : Integrable (fun y => θ y * y i) :=
    (hθ.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hθc.mul_right
  have hEq (i : Fin d) := weightedAffineCurrent_ae_eq_integral_roundHomotopyKernel hd
    (hFm i) (hF i) hθ.continuous.measurable hθi (hFmom i) hθmom
  have hKae : affineSkewCurrent θ F =ᵐ[volume] roundHomotopy c R θ J := by
    filter_upwards [ae_all_iff.mpr hEq] with x hx
    ext i j
    obtain ⟨Aᵢ, _, hRi⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs i
    obtain ⟨Aⱼ, _, hRj⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs j
    have he (k l : Fin d) :
        (∫ z, F z k * roundHomotopyKernel θ x z l) =
          ∫ z in U, roundHomotopyKernel θ x z l * J z k := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun z hz => by
        simp only [F, indicator_of_notMem hz, Pi.zero_apply, zero_mul])]
      apply integral_congr_ae
      filter_upwards [hde k, ae_restrict_mem hU.measurableSet] with z hz hzU
      simp only [F, indicator_of_mem hzU, ← hz, mul_comm]
    change weightedAffineCurrent (fun s => 1 - s) (fun z => F z j) θ x i -
        weightedAffineCurrent (fun s => 1 - s) (fun z => F z i) θ x j = _
    rw [congrFun (hx j) i, congrFun (hx i) j, he, he]
    by_cases hxu : x ∈ U
    · rw [← integral_sub (hRi x hxu (hJ j)).1 (hRj x hxu (hJ i)).1]
      rfl
    · have hz := roundHomotopy_eq_zero_of_notMem_ball hR hθzero hxu (F := J)
      rw [hz]
      change _ = (0 : ℝ)
      have hzero (k l : Fin d) : (∫ z in U, roundHomotopyKernel θ x z l * J z k) = 0 := by
        rw [setIntegral_congr_fun hU.measurableSet (g := fun _ => 0) (fun z hz => by
          simp only [roundHomotopyKernel_eq_zero_of_notMem_ball hR hθzero hxu hz, Pi.zero_apply, zero_mul]),
          integral_zero]
      rw [hzero, hzero, sub_zero]
  have H := has_column_divergence_affineSkewCurrent hθ.continuous.measurable hθi hθone
    hθmom hFm hF hFmom hsolF
  intro j φ
  have hJφ : (∫ x, U.indicator J x j * φ x) = ∫ x, F x j * φ x := by
    apply integral_congr_ae
    filter_upwards [hFe j] with x hx
    rw [hx]
  rw [hJφ, H j φ]
  congr 1
  apply integral_congr_ae
  filter_upwards [hKae] with x hx
  rw [hx]

end IsotropicDrift.Foundations.Bogovskii
