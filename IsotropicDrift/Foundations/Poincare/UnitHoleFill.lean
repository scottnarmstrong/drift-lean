/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.UnitInversion
public import IsotropicDrift.Foundations.Poincare.AnnularPoincare
import IsotropicDrift.Foundations.Poincare.Pullback
public import PDEFoundation.Sobolev.ClassicalGradient
import PDEFoundation.Sobolev.H1.Smooth
import IsotropicDrift.Foundations.Poincare.SegmentPoincare
import PDEFoundation.Sobolev.H1.Pairing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Filling a round hole from its own collar

Reflect the mean-centered function through the unit sphere
and cut it off strictly within the inner reciprocal collar. The energy cost
depends on the collar ratio and the dimension.
-/

public section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private noncomputable def holeCutoff (s : ℝ) (x : Vec d) : ℝ :=
  Real.smoothTransition ((vecNormSq x - s) / (1 - s))

private theorem contDiff_holeCutoff (s : ℝ) : ContDiff ℝ 1 (holeCutoff (d := d) s) := by
  have h : ContDiff ℝ 1 (fun x : Vec d => vecNormSq x) := by
    simpa only [euclideanSqDist, sub_zero] using
      ((contDiff_euclideanSqDist_left (0 : Vec d)).of_le (by simp) :
        ContDiff ℝ 1 (fun x => euclideanSqDist x 0))
  exact Real.smoothTransition.contDiff.comp ((h.sub contDiff_const).div_const _)

private theorem holeCutoff_eq_zero {s : ℝ} (hs : s < 1) {x : Vec d}
    (hx : vecNormSq x ≤ s) : holeCutoff s x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr hs.le))

private theorem eventually_holeCutoff_eq_zero {s : ℝ} (hs : s < 1) {x : Vec d}
    (hx : vecNormSq x < s) : ∀ᶠ y in 𝓝 x, holeCutoff s y = 0 := by
  have hc : Continuous (fun y : Vec d => vecNormSq y) := by
    simpa only [euclideanSqDist, sub_zero] using continuous_euclideanSqDist_left (0 : Vec d)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact holeCutoff_eq_zero hs hy.le

private noncomputable def unitHoleFill (s c : ℝ) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  c + holeCutoff s x * (u (unitInversion x) - c)

private theorem contDiff_unitHoleFill {s : ℝ} (hs : 0 < s) (hs' : s < 1) (c : ℝ)
    {u : Vec d → ℝ} (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (unitHoleFill s c u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · have hlt : vecNormSq x < s := by
      simpa [hx, vecNormSq_eq_sum_sq] using hs
    have hc : ContDiffAt ℝ 1 (fun _ : Vec d => c) x := contDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_holeCutoff_eq_zero hs' hlt] with y hy
    simp only [unitHoleFill, hy, zero_mul, add_zero]
  · have hx' : x ∈ ({0}ᶜ : Set (Vec d)) := hx
    have hi := (contDiffOn_unitInversion x hx').contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hx')
    exact contDiffAt_const.add ((contDiff_holeCutoff s).contDiffAt.mul
      ((hu.contDiffAt.comp x hi).sub contDiffAt_const))

private theorem unitHoleFill_eq_on_sphere {s : ℝ} (hs : s < 1) (c : ℝ)
    (u : Vec d → ℝ) : EqOn (unitHoleFill s c u) u (euclideanSphere 0 1) := by
  intro x hx
  have hx' : vecNormSq x = 1 := by
    simpa only [euclideanSphere, euclideanSqDist, sub_zero, one_pow, mem_ofPred_eq] using hx
  simp only [unitHoleFill, holeCutoff, unitInversion, hx', inv_one, one_smul,
    div_self (sub_ne_zero.mpr hs.ne'), Real.smoothTransition.one, one_mul]
  ring

private theorem continuousOn_inversionEnergy :
    ContinuousOn
      (fun x : Vec d => ∑ i : Fin d, vecNormSq (fderiv ℝ unitInversion x (basisVec i))) {0}ᶜ := by
  have h := (contDiffOn_unitInversion (d := d)).continuousOn_fderiv_of_isOpen
    isClosed_singleton.isOpen_compl le_rfl
  have hnorm : Continuous (fun x : Vec d => vecNormSq x) := by
    simpa only [euclideanSqDist, sub_zero] using continuous_euclideanSqDist_left (0 : Vec d)
  exact continuousOn_finsetSum _ fun i _ =>
    hnorm.comp_continuousOn (h.clm_apply continuousOn_const)

private theorem inverseEnergy_bound {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Vec d, a ≤ vecEuclideanNorm x → vecEuclideanNorm x ≤ 1 →
      (∑ i : Fin d, vecNormSq (fderiv ℝ unitInversion x (basisVec i))) ≤ M := by
  let K : Set (Vec d) := euclideanClosedBall 0 1 ∩
    {x | a ≤ vecEuclideanNorm x}
  have hK : IsCompact K := (isCompact_euclideanClosedBall _ zero_le_one).inter_right
    (isClosed_le continuous_const continuous_vecEuclideanNorm)
  have hsub : K ⊆ {0}ᶜ := fun x hx => (vecEuclideanNorm_pos_iff.mp (ha.trans_le hx.2))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuousOn_inversionEnergy.mono hsub)
  exact ⟨max M 0, le_max_right _ _, fun x hx h₁ =>
    (le_abs_self _).trans ((hM x ⟨(mem_euclideanClosedBall_iff_vecEuclideanNorm_le
      zero_le_one).mpr (by simpa only [sub_zero] using h₁), hx⟩).trans (le_max_left _ _))⟩

private theorem cutoffEnergy_bound (s : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x ∈ euclideanClosedBall (0 : Vec d) 1,
      vecNormSq (classicalGradient (holeCutoff s) x) ≤ N := by
  have h : Continuous (classicalGradient (holeCutoff (d := d) s)) :=
    (contDiff_holeCutoff s).continuous_classicalGradient
  have hn : Continuous (fun x : Vec d => vecNormSq x) := by
    simpa only [euclideanSqDist, sub_zero] using continuous_euclideanSqDist_left (0 : Vec d)
  obtain ⟨N, hN⟩ := (isCompact_euclideanClosedBall (0 : Vec d) zero_le_one)
    |>.exists_bound_of_continuousOn (hn.comp h).continuousOn
  exact ⟨max N 0, le_max_right _ _, fun x hx =>
    (le_abs_self _).trans ((hN x hx).trans (le_max_left _ _))⟩

private theorem classicalGradient_unitHoleFill {s c : ℝ} {x : Vec d} (hx : x ≠ 0)
    {u : Vec d → ℝ} (hu : ContDiff ℝ 1 u) :
    classicalGradient (unitHoleFill s c u) x =
      (u (unitInversion x) - c) • classicalGradient (holeCutoff s) x +
        holeCutoff s x • pullbackGradient unitInversion (classicalGradient u) x := by
  have hx' : x ∈ ({0}ᶜ : Set (Vec d)) := hx
  have hi := (contDiffOn_unitInversion.differentiableOn (by simp) x hx')
    |>.differentiableAt (isClosed_singleton.isOpen_compl.mem_nhds hx')
  have hu' := hu.differentiable (by simp) (unitInversion x)
  have hθ := (contDiff_holeCutoff s).differentiable (by simp) x
  have hcomp := hu'.hasFDerivAt.comp x hi.hasFDerivAt
  have h := (hθ.hasFDerivAt.mul (hcomp.sub_const c)).const_add c
  ext i
  rw [classicalGradient_apply, show fderiv ℝ (unitHoleFill s c u) x = _ from h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pullbackGradient,
    classicalGradient_apply, ← fderiv_apply_eq_vecDot_classicalGradient, Function.comp_apply]
  exact add_comm _ _

private theorem unitHoleFill_energy_pointwise {s c N M a : ℝ} {u : Vec d → ℝ}
    (hu : ContDiff ℝ 1 u) (ha : 0 < a) {x : Vec d}
    (hx : a ≤ vecEuclideanNorm x)
    (hcut : vecNormSq (classicalGradient (holeCutoff s) x) ≤ N)
    (hinv : (∑ i : Fin d, vecNormSq (fderiv ℝ unitInversion x (basisVec i))) ≤ M) :
    vecNormSq (classicalGradient (unitHoleFill s c u) x) ≤
      2 * (N * (u (unitInversion x) - c) ^ 2 +
        M * vecNormSq (classicalGradient u (unitInversion x))) := by
  rw [classicalGradient_unitHoleFill (vecEuclideanNorm_pos_iff.mp (ha.trans_le hx)) hu]
  apply (vecNormSq_add_le _ _).trans
  simp only [vecNormSq_smul]
  have hθ := Real.smoothTransition.nonneg ((vecNormSq x - s) / (1-s))
  have hθ' := Real.smoothTransition.le_one ((vecNormSq x - s) / (1-s))
  change 0 ≤ holeCutoff s x at hθ
  change holeCutoff s x ≤ 1 at hθ'
  have hθsq : holeCutoff s x ^ 2 ≤ 1 :=
    (sq_le_sq₀ hθ zero_le_one).mpr hθ' |>.trans_eq (one_pow 2)
  have hG : vecNormSq (pullbackGradient unitInversion (classicalGradient u) x) ≤
      M * vecNormSq (classicalGradient u (unitInversion x)) :=
    (vecNormSq_pullbackGradient_le _ _ _).trans
      (by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hinv (vecNormSq_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left hcut (sq_nonneg (u (unitInversion x) - c))
  have h2 := mul_le_mul_of_nonneg_right hθsq
    (vecNormSq_nonneg (pullbackGradient unitInversion (classicalGradient u) x))
  rw [one_mul] at h2
  have h2' := h2.trans hG
  rw [mul_comm N]
  linarith only [h1, h2']

/-- Filling the unit ball from a fixed exterior collar costs a bounded multiple
of the collar energy. The fill has the original boundary values. -/
theorem exists_unitHoleFill_energy (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, ContDiff ℝ 1 u →
      ∃ v : Vec d → ℝ, ContDiff ℝ 1 v ∧ EqOn v u (euclideanSphere 0 1) ∧
        (∫ x in euclideanBall 0 1, vecNormSq (classicalGradient v x)) ≤
          C * ∫ x in roundAnnulus 0 1 q, vecNormSq (classicalGradient u x) := by
  let B := roundAnnulus (0 : Vec d) 1 q
  let A := roundAnnulus (0 : Vec d) q⁻¹ 1
  let s := ((q⁻¹)^2 + 1) / 2
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqi : 0 < q⁻¹ := inv_pos.mpr hq0
  have hqi' : q⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hq)
  have hsq : (q⁻¹)^2 < 1 := (sq_lt_sq₀ hqi.le zero_le_one).mpr hqi' |>.trans_eq (one_pow 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s < 1 := by dsimp [s]; linarith only [hsq]
  obtain ⟨M, hM, hInv⟩ := inverseEnergy_bound (d := d) hqi
  obtain ⟨N, hN, hCut⟩ := cutoffEnergy_bound (d := d) s
  obtain ⟨P, hP, hPoi⟩ := exists_poincare_sq_on_roundAnnulus_one (d := d) hd hq
  let D := (NNReal.sqrt (d : ℝ≥0) : ℝ) ^ d
  refine ⟨2 * D * (N * P + M), by positivity, fun u hu => ?_⟩
  let c := integralAverage B u
  let v := unitHoleFill s c u
  have hv := contDiff_unitHoleFill hs hs' c hu
  refine ⟨v, hv, unitHoleFill_eq_on_sphere hs' c u, ?_⟩
  let b := fun x : Vec d => (u x - c) ^ 2
  let e := fun x : Vec d => vecNormSq (classicalGradient u x)
  have hBo := isOpen_roundAnnulus (0 : Vec d) 1 q
  have hBb : Bornology.IsBounded B :=
    (isCompact_euclideanClosedBall (0 : Vec d) hq0.le).isBounded.subset
      (fun x hx => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hq0.le).mpr
        ((mem_euclideanBall_iff_vecEuclideanNorm_lt hq0).mp hx.1).le)
  let H := H1Function.ofContDiffOnIsSobolevRegularDomain
    ⟨hBo.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hBb⟩ hu
  have hBfin := volume_roundAnnulus_lt_top (0 : Vec d) 1 hq0.le
  have hb := integrableOn_sq_sub_const (A := B) H Subset.rfl hBfin c
  have he := integrableOn_vecNormSq_of_memVectorL2On H.gradMemL2
  have hba : IntegrableOn b B := hb
  have hea : IntegrableOn e B := he
  have hbe : (∫ x in B, b x) ≤ P * ∫ x in B, e x := hPoi H
  have hL := lipschitzOnWith_unitInversion_exterior.mono (fun x (hx : x ∈ B) =>
    by
      change 1 ≤ vecEuclideanNorm x
      simpa only [sub_zero] using ((mem_roundAnnulus (z := (0 : Vec d)) zero_le_one hq0).mp hx).1.le)
  have hmaps : MapsTo unitInversion A B := mapsTo_unitInversion_roundAnnulus hq
  have hinv : LeftInvOn unitInversion unitInversion A := fun x _ => unitInversion_involutive x
  have hmap := map_volume_restrict_le_of_inverse measurable_unitInversion hmaps hinv hL
  have hcomp (f : Vec d → ℝ) (hf : IntegrableOn f B) : IntegrableOn (f ∘ unitInversion) A := by
    have hf' := (hf.smul_measure (c := (NNReal.sqrt (d : ℝ≥0) : ℝ≥0∞) ^ d)
      (by finiteness)).mono_measure hmap
    exact hf'.comp_aemeasurable measurable_unitInversion.aemeasurable
  have hIntB := setIntegral_comp_le_of_inverse measurable_unitInversion hmaps hinv hL
    hba (fun _ => sq_nonneg _)
  have hIntE := setIntegral_comp_le_of_inverse measurable_unitInversion hmaps hinv hL
    hea (fun _ => vecNormSq_nonneg _)
  have hAmeas := (isOpen_roundAnnulus (0 : Vec d) q⁻¹ 1).measurableSet
  have heq :
      (∫ x in euclideanBall (0 : Vec d) 1, vecNormSq (classicalGradient v x)) =
        ∫ x in A, vecNormSq (classicalGradient v x) := by
    have hsub : A ⊆ euclideanBall (0 : Vec d) 1 := sdiff_subset
    have he : euclideanBall (0 : Vec d) 1 ∩ A = A := inter_eq_self_of_subset_right hsub
    rw [← he, ← setIntegral_indicator hAmeas]
    refine setIntegral_congr_fun (isOpen_euclideanBall _ _).measurableSet fun x hx => ?_
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
    · rw [indicator_of_notMem hxA]
      have hxc : x ∈ euclideanClosedBall (0 : Vec d) q⁻¹ := by
        by_contra hn
        exact hxA ⟨hx, hn⟩
      have hxlt : vecNormSq x < s := by
        change euclideanSqDist x 0 ≤ (q⁻¹)^2 at hxc
        rw [euclideanSqDist, sub_zero] at hxc
        dsimp [s]
        linarith only [hxc, hsq]
      have hzero : v =ᶠ[𝓝 x] fun _ => c := by
        filter_upwards [eventually_holeCutoff_eq_zero hs' hxlt] with y hy
        simp only [v, unitHoleFill, hy, zero_mul, add_zero]
      have hg : classicalGradient v x = 0 := by
        ext i
        rw [classicalGradient_apply, hzero.fderiv_eq]
        simp
      rw [hg, vecNormSq_eq_sum_sq]
      simp
  rw [heq]
  have hVb : Bornology.IsBounded A :=
    (isCompact_euclideanClosedBall (0 : Vec d) zero_le_one).isBounded.subset
      (fun x hx => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mpr
        ((mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one).mp hx.1).le)
  let V := H1Function.ofContDiffOnIsSobolevRegularDomain
    ⟨hAmeas, PDE.Bornology.IsBounded.isBoundedDomain hVb⟩ hv
  have hvc : IntegrableOn (fun x => vecNormSq (classicalGradient v x)) A :=
    integrableOn_vecNormSq_of_memVectorL2On V.gradMemL2
  have hb' : IntegrableOn (fun x => N * b (unitInversion x)) A := (hcomp b hba).const_mul N
  have he' : IntegrableOn (fun x => M * e (unitInversion x)) A := (hcomp e hea).const_mul M
  have hpt (x : Vec d) (hx : x ∈ A) :
      vecNormSq (classicalGradient v x) ≤
        2 * (N * b (unitInversion x) + M * e (unitInversion x)) := by
    have hx' := (mem_roundAnnulus (z := (0 : Vec d)) hqi.le zero_lt_one).mp hx
    simp only [sub_zero] at hx'
    exact unitHoleFill_energy_pointwise hu hqi hx'.1.le
      (hCut x ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mpr
        (by simpa only [sub_zero] using hx'.2.le)))
      (hInv x hx'.1.le hx'.2.le)
  calc
    _ ≤ ∫ x in A, 2 * (N * b (unitInversion x) + M * e (unitInversion x)) :=
      setIntegral_mono_on hvc ((hb'.add he').const_mul 2) hAmeas hpt
    _ = 2 * (N * (∫ x in A, b (unitInversion x)) + M * ∫ x in A, e (unitInversion x)) := by
      rw [integral_const_mul, integral_add hb' he', integral_const_mul, integral_const_mul]
    _ ≤ 2 * (N * (D * ∫ x in B, b x) + M * (D * ∫ x in B, e x)) := by
      gcongr
    _ ≤ 2 * (N * (D * (P * ∫ x in B, e x)) + M * (D * ∫ x in B, e x)) := by
      gcongr
    _ = _ := by ring

end IsotropicDrift.Foundations.Poincare
