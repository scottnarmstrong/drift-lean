/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import IsotropicDrift.Foundations.HarnackTools.CapacityCutoff
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Localization of the exterior Sobolev inequality

The compact-test inequality of Section 9 implies that the
set on its left is contained, a.e., in a measurable hull of the set on
its right. At a density point of the difference, a rescaled cutoff
cancels the same radial power on the two sides, leaving a positive lower
bound and a vanishing upper bound.
-/

public section

open PDE MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

variable {d : ℕ}

private theorem closedBall_volume {x : Vec d} {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal ((2 * r) ^ d) := by
  rw [Real.volume_pi_closedBall x hr, Fintype.card_fin]

private theorem closedBall_volume_real {x : Vec d} {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = (2 * r) ^ d := by
  rw [measureReal_def, closedBall_volume hr, ENNReal.toReal_ofReal (by positivity)]

private theorem local_sobolev_ball_le {U E F : Set (Vec d)} (hd : 3 ≤ d)
    (hU : IsOpen U) (hE : MeasurableSet E) (hFU : F ⊆ U)
    {CS : ℝ} (hCS : 0 ≤ CS)
    (hSob : ∀ f : H1Function U, HasCompactSupport f.toFun → tsupport f.toFun ⊆ U →
      eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict E) ≤
        ENNReal.ofReal CS * euclideanFieldELpNormOn F 2 f.grad)
    (x : Vec d) {r R : ℝ} (hR : 0 < R)
    (hsub : ball x R ⊆ U) (hin : closedBall x r ⊆ euclideanBall x (R / 2)) :
    let p := ((PDE.sobolevTwoStar d : ℝ≥0) : ℝ)
    volume.real (E ∩ closedBall x r) ^ (1 / p) ≤
      CS * (64 / R) * volume.real (F ∩ closedBall x R) ^ (1 / 2 : ℝ) := by
  intro p
  obtain ⟨f, hf, hfc, hfs, _, hfo, hfg, _⟩ :=
    exists_capacity_cutoff x (r := R / 2) (R := R) (by positivity) (half_lt_self hR)
  let C := closedBall x R
  let D := closedBall x r
  have hCB : euclideanBall x R ⊆ C := (euclideanBall_subset_supBall hR).trans ball_subset_closedBall
  have hfsU : tsupport f ⊆ U := hfs.trans ((euclideanBall_subset_supBall hR).trans hsub)
  let g := (H10Function.ofContDiff hU hf hfc hfsU).toH1Function
  have hg : g.toFun = f := rfl
  have hgg : g.grad = classicalGradient f := rfl
  have hcap := hSob g hfc hfsU
  have hp : 0 < p := by
    have he : (PDE.sobolevTwoStar d : ℝ≥0∞) = ENNReal.ofReal (PDE.sobolevConjugate d 2) :=
      PDE.sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd
    have hq : 0 < PDE.sobolevConjugate d 2 := by
      have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      unfold PDE.sobolevConjugate
      exact div_pos (by linarith only [hd']) (by linarith only [hd'])
    have h := congrArg ENNReal.toReal he
    change p = (ENNReal.ofReal (PDE.sobolevConjugate d 2)).toReal at h
    rw [ENNReal.toReal_ofReal hq.le] at h
    exact h.symm ▸ hq
  have hp₀ : (PDE.sobolevTwoStar d : ℝ≥0∞) ≠ 0 := by
    apply ENNReal.coe_ne_zero.mpr
    intro h
    apply hp.ne'
    change ((PDE.sobolevTwoStar d : ℝ≥0) : ℝ) = 0
    rw [h, NNReal.coe_zero]
  have hlo : volume (E ∩ D) ^ (1 / p) ≤ eLpNorm g.toFun (PDE.sobolevTwoStar d) (volume.restrict E) := by
    have he : (fun _ : Vec d => (1 : ℝ)) =ᵐ[volume.restrict (E ∩ D)] g.toFun := by
      filter_upwards [ae_restrict_mem (hE.inter isClosed_closedBall.measurableSet)] with y hy
      exact (hfo y (hin hy.2)).symm
    calc
      _ = eLpNorm (fun _ : Vec d => (1 : ℝ)) (PDE.sobolevTwoStar d) (volume.restrict (E ∩ D)) := by
        rw [eLpNorm_const' _ hp₀ ENNReal.coe_ne_top, enorm_one, one_mul, Measure.restrict_apply_univ]
        rfl
      _ = eLpNorm g.toFun (PDE.sobolevTwoStar d) (volume.restrict (E ∩ D)) := eLpNorm_congr_ae he
      _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono_set _ inter_subset_left)
  let W := fun y => vecEuclideanNorm (g.grad y)
  have hWm : AEStronglyMeasurable W (volume.restrict F) :=
    (g.gradMemL2.memLp_vecEuclideanNorm.mono_measure (Measure.restrict_mono_set _ hFU)).aestronglyMeasurable
  have hWs : Function.support W ⊆ C := by
    intro y hy
    by_contra hn
    have hz : fderiv ℝ f y = 0 := fderiv_of_notMem_tsupport ℝ (fun ht => hn (hCB (hfs ht)))
    have hzero : g.grad y = 0 := by
      funext i
      rw [hgg, classicalGradient, hz, zero_apply, Pi.zero_apply]
    exact hy (show W y = 0 from by
      dsimp only [W]; rw [hzero]; exact vecEuclideanNorm_eq_zero_iff.mpr rfl)
  have hs : eLpNorm W 2 (volume.restrict F) = eLpNorm W 2 (volume.restrict (F ∩ C)) := by
    rw [inter_comm F C, ← Measure.restrict_restrict isClosed_closedBall.measurableSet]
    exact (eLpNorm_restrict_eq_of_support_subset hWm hWs).symm
  have hWb (y : Vec d) : W y ≤ 64 / R := by
    change vecEuclideanNorm (g.grad y) ≤ 64 / R
    rw [hgg]
    exact (hfg y).trans_eq (by field_simp; ring)
  have hhi : euclideanFieldELpNormOn F 2 g.grad ≤
      ENNReal.ofReal (64 / R) * volume (F ∩ C) ^ (1 / 2 : ℝ) := by
    change eLpNorm W 2 (volume.restrict F) ≤ _
    rw [hs]
    refine (eLpNorm_mono (g := fun _ : Vec d => (64 / R : ℝ)) (hWm.mono_measure (Measure.restrict_mono_set _ inter_subset_left)) ?_).trans_eq ?_
    · intro y
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ 64 / R)]
      exact hWb y
    · rw [eLpNorm_const' _ (by norm_num) (by norm_num), Real.enorm_eq_ofReal (by positivity),
        Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
  have hh := hlo.trans (hcap.trans (mul_le_mul_right hhi _))
  have hCF : volume (F ∩ C) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [closedBall_volume hR.le]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCF))) hh
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCS,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 64 / R), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← mul_assoc] at ht

private theorem real_density_closedBall (H : Set (Vec d)) :
    ∀ᵐ x ∂volume.restrict H,
      Tendsto (fun r => volume.real (closedBall x r ∩ H) / volume.real (closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (Vec d)) H] with x hx
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hx
  change Tendsto (fun r => (volume (H ∩ closedBall x r) / volume (closedBall x r)).toReal)
    (𝓝[>] 0) (𝓝 ((1 : ℝ≥0∞).toReal)) at ht
  simpa only [ENNReal.toReal_one, ENNReal.toReal_div, inter_comm H _, measureReal_def] using ht

private theorem tends_small_radius {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r : ℝ => k * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have ht : Tendsto (fun r : ℝ => k * r) (𝓝 0) (𝓝 (k * 0)) :=
      (continuous_const.mul continuous_id : Continuous (fun r : ℝ => k * r)).tendsto 0
    rw [mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hk hr

/-- The exterior Sobolev estimate Section 9 forces inclusion of
the left-hand set in a volume-measurable hull of the right-hand set, a.e.
The hull can be intersected with the equation domain. -/
theorem restrict_le_of_exterior_sobolev {U E F : Set (Vec d)} (hd : 3 ≤ d)
    (hU : IsOpen U) (hE : MeasurableSet E) (hEU : E ⊆ U) (hFU : F ⊆ U)
    {CS : ℝ} (hCS : 0 ≤ CS)
    (hSob : ∀ f : H1Function U, HasCompactSupport f.toFun → tsupport f.toFun ⊆ U →
      eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict E) ≤
        ENNReal.ofReal CS * euclideanFieldELpNormOn F 2 f.grad) :
    volume.restrict E ≤ volume.restrict F := by
  let F' := U ∩ toMeasurable volume F
  have hFm : MeasurableSet F' := hU.measurableSet.inter (measurableSet_toMeasurable _ _)
  have hFr : volume.restrict F' = volume.restrict F := by
    rw [show F' = U ∩ toMeasurable volume F by rfl, ← Measure.restrict_restrict hU.measurableSet,
      Measure.restrict_toMeasurable_of_sFinite, Measure.restrict_restrict hU.measurableSet, inter_eq_right.mpr hFU]
  have hSob' : ∀ f : H1Function U, HasCompactSupport f.toFun → tsupport f.toFun ⊆ U →
      eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict E) ≤
        ENNReal.ofReal CS * euclideanFieldELpNormOn F' 2 f.grad := by
    intro f hf hs
    change _ ≤ ENNReal.ofReal CS * eLpNorm (fun x => vecEuclideanNorm (f.grad x)) 2 (volume.restrict F')
    rw [hFr]
    exact hSob f hf hs
  suffices hAE : ∀ᵐ x ∂volume.restrict E, x ∈ F' by
    calc
      volume.restrict E = (volume.restrict E).restrict F' :=
        (Measure.restrict_eq_self_of_ae_mem hAE).symm
      _ ≤ volume.restrict F' := Measure.restrict_mono Subset.rfl Measure.restrict_le_self
      _ = volume.restrict F := hFr
  let H := E \ F'
  have hHm : MeasurableSet H := hE.diff hFm
  apply ae_iff.mpr
  change (volume.restrict E) (F'ᶜ) = 0
  rw [Measure.restrict_apply hFm.compl, inter_comm]
  change volume H = 0
  by_contra hh
  have hν : volume.restrict H ≠ 0 := by
    intro h
    apply hh
    simpa only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using
      congrArg (fun μ : Measure (Vec d) => μ univ) h
  let : NeZero (volume.restrict H) := ⟨hν⟩
  obtain ⟨x, hxH, hxD⟩ := ((ae_restrict_mem hHm).and (real_density_closedBall H)).exists
  obtain ⟨R₀, hR₀, hRU⟩ := Metric.isOpen_iff.mp hU x (hEU hxH.1)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let k := (4 * Real.sqrt (d : ℝ))⁻¹
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by linarith only [hd'])
  have hk : 0 < k := inv_pos.mpr (by positivity)
  let p := ((PDE.sobolevTwoStar d : ℝ≥0) : ℝ)
  let e := 1 / p
  have he : e = (d - 2 : ℝ) / (2 * d) := by
    dsimp only [e, p]
    rw [one_div, PDE.inv_sobolevTwoStar hd]
    push_cast
    field_simp
  have he₀ : 0 ≤ e := by rw [he]; exact div_nonneg (by linarith only [hd']) (by positivity)
  let A := ((1 / 2 : ℝ) * (2 * k) ^ d) ^ e
  have hA : 0 < A := Real.rpow_pos_of_pos (mul_pos (by norm_num) (pow_pos (by positivity) _)) _
  let B := CS * 64 * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let δ := A / (2 * (B + 1))
  have hδ : 0 < δ := div_pos hA (by positivity)
  have hlow := (hxD.comp (tends_small_radius hk)).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hup := hxD.eventually (lt_mem_nhds (show 1 - δ ^ 2 < 1 by linarith only [sq_pos_of_pos hδ]))
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < R₀ :=
    nhdsWithin_le_nhds (gt_mem_nhds hR₀)
  have hposr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr₀, hlo, hup⟩ := (hposr.and (hsmall.and (hlow.and hup))).exists
  have hpR : 0 < r := hr
  let C := closedBall x r
  let D := closedBall x (k * r)
  have hCvol : volume.real C = (2 * r) ^ d := closedBall_volume_real hpR.le
  have hDvol : volume.real D = (2 * (k * r)) ^ d := closedBall_volume_real (mul_pos hk hpR).le
  have hCfin : volume C ≠ ⊤ := by dsimp only [C]; rw [closedBall_volume hpR.le]; exact ENNReal.ofReal_ne_top
  have hDfin : volume D ≠ ⊤ := by dsimp only [D]; rw [closedBall_volume (mul_pos hk hpR).le]; exact ENNReal.ofReal_ne_top
  have hCm : 0 < volume.real C := by rw [hCvol]; positivity
  have hDm : 0 < volume.real D := by rw [hDvol]; positivity
  have hLow : (1 / 2 : ℝ) * volume.real D ≤ volume.real (E ∩ D) := by
    have hm := (lt_div_iff₀ hDm).mp hlo
    exact hm.le.trans (ENNReal.toReal_mono
      (ne_top_of_le_ne_top hDfin (measure_mono inter_subset_right))
      (measure_mono fun y hy => ⟨hy.2.1, hy.1⟩))
  have hUp : volume.real (F' ∩ C) ≤ δ ^ 2 * volume.real C := by
    have hm := (lt_div_iff₀ hCm).mp hup
    have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := C) hHm hCfin
    have hle := ENNReal.toReal_mono (ne_top_of_le_ne_top hCfin (measure_mono sdiff_subset))
      (measure_mono (show F' ∩ C ⊆ C \ H from fun y hy => ⟨hy.2, fun hyH => hyH.2 hy.1⟩))
    change (1 - δ ^ 2) * volume.real C < volume.real (C ∩ H) at hm
    change volume.real (F' ∩ C) ≤ volume.real (C \ H) at hle
    linarith only [hm, hsplit, hle]
  have hin : D ⊆ euclideanBall x (r / 2) := by
    intro y hy
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hpR)).mpr
    have hn : ‖y - x‖ ≤ k * r := by rwa [← dist_eq_norm, ← mem_closedBall]
    have hkn : Real.sqrt (d : ℝ) * (k * r) = r / 4 := by
      dsimp only [k]
      field_simp
    exact ((vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
      (mul_le_mul_of_nonneg_left hn hsd.le)).trans_lt (by rw [hkn]; linarith only [hpR])
  have hm := local_sobolev_ball_le hd hU hE inter_subset_left hCS hSob' x hpR ((ball_subset_ball hr₀.le).trans hRU) hin
  have hineq := (Real.rpow_le_rpow (by positivity : 0 ≤ (1 / 2 : ℝ) * volume.real D) hLow he₀).trans
    (hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hUp (by norm_num))
      (mul_nonneg hCS (by positivity))))
  rw [hDvol, hCvol] at hineq
  have hlowform : ((1 / 2 : ℝ) * (2 * (k * r)) ^ d) ^ e = A * r ^ ((d : ℝ) / 2 - 1) := by
    rw [← mul_assoc, mul_pow, ← mul_assoc, Real.mul_rpow (by positivity : 0 ≤ (1 / 2 : ℝ) * (2 * k) ^ d)
      (pow_nonneg hpR.le _), ← Real.rpow_natCast_mul hpR.le]
    congr 2
    rw [he]
    have : (d : ℝ) ≠ 0 := by linarith only [hd']
    field_simp
  have hupform : CS * (64 / r) * (δ ^ 2 * (2 * r) ^ d) ^ (1 / 2 : ℝ) =
      B * δ * r ^ ((d : ℝ) / 2 - 1) := by
    rw [mul_pow, ← mul_assoc, Real.mul_rpow (mul_nonneg (sq_nonneg _) (by positivity)) (pow_nonneg hpR.le _),
      Real.mul_rpow (sq_nonneg δ) (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hδ.le,
      ← Real.rpow_natCast_mul hpR.le,
      show (d : ℝ) / 2 - 1 = (d : ℝ) * (1 / 2) + (-1) by ring,
      Real.rpow_add hpR, Real.rpow_neg_one]
    dsimp only [B]
    ring
  rw [hlowform, hupform] at hineq
  have hc := le_of_mul_le_mul_right hineq (Real.rpow_pos_of_pos hpR _)
  have hsmallB : B * δ < A := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hpos : 0 < A * (B + 2) := mul_pos hA (by linarith only [hB])
    linarith only [hpos]
  exact hsmallB.not_ge hc

end IsotropicDrift.Foundations.HarnackCore

end
