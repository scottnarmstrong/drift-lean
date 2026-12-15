/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.Hierarchy.Volume

/-!
# Normalized norms on nested balls

The comparisons of volume-normalized norms behind "on `C` balls of radius `S`"
(Section 11): restriction to a subset of comparable volume, and a covering of
`B_{4S}(z)` by a number of balls of radius `S` that depends only on `d`, whose doubles
lie in `B_{6S}(z)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- A volume-normalized norm on a subset of comparable volume. -/
theorem trialCap_avgLpNorm_subset_le {W B : Set (Vec d)} (hWB : W ⊆ B) {c : ℝ} (hc : 1 ≤ c)
    (hvol : volume B ≤ ENNReal.ofReal c * volume W) {q : ℝ≥0∞} (hq : 1 ≤ q) (v : Vec d → ℝ) :
    avgLpNorm q W v ≤ ENNReal.ofReal c * avgLpNorm q B v := by
  have hC0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hc)).ne'
  have hCt : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  have hC1 : 1 ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc
  have hinv : (volume W)⁻¹ ≤ ENNReal.ofReal c * (volume B)⁻¹ := by
    have h := ENNReal.inv_le_inv.mpr hvol
    rw [ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt)] at h
    have h' := mul_le_mul_right h (ENNReal.ofReal c)
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hC0 hCt, one_mul] at h'
  have hμ : (volume W)⁻¹ • volume.restrict W ≤
      ENNReal.ofReal c • ((volume B)⁻¹ • volume.restrict B) := by
    rw [smul_smul]
    refine Measure.le_iff.mpr fun s _ => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' hinv (Measure.restrict_mono hWB le_rfl s)
  unfold avgLpNorm
  refine (eLpNorm_mono_measure v hμ).trans ?_
  rw [eLpNorm_smul_measure_of_ne_zero hC0, smul_eq_mul]
  have hexp : (1 / q).toReal ≤ 1 := by
    have h : 1 / q ≤ 1 := by
      rw [one_div]
      exact ENNReal.inv_le_one.mpr hq
    exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one
  refine mul_le_mul_left ?_ _
  exact (ENNReal.rpow_le_rpow_of_exponent_le hC1 hexp).trans_eq (ENNReal.rpow_one _)

/-- A volume-normalized norm on a ball contained in a ball of `m` times the radius. -/
theorem trialCap_avgLpNorm_ball_le {x y : Vec d} {s t : ℝ} (ht : 0 < t) (hts : t ≤ s)
    (hsub : eBall y t ⊆ eBall x s) {q : ℝ≥0∞} (hq : 1 ≤ q) (v : Vec d → ℝ) :
    avgLpNorm q (eBall y t) v ≤
      ENNReal.ofReal ((s / t) ^ d) * avgLpNorm q (eBall x s) v :=
  trialCap_avgLpNorm_subset_le hsub (one_le_pow₀ ((one_le_div ht).mpr hts))
    (volume_eBall_scale y x ht (ht.trans_le hts)).le hq v

/-- The norm on a set covered by finitely many smaller pieces is at most the sum of the
norms on the pieces. -/
theorem trialCap_avgLpNorm_le_sum {ι : Type*} (t : Finset ι) {W : ι → Set (Vec d)}
    {B : Set (Vec d)} (hB : MeasurableSet B) (hW : ∀ i ∈ t, MeasurableSet (W i))
    (hcover : B ⊆ ⋃ i ∈ t, W i) (hvol : ∀ i ∈ t, volume (W i) ≤ volume B)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {v : Vec d → ℝ}
    (hv : ∀ i ∈ t, AEStronglyMeasurable v (volume.restrict (W i))) :
    avgLpNorm q B v ≤ ∑ i ∈ t, avgLpNorm q (W i) v := by
  classical
  have hplain : eLpNorm v q (volume.restrict B) ≤
      ∑ i ∈ t, eLpNorm v q (volume.restrict (W i)) := by
    have hvB : AEStronglyMeasurable v (volume.restrict B) := by
      have h : AEStronglyMeasurable v (volume.restrict (⋃ i : t, W i.1)) :=
        AEStronglyMeasurable.iUnion fun i => hv i.1 i.2
      refine h.mono_measure (Measure.restrict_mono (fun x hx => ?_) le_rfl)
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
    have hpt : eLpNorm v q (volume.restrict B) ≤
        eLpNorm (∑ i ∈ t, (W i).indicator fun x => ‖v x‖) q (volume.restrict B) := by
      refine eLpNorm_mono_ae_real hvB ?_
      filter_upwards [ae_restrict_mem hB] with x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
      rw [Finset.sum_apply]
      refine le_trans ?_ (Finset.single_le_sum
        (fun j _ => indicator_nonneg (fun _ _ => norm_nonneg _) x) hi)
      rw [indicator_of_mem hxi]
    refine hpt.trans ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
    refine (eLpNorm_sum_le hq).trans_eq (Finset.sum_congr rfl fun i hi => ?_)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hW i hi), eLpNorm_norm v (hv i hi)]
  unfold avgLpNorm
  rcases eq_or_ne (volume B) ∞ with htop | htop
  · rw [htop, ENNReal.inv_top, zero_smul, eLpNorm_measure_zero]
    exact bot_le
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr htop), smul_eq_mul]
  refine (mul_le_mul_right hplain _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi0 : volume (W i) ≠ ∞ := ne_top_of_le_ne_top htop (hvol i hi)
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr hi0), smul_eq_mul]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (hvol i hi))
    ENNReal.toReal_nonneg) _

/-- A covering of `B_4(0)` by finitely many unit balls centred in `B̄_4(0)`; after scaling this
is the covering of `B_{4S}(z)` of Section 11. -/
theorem trialCap_unit_cover (d : ℕ) :
    ∃ t : Finset (Vec d), (∀ w ∈ t, vecEuclideanNorm w ≤ 4) ∧
      ∀ x : Vec d, vecEuclideanNorm x < 4 → ∃ w ∈ t, vecEuclideanNorm (x - w) < 1 := by
  let U : Set (Vec d) := {x | vecEuclideanNorm x ≤ 4}
  have hUc : IsClosed U := isClosed_le continuous_vecEuclideanNorm continuous_const
  have hUb : Bornology.IsBounded U :=
    Metric.isBounded_closedBall.subset fun x (hx : vecEuclideanNorm x ≤ 4) => by
      change dist x 0 ≤ 4
      rw [dist_zero_right]
      exact (norm_le_vecEuclideanNorm _).trans hx
  have hU : IsCompact U := Metric.isCompact_of_isClosed_isBounded hUc hUb
  have hopen : ∀ w : Vec d, IsOpen {x : Vec d | vecEuclideanNorm (x - w) < 1} := fun w =>
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  obtain ⟨b, hbU, hb, hcover⟩ := hU.elim_finite_subcover_image (b := U)
    (c := fun w => {x : Vec d | vecEuclideanNorm (x - w) < 1}) (fun w _ => hopen w)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, by
      change vecEuclideanNorm (x - x) < 1
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact zero_lt_one⟩)
  refine ⟨hb.toFinset, fun w hw => hbU (hb.mem_toFinset.mp hw), fun x hx => ?_⟩
  have hxU : x ∈ U := show vecEuclideanNorm x ≤ 4 from hx.le
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp (hcover hxU)
  exact ⟨w, hb.mem_toFinset.mpr hw, hxw⟩

end IsotropicDrift.Construction

end
