/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Geometry
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.PoincareForms.Shells
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Oscillation on the exterior observation balls

The unnormalized Poincaré bound at Section 8 gives the oscillation
estimate needed to subtract a constant before differentiating the
kernel, as in Section 8.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction PDE Set MeasureTheory Extension PoincareForms
open scoped ENNReal

private theorem eLpNorm_sub_integralAverage_le_two_mul {d : ℕ} {S : Set (Vec d)}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hS : volume S < ⊤)
    {f : Vec d → ℝ} (hf : IntegrableOn f S) (a : ℝ) :
    eLpNorm (fun x => f x - integralAverage S f) p (volume.restrict S) ≤
      2 * eLpNorm (fun x => f x - a) p (volume.restrict S) := by
  by_cases hz : volume S = 0
  · have hμ := Measure.restrict_eq_zero.mpr hz
    simp only [hμ, eLpNorm_measure_zero, mul_zero, le_refl]
  have hav := avgLpNorm_sub_integralAverage_le_two_mul (pos_iff_ne_zero.mpr hz) hS hp hf a
  rw [avgLpNorm_eq_mul_eLpNorm _ hS.ne, avgLpNorm_eq_mul_eLpNorm _ hS.ne,
    mul_left_comm (2 : ℝ≥0∞)] at hav
  have hne : (volume S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hS.ne
  have hfin : (volume S)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hz
  exact (ENNReal.mul_le_mul_iff_right
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) hfin).ne' (ENNReal.rpow_ne_top_of_ne_zero hne hfin)).mp hav

private theorem eLpNorm_sub_integralAverage_le_inf {d : ℕ} {S : Set (Vec d)}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hS : volume S < ⊤)
    {f : Vec d → ℝ} (hf : IntegrableOn f S) :
    eLpNorm (fun x => f x - integralAverage S f) p (volume.restrict S) ≤
      2 * ⨅ a : ℝ, eLpNorm (fun x => f x - a) p (volume.restrict S) := by
  rw [ENNReal.mul_iInf (by simp)]
  exact le_iInf (eLpNorm_sub_integralAverage_le_two_mul hp hS hf)

/-- On an observation pair from Section 8, clearing (ii) at Section 8
bounds the oscillation of the restricted datum. The comparison to a mean
costs at most two, and the inner radius is three times the exterior depth. -/
theorem clearing_oscillation {d : ℕ} (hd : 3 ≤ d) {Bs : Set (Label d)}
    (hne : (obstacleSet Bs)ᶜ.Nonempty)
    {P : ℝ}
    (hclear : ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
        (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
          (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
            ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad)
    {V : Set (Vec d)} {p : ℝ} (hp : 3 / 2 ≤ p)
    {x : Vec d} (hx : x ∉ closure (obstacleSet Bs)ᶜ)
    (hobs : euclideanBall x (3 * cZero d * exteriorDepth (obstacleSet Bs)ᶜ x) ⊆ V)
    (u : W1pFunction (V ∩ (obstacleSet Bs)ᶜ) (ENNReal.ofReal p)) :
    ∃ a : ℝ, eLpNorm (fun y => u y - a) (ENNReal.ofReal (3 / 2))
        (volumeOn (euclideanBall x (3 * exteriorDepth (obstacleSet Bs)ᶜ x) ∩ (obstacleSet Bs)ᶜ)) ≤
      ENNReal.ofReal ((6 * P) * exteriorDepth (obstacleSet Bs)ᶜ x) *
        eLpNorm (fun y => vecEuclideanNorm (u.grad y)) (ENNReal.ofReal (3 / 2))
          (volumeOn (euclideanBall x (3 * cZero d * exteriorDepth (obstacleSet Bs)ᶜ x) ∩ (obstacleSet Bs)ᶜ)) := by
  let E := (obstacleSet Bs)ᶜ
  let t := exteriorDepth E x
  have ht : 0 < t := exteriorDepth_pos hne hx
  have hA : 0 < cZero d := by linarith only [four_thirds_le_cZero hd]
  apply exterior_oscillation_of_local_poincare isClosed_closure.isOpen_compl hp hA hne hx hobs
  intro v
  let S := euclideanBall x (3 * t) ∩ E
  let W := euclideanBall x (3 * cZero d * t) ∩ E
  have hSfin : volume S < ⊤ := (measure_mono inter_subset_left).trans_lt
    (volume_euclideanBall_ne_top x (by positivity)).lt_top
  have hSW : S ⊆ W := by
    apply inter_subset_inter_left
    apply euclideanBall_subset_of_center_norm_add_le (by positivity) (by positivity)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [four_thirds_le_cZero hd]) ht.le
  have hq : ENNReal.ofReal (3 / 2 : ℝ) = 3 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_cast
  have hq1 : 1 ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.one_le_ofReal.mpr (by norm_num)
  have hint : IntegrableOn v.toFun S := by
    let : IsFiniteMeasure (volumeOn S) := isFiniteMeasure_restrict.mpr hSfin.ne
    exact (v.memLp.mono_measure (Measure.restrict_mono hSW le_rfl)).integrable hq1
  have hgeom : eBall x (cZero d * (3 * t)) \ obstacleSet Bs = W := by
    rw [GoodLambda.eBall_eq_roundBall x (by positivity), mul_left_comm (cZero d), ← mul_assoc]
    rfl
  have hgeom' : eBall x (3 * t) \ obstacleSet Bs = S := by
    rw [GoodLambda.eBall_eq_roundBall x (by positivity)]
    rfl
  have h := hclear x (3 * t) (by positivity)
  rw [hgeom', hgeom, ← hq] at h
  have hc := h v
  refine ⟨integralAverage S v.toFun, ?_⟩
  have hav := eLpNorm_sub_integralAverage_le_inf hq1 hSfin hint
  refine hav.trans ?_
  have hm := mul_le_mul_right hc (2 : ℝ≥0∞)
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    show 2 * (P * (3 * t)) = (6 * P) * t by ring] at hm
  rw [ENNReal.ofReal_ofNat] at hm
  change _ ≤ ENNReal.ofReal ((6 * P) * t) * vecLpNorm (ENNReal.ofReal (3 / 2)) W v.grad
  exact hm

end IsotropicDrift.Foundations.ExtensionCore

end
