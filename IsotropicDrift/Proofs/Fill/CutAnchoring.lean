/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.CutExterior
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.Extension.MeanCenter
import IsotropicDrift.Proofs.Hierarchy.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exterior-anchored potential

Subtracting the mean of the negative Neumann potential on the exterior
set makes the gradient formula correspond to interpolation with zero.
The norm cost is bounded using the relative volume of that set.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {A Z : Set (Vec d)}

/-- Center a negative potential at its exterior mean. -/
@[expose] noncomputable def anchoredFillPotential (Z : Set (Vec d)) (P : Vec d → ℝ) : Vec d → ℝ :=
  fun x => P x - integralAverage Z P

/-- On gradient input, the exterior-anchored potential is minus the
incoming scalar whenever the latter vanishes on the exterior set. -/
theorem anchoredFillPotential_eq_neg {P w : Vec d → ℝ} {m : ℝ}
    (hZA : Z ⊆ A) (hpos : 0 < volume Z) (hfin : volume Z ≠ ∞)
    (hP : P =ᵐ[volumeOn A] fun x => m - w x)
    (hw : ∀ᵐ x ∂volumeOn Z, w x = 0) :
    anchoredFillPotential Z P =ᵐ[volumeOn A] fun x => -w x := by
  have hPZ : P =ᵐ[volumeOn Z] fun _ => m := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hZA hP, hw] with x hx hy
    exact hx.trans (by rw [hy, sub_zero])
  have havg : integralAverage Z P = m := by
    have hvol := (ENNReal.toReal_pos hpos.ne' hfin).ne'
    rw [integralAverage, integral_congr_ae hPZ, integral_const, measureReal_def,
      Measure.restrict_apply_univ, smul_eq_mul]
    field_simp
  filter_upwards [hP] with x hx
  rw [anchoredFillPotential, hx, havg]
  ring

/-- The norm cost of subtracting the mean on a subset is bounded by its
relative volume factor. -/
theorem anchoredFillPotential_norm {p : ℝ} (hp : 1 ≤ p) {P : Vec d → ℝ}
    (hZA : Z ⊆ A) (hZ₀ : 0 < volume Z) (hZt : volume Z ≠ ∞)
    (hP : MemLp P (ENNReal.ofReal p) (volumeOn A)) :
    eLpNorm (anchoredFillPotential Z P) (ENNReal.ofReal p) (volumeOn A) ≤
      (1 + (volume A) ^ (1 / p) * (volume Z) ^ (-(1 / p))) *
        eLpNorm P (ENNReal.ofReal p) (volumeOn A) := by
  have hA₀ : 0 < volume A := hZ₀.trans_le (measure_mono hZA)
  let : IsFiniteMeasure (volumeOn Z) := isFiniteMeasure_restrict.mpr hZt
  have hPZ := hP.mono_measure (Measure.restrict_mono_set volume hZA)
  have hi : IntegrableOn P Z := hPZ.integrable (ENNReal.one_le_ofReal.mpr hp)
  have h := Foundations.Extension.eLpNorm_const_sub_average_le (u := P)
    (V := A) 0 hp hZ₀ hZt hA₀ hi
  simp only [sub_zero] at h
  have he : anchoredFillPotential Z P = P + (-fun _ => integralAverage Z P) := by
    funext x
    simp only [anchoredFillPotential, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  rw [he, add_mul, one_mul]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  rw [eLpNorm_neg]
  exact add_le_add le_rfl (h.trans (mul_le_mul_right (eLpNorm_mono_measure _
    (Measure.restrict_mono_set volume hZA)) _))

/-- The cut shell has a dimension-dependent ratio to its exterior part. -/
theorem fillExterior_volume_ratio {U : Set (Vec d)} (hU : IsOpen U) (hC : Convex ℝ U)
    (hne : U.Nonempty) {z : Vec d} {a : ℝ} (ha : 0 < a)
    (hcut : ¬ closedEBall z (3.50 * a) ⊆ U) :
    let A := eAnnulus z (3.30 * a) (3.58 * a)
    volume A ≤ ENNReal.ofReal ((358 : ℝ) ^ d) * volume (A \ closure U) := by
  dsimp only
  obtain ⟨y, hy⟩ := exists_fillExterior_ball hU hC hne ha hcut
  have hsmall : 0 < 0.01 * a := by positivity
  have hlarge : 0 < 3.58 * a := by positivity
  have he : (3.58 * a) / (0.01 * a) = (358 : ℝ) := by
    field_simp
    ring
  calc
    volume (eAnnulus z (3.30 * a) (3.58 * a)) ≤ volume (eBall z (3.58 * a)) :=
      measure_mono fun _ hx => hx.2
    _ = ENNReal.ofReal ((358 : ℝ) ^ d) * volume (eBall y (0.01 * a)) := by
      rw [volume_eBall_scale y z hsmall hlarge, he]
    _ ≤ _ := mul_le_mul_right (measure_mono hy) _

end IsotropicDrift.Construction

end
