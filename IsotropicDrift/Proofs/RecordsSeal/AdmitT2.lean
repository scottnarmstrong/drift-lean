/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Proofs.InductionStep.EventsLocal
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.UpdateRecords.Witness

/-!
# `p.records`, step 5: (T2) for the groups centered in `z + 33T□₀` (Section 13)

`W_γ ⊆ x_γ + T□₀ ⊆ z + 34T□₀` since `R_rep ≤ T/4`. On `W_γ^ext` the cutoff `θ_γ` vanishes on `𝒫_n^-`
and `0 ≤ θ_γ ≤ 1`, so `|θ_γ e'_t| ≤ |1_{ℝ^d ∖ 𝒫_n^-} e'_t|` there and
`T^{1/2} ‖θ_γ e'_t‖_{L^{2d}(W_γ^ext)} ≤ T ‖1_{ℝ^d∖𝒫_n^-} e'_t‖_{L̲^{2d}(x_γ+T□₀)} ≤ ½ ε_t L_t^{-5/4}`
by `p.update`(c).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- `W_γ ⊆ x_γ + T□₀` for a group of radius at most `T/4` (Section 13). -/
theorem recordsSeal_repairBall_subset (γ : GroupBall d) {T : ℝ} (hγr : γ.radius ≤ T / 4) :
    repairBall γ ⊆ cube γ.center T := by
  intro y hy
  have hy' : PDE.vecEuclideanNorm (y - γ.center) < 2 * γ.radius := hy
  have hpos : 0 < T := by
    by_contra hT
    have := hy'
    have h0 := PDE.vecEuclideanNorm_nonneg (y - γ.center)
    linarith only [this, h0, hγr, not_lt.mp hT]
  rw [UpdateRecords.mem_cube_iff_dist hpos]
  have := UpdateRecords.dist_le_euclidean y γ.center
  linarith only [this, hy', hγr]

/-- **(T2)** for a group centered in `z + 33T□₀` (Section 13). -/
theorem recordsSeal_T2 (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ} {γ : GroupBall d}
    (hT : 0 < c.p.S.r (n + 1)) (hγz : γ.center ∈ cube (latticePoint z) (33 * c.p.S.r (n + 1)))
    (hγr : γ.radius ≤ c.p.S.r (n + 1) / 4) (hd : 0 < d)
    (hmeas : MeasurableSet (coreExterior γ))
    (hfm : AEStronglyMeasurable (fun x => vecEuclideanNorm (c.theta n γ x • c.eNew n x))
      (volume.restrict (coreExterior γ)))
    (hθ : ∀ x, 0 ≤ c.theta n γ x ∧ c.theta n γ x ≤ 1)
    (hθoff : ∀ x ∈ coreExterior γ, c.theta n γ x ≠ 0 → x ∉ c.mask n)
    (heps : 0 ≤ c.p.S.eps (n + 1) * c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)))
    (hbound : ∀ x : PDE.Vec d, cube x (c.p.S.r (n + 1)) ⊆
        cube (latticePoint z) (34 * c.p.S.r (n + 1)) →
      ENNReal.ofReal (c.p.S.r (n + 1)) * avgLpNorm (2 * d : ℕ) (cube x (c.p.S.r (n + 1)))
          ((c.mask n)ᶜ.indicator fun y => vecEuclideanNorm (c.eNew n y)) ≤
        ENNReal.ofReal (1 / 2 * c.p.S.eps (n + 1) * c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)))) :
    c.T2 n γ := by
  set T := c.p.S.r (n + 1) with hTdef
  set g : PDE.Vec d → ℝ := (c.mask n)ᶜ.indicator fun y => vecEuclideanNorm (c.eNew n y) with hg
  have hUsub : cube γ.center T ⊆ cube (latticePoint z) (34 * T) := by
    have := cube_subset_of_mem (s := T) hγz
    rwa [show 33 * T + T = 34 * T by ring] at this
  have hWsub : coreExterior γ ⊆ cube γ.center T :=
    (sdiff_subset).trans (recordsSeal_repairBall_subset γ hγr)
  have hpt : ∀ᵐ x ∂(volume.restrict (coreExterior γ)),
      ‖vecEuclideanNorm (c.theta n γ x • c.eNew n x)‖ ≤ g x := by
    rw [ae_restrict_iff' hmeas]
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    by_cases h0 : c.theta n γ x = 0
    · rw [h0, zero_smul, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact Set.indicator_nonneg (fun y _ => vecEuclideanNorm_nonneg _) x
    · have hxm := hθoff x hx h0
      rw [hg, Set.indicator_of_mem (show x ∈ (c.mask n)ᶜ from hxm), vecEuclideanNorm_smul,
        abs_of_nonneg (hθ x).1]
      exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hθ x).2
  have hvol : volume (cube γ.center T) = ENNReal.ofReal (T ^ d) :=
    Foundations.PoincareForms.volume_cube _ hT
  have hTd : 0 < T ^ d := pow_pos hT d
  have htop : volume (cube γ.center T) ≠ ∞ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  -- the normalization: `T^{1/2} = T (T^d)^{-1/(2d)}`
  have hexp : ((1 : ℝ≥0∞) / ((2 * d : ℕ) : ℝ≥0∞)).toReal = 1 / (2 * (d : ℝ)) := by
    rw [ENNReal.toReal_div]
    simp
  have hE : ENNReal.ofReal (T ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal T * (volume (cube γ.center T))⁻¹ ^
        ((1 : ℝ≥0∞) / ((2 * d : ℕ) : ℝ≥0∞)).toReal := by
    rw [hvol, hexp, ← ENNReal.ofReal_inv_of_pos hTd, ENNReal.ofReal_rpow_of_nonneg
      (inv_nonneg.mpr hTd.le) (by positivity), ← ENNReal.ofReal_mul hT.le]
    congr 1
    rw [Real.inv_rpow hTd.le, ← Real.rpow_natCast, ← Real.rpow_mul hT.le,
      show (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 by field_simp]
    have h12 : T = T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hT]; norm_num
    have hpos : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT _
    field_simp
    nth_rewrite 2 [h12]
    ring
  have hA : eLpNorm (fun x => vecEuclideanNorm (c.theta n γ x • c.eNew n x)) (2 * d : ℕ)
      (volume.restrict (coreExterior γ)) ≤ eLpNorm g (2 * d : ℕ) (volume.restrict (cube γ.center T)) :=
    (eLpNorm_mono_ae_real hfm hpt).trans
      (eLpNorm_mono_measure g (Measure.restrict_mono hWsub le_rfl))
  have havg := Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm (2 * d : ℕ) htop g
  unfold RepairCtx.T2
  calc ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm (fun x => vecEuclideanNorm (c.theta n γ x • c.eNew n x))
        (2 * d : ℕ) (volume.restrict (coreExterior γ))
      ≤ ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm g (2 * d : ℕ) (volume.restrict (cube γ.center T)) :=
        mul_le_mul_right hA _
    _ = ENNReal.ofReal T * avgLpNorm (2 * d : ℕ) (cube γ.center T) g := by
        rw [havg, hE, mul_assoc]
    _ ≤ ENNReal.ofReal (1 / 2 * c.p.S.eps (n + 1) * c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))) :=
        hbound γ.center hUsub
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith only [heps])

end IsotropicDrift.Construction.RecordsSeal

end
