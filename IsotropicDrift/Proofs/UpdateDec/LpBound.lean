/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDec.ErrSum
public import IsotropicDrift.Proofs.UpdateDec.Convert
public import IsotropicDrift.Construction.KitNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# `hdec`: the `L^{2d}` bound for `S` in the form of the statement

`p.update`, Step 7 (Section 11). `dec_lintegral_bound` turns the bound
`‖ℰ‖_{L^{2d}} ≤ K₁ ‖ρ_g Δb‖_{L^{2d}(D)}`, `|ρ_g Δb| ≤ K₂ |Δb|` on `D` into the lintegral form used by
`dec_gen_lintegral`; `dec_S_avg` is the bound of `hdec`, for the constant `9` of the statement.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- From the norm bound on the error to the lintegral form. -/
theorem dec_lintegral_bound (hd : 0 < d) {E vv Δ : Vec d → Vec d} {Dset : Set (Vec d)} {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hvv : vecLpNorm (2 * d : ℕ) Dset vv ≠ ⊤)
    (hΔ : AEStronglyMeasurable (fun y => vecEuclideanNorm (Δ y)) volume)
    (hE : vecLpNorm (2 * d : ℕ) univ E ≤ ENNReal.ofReal K₁ * vecLpNorm (2 * d : ℕ) Dset vv)
    (hv : ∀ᵐ x ∂(volume.restrict Dset : Measure (Vec d)),
      vecEuclideanNorm (vv x) ≤ K₂ * vecEuclideanNorm (Δ x)) :
    ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm (E y)) ^ ((2 * d : ℕ) : ℝ) ≤
      ENNReal.ofReal (K₁ * K₂) ^ ((2 * d : ℕ) : ℝ) *
        ∫⁻ y in Dset, ENNReal.ofReal (vecEuclideanNorm (Δ y)) ^ ((2 * d : ℕ) : ℝ) := by
  have hq : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide) hd
  have hvm : AEStronglyMeasurable (fun x => vecEuclideanNorm (vv x)) (volume.restrict Dset) :=
    aestronglyMeasurable_of_eLpNorm_ne_top hvv
  have h1 : eLpNorm (fun x => vecEuclideanNorm (vv x)) ((2 * d : ℕ) : ℝ≥0∞)
      (volume.restrict Dset) ≤ ENNReal.ofReal K₂ *
        eLpNorm (fun x => vecEuclideanNorm (Δ x)) ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict Dset) := by
    calc eLpNorm (fun x => vecEuclideanNorm (vv x)) ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict Dset)
        ≤ eLpNorm (fun x => K₂ * vecEuclideanNorm (Δ x)) ((2 * d : ℕ) : ℝ≥0∞)
            (volume.restrict Dset) := by
          refine eLpNorm_mono_enorm_ae (f := fun x => vecEuclideanNorm (vv x))
            (g := fun x => K₂ * vecEuclideanNorm (Δ x)) hvm ?_
          filter_upwards [hv] with x hx
          rw [Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _),
            Real.enorm_eq_ofReal (mul_nonneg hK₂ (vecEuclideanNorm_nonneg _))]
          exact ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal K₂ * eLpNorm (fun x => vecEuclideanNorm (Δ x))
            ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict Dset) := by
          have : (fun x => K₂ * vecEuclideanNorm (Δ x)) = K₂ • fun x => vecEuclideanNorm (Δ x) := rfl
          rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal hK₂]
  have h2 : eLpNorm (fun y => vecEuclideanNorm (E y)) ((2 * d : ℕ) : ℝ≥0∞) volume ≤
      ENNReal.ofReal (K₁ * K₂) * eLpNorm (fun x => vecEuclideanNorm (Δ x))
        ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict Dset) := by
    have h := hE
    unfold vecLpNorm at h
    rw [Measure.restrict_univ] at h
    rw [ENNReal.ofReal_mul hK₁, mul_assoc]
    exact h.trans (mul_le_mul' le_rfl h1)
  have hEm : AEStronglyMeasurable (fun y => vecEuclideanNorm (E y)) volume := by
    have hfin : vecLpNorm (2 * d : ℕ) univ E ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvv) hE
    unfold vecLpNorm at hfin
    rw [Measure.restrict_univ] at hfin
    exact aestronglyMeasurable_of_eLpNorm_ne_top hfin
  rw [dec_lintegral_eq_pow hd hEm (fun y => vecEuclideanNorm_nonneg _),
    dec_lintegral_eq_pow hd hΔ.restrict (fun y => vecEuclideanNorm_nonneg _),
    ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  exact ENNReal.rpow_le_rpow h2 hq.le

/-- The measurability of `‖ℰ‖` from the finiteness of its norm bound. -/
theorem dec_E_aemeasurable {E vv : Vec d → Vec d} {Dset : Set (Vec d)} {K₁ : ℝ}
    (hvv : vecLpNorm (2 * d : ℕ) Dset vv ≠ ⊤)
    (hE : vecLpNorm (2 * d : ℕ) univ E ≤ ENNReal.ofReal K₁ * vecLpNorm (2 * d : ℕ) Dset vv) :
    AEMeasurable (fun y => vecEuclideanNorm (E y)) volume := by
  have hfin : vecLpNorm (2 * d : ℕ) univ E ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvv) hE
  unfold vecLpNorm at hfin
  rw [Measure.restrict_univ] at hfin
  exact (aestronglyMeasurable_of_eLpNorm_ne_top hfin).aemeasurable

/-- The numerical constant: `4 √5 (n-8) C^{n+2} ≤ 9 C^{2n+2}` for `C ≥ 2`. -/
theorem dec_const_ineq {c : ℝ} (hc : 2 ≤ c) (n : ℕ) :
    2 * ((n - 8 : ℕ) : ℝ) * (c * c ^ (n + 1) * 2) * Real.sqrt 5 ≤ 9 * (c ^ (n + 1)) ^ 2 := by
  have hc0 : 0 < c := by linarith only [hc]
  have h1 : ((n - 8 : ℕ) : ℝ) ≤ c ^ n := by
    have h2 : ((n - 8 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 8
    have h3 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    exact h2.trans (h3.trans (pow_le_pow_left₀ (by norm_num) hc n))
  have h5 : Real.sqrt 5 ≤ 9 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hpow : 0 < c ^ (n + 1) := pow_pos hc0 _
  have hcn : c * c ^ (n + 1) * c ^ n = (c ^ (n + 1)) ^ 2 := by ring
  calc 2 * ((n - 8 : ℕ) : ℝ) * (c * c ^ (n + 1) * 2) * Real.sqrt 5
      = 4 * Real.sqrt 5 * (((n - 8 : ℕ) : ℝ) * (c * c ^ (n + 1))) := by ring
    _ ≤ 9 * (c ^ n * (c * c ^ (n + 1))) := by
        have h6 : ((n - 8 : ℕ) : ℝ) * (c * c ^ (n + 1)) ≤ c ^ n * (c * c ^ (n + 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h7 : 0 ≤ ((n - 8 : ℕ) : ℝ) * (c * c ^ (n + 1)) := by positivity
        nlinarith only [h5, h6, h7]
    _ = 9 * (c ^ (n + 1)) ^ 2 := by rw [← hcn]; ring

end IsotropicDrift.Construction

end
