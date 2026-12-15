/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.EuclideanRadialPowerLp
public import PDEFoundation.PDE.DGNM.ScalingMeasure
public import PDEFoundation.Measure.BallVolume

/-! # Radial `Lᵖ` norms on round balls

For `β p < d` the `Lᵖ(B_ρ(x₀))` norm of `y ↦ |y - x₀|^{-β}` equals `C ρ^{d/p - β}` with `C = C(d, β, p)`
independent of `x₀` and `ρ` (the blow-up `y ↦ ρ y + x₀` reduces to `ρ = 1`).

The two instances at Section 13, with `p' = 2d/(2d - 1)`, `d/p' = d - 1/2`:

* `eLpNorm_radial_one_sub_d`: `‖|x - ·|^{1-d}‖_{L^{p'}(B_ρ(x))} = C ρ^{1/2}` (Section 13);
* `eLpNorm_radial_two_sub_d`: `‖|· - c|^{2-d}‖_{L^{p'}(B_ρ(c))} = C ρ^{3/2}` (Section 13, with `ρ = 3R`).
-/

public section

open MeasureTheory PDE

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- The `Lᵖ` norm of a radial power on a round ball, scaled. -/
theorem exists_eLpNorm_radial_rpow (hd : 0 < d) {β p : ℝ} (hp : 0 < p) (hβp : β * p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Vec d) (ρ : ℝ), 0 < ρ →
      eLpNorm (fun y : Vec d => vecEuclideanNorm (y - x₀) ^ (-β)) (ENNReal.ofReal p)
          (volume.restrict (euclideanBall x₀ ρ)) =
        ENNReal.ofReal (C * ρ ^ ((d : ℝ) / p - β)) := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  have hmem : MemLp (fun y : Vec d => vecEuclideanNorm y ^ (-β)) (ENNReal.ofReal p)
      (volume.restrict (euclideanBall (0 : Vec d) 1)) :=
    (memLp_vecEuclideanNorm_rpow_euclideanBall_iff hd (R := 1) (s := -β) one_pos hp).mpr
      (by linarith)
  set K := eLpNorm (fun y : Vec d => vecEuclideanNorm y ^ (-β)) (ENNReal.ofReal p)
    (volume.restrict (euclideanBall (0 : Vec d) 1)) with hK
  have hKtop : K ≠ ⊤ := hmem.eLpNorm_ne_top
  have hK0 : K ≠ 0 := by
    intro h0
    have hpz : ENNReal.ofReal p ≠ 0 := by simpa using hp
    rw [hK, eLpNorm_eq_zero_iff hpz] at h0
    have hne : (volume.restrict (euclideanBall (0 : Vec d) 1)) ≠ 0 := by
      intro h
      have := congrArg (fun μ => μ Set.univ) h
      simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at this
      exact (volume_euclideanBall_pos (0 : Vec d) one_pos).ne' this
    have hae : ∀ᵐ y ∂(volume.restrict (euclideanBall (0 : Vec d) 1)), False := by
      have hz : ∀ᵐ y ∂(volume.restrict (euclideanBall (0 : Vec d) 1)), y ≠ 0 :=
        ae_restrict_of_ae (by
          simpa using (Set.countable_singleton (0 : Vec d)).ae_notMem volume)
      filter_upwards [h0, hz] with y hy hy0
      have hpos : 0 < vecEuclideanNorm y := vecEuclideanNorm_pos_iff.mpr hy0
      exact (Real.rpow_pos_of_pos hpos _).ne' hy
    have := (MeasureTheory.ae_neBot.mpr hne)
    exact hae.exists.elim fun _ h => h
  refine ⟨K.toReal, ENNReal.toReal_pos hK0 hKtop, ?_⟩
  intro x₀ ρ hρ
  have hscale := DGNM.eLpNorm_comp_affineScale_ball x₀ hρ 1
    (fun y : Vec d => vecEuclideanNorm (y - x₀) ^ (-β)) (ENNReal.ofReal p)
  have hρ1 : ρ * 1 = ρ := mul_one ρ
  rw [hρ1] at hscale
  have hfun : (fun y : Vec d => vecEuclideanNorm (ρ • y + x₀ - x₀) ^ (-β)) =
      (ρ ^ (-β)) • (fun y : Vec d => vecEuclideanNorm y ^ (-β)) := by
    funext y
    simp only [add_sub_cancel_right, vecEuclideanNorm_smul, Pi.smul_apply, smul_eq_mul,
      abs_of_pos hρ]
    exact Real.mul_rpow hρ.le (vecEuclideanNorm_nonneg y)
  have hL : eLpNorm (fun y : Vec d => vecEuclideanNorm (ρ • y + x₀ - x₀) ^ (-β))
      (ENNReal.ofReal p) (volume.restrict (euclideanBall (0 : Vec d) 1)) =
      ENNReal.ofReal (ρ ^ (-β)) * K := by
    rw [hfun, eLpNorm_const_smul, Real.enorm_of_nonneg (Real.rpow_nonneg hρ.le _)]
  change eLpNorm _ _ (volume.restrict (euclideanBall (0 : Vec d) 1)) = _ at hscale
  rw [hL] at hscale
  have hpos : 0 < p := hp
  have hexp : (1 / ENNReal.ofReal p).toReal = 1 / p := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, one_div]
  rw [hexp] at hscale
  have hA : ENNReal.ofReal (ρ ^ d)⁻¹ ^ (1 / p) = ENNReal.ofReal (ρ ^ (-((d : ℝ) / p))) := by
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hρ d))]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg hρ.le, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  rw [hA] at hscale
  have h1 : ENNReal.ofReal (ρ ^ ((d : ℝ) / p)) * ENNReal.ofReal (ρ ^ (-((d : ℝ) / p))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), ← Real.rpow_add hρ]
    simp
  have h2 : ρ ^ ((d : ℝ) / p - β) = ρ ^ ((d : ℝ) / p) * ρ ^ (-β) := by
    rw [sub_eq_add_neg, Real.rpow_add hρ]
  change ENNReal.ofReal (ρ ^ (-β)) * K = ENNReal.ofReal (ρ ^ (-((d : ℝ) / p))) *
    eLpNorm (fun y : Vec d => vecEuclideanNorm (y - x₀) ^ (-β)) (ENNReal.ofReal p)
      (volume.restrict (euclideanBall x₀ ρ)) at hscale
  calc eLpNorm (fun y : Vec d => vecEuclideanNorm (y - x₀) ^ (-β)) (ENNReal.ofReal p)
        (volume.restrict (euclideanBall x₀ ρ))
      = (ENNReal.ofReal (ρ ^ ((d : ℝ) / p)) * ENNReal.ofReal (ρ ^ (-((d : ℝ) / p)))) *
        eLpNorm (fun y : Vec d => vecEuclideanNorm (y - x₀) ^ (-β)) (ENNReal.ofReal p)
          (volume.restrict (euclideanBall x₀ ρ)) := by rw [h1, one_mul]
    _ = ENNReal.ofReal (ρ ^ ((d : ℝ) / p)) * (ENNReal.ofReal (ρ ^ (-β)) * K) := by
        rw [mul_assoc, ← hscale]
    _ = ENNReal.ofReal (K.toReal * ρ ^ ((d : ℝ) / p - β)) := by
        rw [h2, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKtop,
          ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
        ring

private theorem radial_exponent_pos (hd : 0 < d) : (0 : ℝ) < 2 * d / (2 * d - 1) := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply div_pos <;> linarith

/-- Section 13: `‖|x - ·|^{1-d}‖_{L^{2d/(2d-1)}(B_ρ(x))} = C ρ^{1/2}` with `C = C(d)`. -/
theorem exists_eLpNorm_radial_one_sub_d (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (ρ : ℝ), 0 < ρ →
      eLpNorm (fun y : Vec d => vecEuclideanNorm (y - x) ^ (1 - (d : ℝ)))
          (ENNReal.ofReal (2 * d / (2 * d - 1))) (volume.restrict (euclideanBall x ρ)) =
        ENNReal.ofReal (C * ρ ^ (1 / 2 : ℝ)) := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp := radial_exponent_pos hd
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_radial_rpow hd (β := (d : ℝ) - 1) hp (by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith)
  refine ⟨C, hC, fun x ρ hρ => ?_⟩
  have e1 : (1 : ℝ) - d = -((d : ℝ) - 1) := by ring
  have e2 : (d : ℝ) / (2 * d / (2 * d - 1)) - ((d : ℝ) - 1) = 1 / 2 := by
    field_simp
    ring
  simpa only [e1, e2] using h x ρ hρ

/-- Section 13: `‖|· - c|^{2-d}‖_{L^{2d/(2d-1)}(B_ρ(c))} = C ρ^{3/2}` with `C = C(d)`
(`(d-2) p' < d`, `d / p' = d - 1/2`). -/
theorem exists_eLpNorm_radial_two_sub_d (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (ρ : ℝ), 0 < ρ →
      eLpNorm (fun y : Vec d => vecEuclideanNorm (y - x) ^ (2 - (d : ℝ)))
          (ENNReal.ofReal (2 * d / (2 * d - 1))) (volume.restrict (euclideanBall x ρ)) =
        ENNReal.ofReal (C * ρ ^ (3 / 2 : ℝ)) := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp := radial_exponent_pos hd
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_radial_rpow hd (β := (d : ℝ) - 2) hp (by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith)
  refine ⟨C, hC, fun x ρ hρ => ?_⟩
  have e1 : (2 : ℝ) - d = -((d : ℝ) - 2) := by ring
  have e2 : (d : ℝ) / (2 * d / (2 * d - 1)) - ((d : ℝ) - 2) = 3 / 2 := by
    field_simp
    ring
  simpa only [e1, e2] using h x ρ hρ

end IsotropicDrift.Foundations
