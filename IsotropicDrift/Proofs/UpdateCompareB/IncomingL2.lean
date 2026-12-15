/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateCompareB.Incoming
import IsotropicDrift.Proofs.UpdateTrialCap.CubeBound
import IsotropicDrift.Proofs.UpdateStage3.AvgNorm
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# `N ‖f_ν‖_{L²(U)} ≤ C l d_ν` from `e.upd.incoming` (Section 11)

`U = B_{6S}(z_c)`, `N = S^{1-d/2}`, `S = l s`.  The ball `U` is covered by the cubes of side `s` centred
at `z_c + (s/2) k`, `|k_i| ≤ 12 l`, on which `s ‖f‖_{L̲^{2d}} ≤ d_ν`
(`trialCap_ball_norm_of_cubes`); the normalized `L²` norm is at most the normalized `L^{2d}` norm,
and `∫_U |f|² ≤ |U| ‖f‖²_{L̲²(U)}`.  The constant depends on `d` only.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- The `L²` bound on the ball from the `L^{2d}` bound on the ball. -/
theorem cmpb_l2_of_avg {x : Vec d} {S : ℝ} (hS : 0 < S) {f : Vec d → Vec d} {B : ℝ}
    (hB : 0 ≤ B) (hf : VecMemLp (2 * d : ℕ) (eBall x (6 * S)) f)
    (h : ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x (6 * S)) f ≤ ENNReal.ofReal B)
    (hd : 1 ≤ d) :
    ∫ y in eBall x (6 * S), vecNormSq (f y) ≤
      (volume (eBall x (6 * S))).toReal * (B / S) ^ 2 := by
  have h6 : 0 < 6 * S := by positivity
  have hpos : 0 < volume (eBall x (6 * S)) := Foundations.HarnackCore.volume_eBall_pos x h6
  have htop : volume (eBall x (6 * S)) < ⊤ :=
    (Foundations.HarnackCore.volume_eBall_ne_top x h6).lt_top
  have hmeas : AEStronglyMeasurable (fun y => vecEuclideanNorm (f y))
      (volume.restrict (eBall x (6 * S))) :=
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun j => (hf j).aemeasurable).aestronglyMeasurable
  have h2 : avgLpNorm 2 (eBall x (6 * S)) (fun y => vecEuclideanNorm (f y)) ≤
      avgLpNorm (2 * d : ℕ) (eBall x (6 * S)) (fun y => vecEuclideanNorm (f y)) :=
    Foundations.PoincareForms.avgLpNorm_mono_exponent
      (by exact_mod_cast (by omega : 2 ≤ 2 * d)) hpos htop _
  have h3 : avgLpNorm (2 * d : ℕ) (eBall x (6 * S)) (fun y => vecEuclideanNorm (f y)) ≤
      ENNReal.ofReal (B / S) := by
    change vecAvgLpNorm (2 * d : ℕ) (eBall x (6 * S)) f ≤ _
    rw [ENNReal.ofReal_div_of_pos hS, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hS).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  have h4 := UpdateStage3.stage3_sq_integral_le_of_avgLpNorm (div_nonneg hB hS.le) hpos.ne' htop.ne
    hmeas (h2.trans h3)
  refine le_trans (le_of_eq ?_) h4
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [vecEuclideanNorm]
  rw [Real.sq_sqrt (vecNormSq_nonneg _)]

/-- The arithmetic of the exponents: `√(V (6S)^d) (B/S) S^{1-d/2} = √(6^d V) B`. -/
theorem cmpb_l2_arith {S V B : ℝ} (hS : 0 < S) (hV : 0 ≤ V) (hB : 0 ≤ B) (d : ℕ) :
    Real.sqrt (((6 * S) ^ d * V) * (B / S) ^ 2) * S ^ (1 - (d : ℝ) / 2) =
      Real.sqrt (6 ^ d * V) * B := by
  have h1 : ((6 * S) ^ d * V) * (B / S) ^ 2 = (6 ^ d * V) * ((S ^ d) * (B / S) ^ 2) := by
    rw [mul_pow]
    ring
  rw [h1, Real.sqrt_mul (x := 6 ^ d * V) (by positivity) ((S ^ d) * (B / S) ^ 2),
    Real.sqrt_mul (x := S ^ d) (by positivity) ((B / S) ^ 2), Real.sqrt_sq (div_nonneg hB hS.le)]
  have h2 : Real.sqrt (S ^ d) * S ^ (1 - (d : ℝ) / 2) = S := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS.le,
      ← Real.rpow_add hS]
    have e : (d : ℝ) * (1 / 2) + (1 - (d : ℝ) / 2) = 1 := by ring
    rw [e, Real.rpow_one]
  calc Real.sqrt (6 ^ d * V) * (Real.sqrt (S ^ d) * (B / S)) * S ^ (1 - (d : ℝ) / 2)
      = Real.sqrt (6 ^ d * V) * ((Real.sqrt (S ^ d) * S ^ (1 - (d : ℝ) / 2)) * (B / S)) := by ring
    _ = Real.sqrt (6 ^ d * V) * B := by
      rw [h2]
      field_simp

/-- **`N ‖f_ν‖_{L²(U)} ≤ C l d_ν`** (Section 11), from `e.upd.incoming` on the cubes of side `s_ν` in
`Q_{R'}`, `U = B_{6S}(z_c)`, `N = S^{1-d/2}`, `S = s_{ν+1}`, `l = l_ν`; `C = C(d)`. -/
theorem cmpb_incoming_l2 (hd : 3 ≤ d) :
    ∃ Cinc : ℝ, 0 < Cinc ∧ ∀ (p : ConstructionParams d) (n ν : ℕ) (z zc : Fin d → ℤ) (R' : ℝ)
      (f : Vec d → Vec d),
      workSide p n ν + 19 * substepScale p n (ν + 1) ≤ R' →
      (∀ i, |(zc i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * substepScale p n (ν + 1)) →
      (∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f) →
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) R' →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) f ≤
          ENNReal.ofReal (substepD p n ν)) →
      Real.sqrt (∫ x in eBall (latticePoint zc) (6 * substepScale p n (ν + 1)), vecNormSq (f x)) *
          substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2) ≤
        Cinc * substepRatio p n ν * substepD p n ν := by
  obtain ⟨C, hC, hcubes⟩ := trialCap_ball_norm_of_cubes d
  set V1 := (volume (eBall (0 : Vec d) 1)).toReal with hV1
  have hV1p : 0 < V1 :=
    ENNReal.toReal_pos (Foundations.HarnackCore.volume_eBall_pos _ one_pos).ne'
      (Foundations.HarnackCore.volume_eBall_ne_top _ one_pos)
  refine ⟨Real.sqrt (6 ^ d * V1) * C, by positivity, ?_⟩
  intro p n ν z zc R' f hR hzc hf hinc
  obtain ⟨a, b, hab, hsa, hSb, hra⟩ := cmpb_substep_scales p n ν
  have hs0 := UpdateConcentration.substepScale_pos p n ν
  have hD := (UpdateConcentration.substepD_pos p n ν).le
  set m : ℕ := 3 ^ (b - a) with hm
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by norm_num)
  have hmr : (m : ℝ) = substepRatio p n ν := by rw [hra, hm]; push_cast; rfl
  have hSm : substepScale p n (ν + 1) = (m : ℝ) * substepScale p n ν := by
    rw [hmr]
    unfold substepRatio
    field_simp
  set s := substepScale p n ν with hs
  set S := substepScale p n (ν + 1) with hS
  have hS0 : 0 < S := UpdateConcentration.substepScale_pos p n (ν + 1)
  have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hsS : s ≤ S := by rw [hSm]; exact le_mul_of_one_le_left hs0.le hmr1
  set x : Vec d := latticePoint zc with hx
  have hball : eBall x (6 * ((m : ℝ) * s)) = eBall x (6 * S) := by rw [hSm]
  have hfB0 : VecMemLp (2 * d : ℕ) (eBall x (6 * S)) f := fun i =>
    ((hf _ (Foundations.HarnackCore.eBall_closure_compact x (by positivity : (0 : ℝ) < 6 * S)) i)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hfB : VecMemLp (2 * d : ℕ) (eBall x (6 * ((m : ℝ) * s))) f := by
    rw [hball]
    exact hfB0
  have hcube : ∀ k : Fin d → ℤ, (∀ i, |k i| ≤ 12 * (m : ℤ)) →
      VecMemLp (2 * d : ℕ) (cube (x + (s / 2) • fun i => (k i : ℝ)) s) f ∧
      ENNReal.ofReal s * vecAvgLpNorm (2 * d : ℕ) (cube (x + (s / 2) • fun i => (k i : ℝ)) s) f ≤
        ENNReal.ofReal (substepD p n ν) := by
    intro k hk
    refine ⟨cmpb_vecMemLp_cube hf _ _, hinc _ (cmpb_cube_subset_cube fun i => ?_)⟩
    have hk' : |(k i : ℝ)| ≤ 12 * (m : ℝ) := by exact_mod_cast hk i
    have h1 : |(x + (s / 2) • fun i => (k i : ℝ)) i - latticePoint z i| ≤
        |(zc i : ℝ) - (z i : ℝ)| + s / 2 * (12 * (m : ℝ)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, latticePoint]
      have := abs_add_le ((zc i : ℝ) - (z i : ℝ)) (s / 2 * (k i : ℝ))
      rw [abs_mul, abs_of_pos (half_pos hs0)] at this
      have e : (zc i : ℝ) + s / 2 * (k i : ℝ) - (z i : ℝ) =
          ((zc i : ℝ) - (z i : ℝ)) + s / 2 * (k i : ℝ) := by ring
      rw [e]
      refine this.trans ?_
      have := mul_le_mul_of_nonneg_left hk' (half_pos hs0).le
      linarith only [this]
    have h2 := hzc i
    have h3 : s / 2 * (12 * (m : ℝ)) = 6 * S := by rw [hSm]; ring
    linarith only [h1, h2, h3, hR, hsS, hS0]
  have hmain := hcubes x s hs0 m hm1 (2 * d : ℕ) (by exact_mod_cast (by omega : 1 ≤ 2 * d))
    (ENNReal.natCast_ne_top _) f hfB (substepD p n ν) hD hcube
  rw [hball, ← hSm] at hmain
  have hl2 := cmpb_l2_of_avg hS0 (B := C * m * substepD p n ν) (by positivity)
    hfB0 hmain (by omega)
  have hvol : (volume (eBall x (6 * S))).toReal = (6 * S) ^ d * V1 := by
    have h6 : 0 < 6 * S := by positivity
    have h := volume_eBall_scale (0 : Vec d) x one_pos h6
    rw [div_one] at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hvol] at hl2
  calc Real.sqrt (∫ y in eBall x (6 * S), vecNormSq (f y)) * S ^ (1 - (d : ℝ) / 2)
      ≤ Real.sqrt (((6 * S) ^ d * V1) * (C * m * substepD p n ν / S) ^ 2) *
          S ^ (1 - (d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hl2) (by positivity)
    _ = Real.sqrt (6 ^ d * V1) * (C * m * substepD p n ν) :=
        cmpb_l2_arith hS0 hV1p.le (by positivity) d
    _ = Real.sqrt (6 ^ d * V1) * C * substepRatio p n ν * substepD p n ν := by
        rw [← hmr]; ring

end IsotropicDrift.UpdateCompareB

end
