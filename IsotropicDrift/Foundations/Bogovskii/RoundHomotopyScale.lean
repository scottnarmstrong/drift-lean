/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundKernelScale
public import IsotropicDrift.Foundations.Bogovskii.RoundHomotopySobolev
import IsotropicDrift.Foundations.Bogovskii.ZeroBoundaryScale

/-!
# Uniform Sobolev bounds for the scaled round skew homotopy

Including the scale-invariant correction used in
Section 9 of an earlier version.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem w1p_cast_toFun {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞}
    (h : U = V) (u : W1pFunction U p) :
    (h ▸ u : W1pFunction V p).toFun = u.toFun := by
  cases h
  rfl

private theorem w1p_cast_grad {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞}
    (h : U = V) (u : W1pFunction U p) :
    (h ▸ u : W1pFunction V p).grad = u.grad := by
  cases h
  rfl

private theorem w1p_cast_hasSupportedSmoothApproximation {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞}
    (h : U = V) (u : W1pFunction U p) (hu : u.HasSupportedSmoothApproximation) :
    (h ▸ u : W1pFunction V p).HasSupportedSmoothApproximation := by
  cases h
  exact hu

/-- Scaling a fixed density on the unit ball gives a round skew
homotopy whose first derivative bound is independent of centre and radius. -/
theorem exists_scaledRoundHomotopy_sobolev {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) :
    let p := ENNReal.ofReal q
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      let U := euclideanBall c R
      ∀ {J : Vec d → Vec d}, (∀ i : Fin d, MemLp (fun x => J x i) p (volumeOn U)) →
      ∃ H : Fin d → Fin d → W1pFunction U p,
        (∀ i j, (H i j).HasSupportedSmoothApproximation) ∧
        (∀ i j, (⇑(H i j) : Vec d → ℝ) =ᵐ[volumeOn U]
          fun x => roundHomotopy c R (scaledRoundDensity c R θ) J x i j) ∧
        ∀ i j k, eLpNorm (fun x => (H i j).grad x k) p (volumeOn U) ≤
          C * (eLpNorm (fun x => J x i) p (volumeOn U) + eLpNorm (fun x => J x j) p (volumeOn U)) := by
  let p := ENNReal.ofReal q
  let B := euclideanBall (0 : Vec d) 1
  obtain ⟨C, hC, hsolve⟩ := exists_roundHomotopy_sobolev hd hq
    (c := (0 : Vec d)) (R := 1) one_pos hθ hθc hθs
  refine ⟨C, hC, ?_⟩
  intro c R hR U J hJ
  let T := fun y : Vec d => R • y + c
  let G := J ∘ T
  have hU : translateSet c (R • B) = U := by
    dsimp only [B, U]
    rw [DGNM.translateSet_smul_euclideanBall c hR, mul_one]
  have hG (i : Fin d) : MemLp (fun y => G y i) p (volumeOn B) := by
    have h : MemLp (fun x => J x i) p (Measure.map T (volumeOn B)) := by
      change MemLp _ p (Measure.map (fun y => R • y + c) (volumeOn B))
      rw [DGNM.map_affineScale_volumeOn c hR B, hU]
      exact (hJ i).smul_measure ENNReal.ofReal_ne_top
    exact h.comp_of_map (DGNM.affineScale c hR.ne').measurable.aemeasurable
  obtain ⟨K, hKA, hK, hKd⟩ := hsolve hG
  let H (i j : Fin d) := hU ▸ (((K i j).dilate hR).translate c)
  have hH (i j : Fin d) (y : Vec d) : H i j (T y) = R * K i j y := by
    dsimp only [H]
    rw [w1p_cast_toFun]
    simp only [W1pFunction.translate_toFun, W1pFunction.dilate_toFun, T, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hHd (i j : Fin d) (y : Vec d) : (H i j).grad (T y) = (K i j).grad y := by
    dsimp only [H]
    rw [w1p_cast_grad]
    simp only [W1pFunction.translate_grad, W1pFunction.dilate_grad, T, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i j
    have h := hKA i j
    obtain ⟨A⟩ := h
    have hA : (((K i j).dilate hR).translate c).HasSupportedSmoothApproximation :=
      ⟨affineSupportedSmoothApproximation A c hR⟩
    exact w1p_cast_hasSupportedSmoothApproximation hU _ hA
  · intro i j
    have h := DGNM.ae_comp_affineScale_iff c hR (V := B)
      (P := fun x => H i j x = roundHomotopy c R (scaledRoundDensity c R θ) J x i j)
    rw [hU] at h
    apply h.mp
    filter_upwards [hK i j] with y hy
    change H i j (T y) = _
    rw [hH i j, hy]
    exact (congrFun (congrFun (roundHomotopy_scaledRoundDensity c hR θ J y) i) j).symm
  · intro i j k
    let A := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / p).toReal
    have hA₀ : A ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR d)))
      ENNReal.ofReal_ne_top).ne'
    have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    have hs (f : Vec d → ℝ) :
        eLpNorm (fun y => f (T y)) p (volumeOn B) = A * eLpNorm f p (volumeOn U) := by
      have h := DGNM.eLpNorm_comp_affineScale c hR B f p
      rwa [hU] at h
    have h := hs (fun x => (H i j).grad x k)
    simp_rw [hHd] at h
    have hb := hKd i j k
    rw [h] at hb
    change A * _ ≤ C * (eLpNorm (fun y => J (T y) i) p (volumeOn B) +
      eLpNorm (fun y => J (T y) j) p (volumeOn B)) at hb
    rw [hs (fun x => J x i), hs (fun x => J x j), ← mul_add, mul_left_comm C A] at hb
    simpa only [ENNReal.inv_mul_cancel_left hA₀ hAt] using mul_le_mul_right hb A⁻¹

end IsotropicDrift.Foundations.Bogovskii
