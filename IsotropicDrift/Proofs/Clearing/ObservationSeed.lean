/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.Anchor
public import IsotropicDrift.Foundations.Clearing.SegmentSeed
public import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The initial divergence current for the exterior observation -/

public section

open PDE Set MeasureTheory IsotropicDrift.Foundations
open scoped ENNReal

namespace IsotropicDrift.Construction

private theorem seed_window_bounds {d : ℕ} (hd : 0 < d) {x v : Vec d} {R : ℝ} (hR : 0 < R)
    (hv : vecEuclideanNorm v = 1) :
    let A := euclideanBall (x + (6 * Real.sqrt d * R) • v) R
    let B := euclideanBall x R
    let W := euclideanBall x (8 * Real.sqrt d * R)
    let S := euclideanClosedBall x ((6 * Real.sqrt d + 1) * R)
    B ⊆ S ∧ A ⊆ S ∧ B ⊆ W ∧ A ⊆ W ∧
      ∀ y ∈ B, ∀ a ∈ A, vecEuclideanNorm (a - y) < 8 * Real.sqrt d * R := by
  intro A B W S
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdR
  have hSR : R ≤ Real.sqrt (d : ℝ) * R := le_mul_of_one_le_left hR.le hs
  have hW : 0 < 8 * Real.sqrt (d : ℝ) * R := by positivity
  have hS : 0 ≤ (6 * Real.sqrt (d : ℝ) + 1) * R := by positivity
  let c := x + (6 * Real.sqrt d * R) • v
  have hc : vecEuclideanNorm (c - x) = 6 * Real.sqrt d * R := by
    change vecEuclideanNorm (x + (6 * Real.sqrt d * R) • v - x) = _
    rw [add_sub_cancel_left, vecEuclideanNorm_smul, hv, mul_one, abs_of_nonneg (by positivity)]
  have ha (a : Vec d) (ha : a ∈ A) :
      vecEuclideanNorm (a - x) < (6 * Real.sqrt d + 1) * R := by
    have ha' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp ha
    have h := norm_sub_le_path a c x
    change vecEuclideanNorm (a - c) < R at ha'
    rw [hc] at h
    linarith only [h, ha']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS).mpr
    have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
    linarith only [h, hSR, hR]
  · exact fun a h => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS).mpr (ha a h).le
  · intro y hy
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hW).mpr
    have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
    linarith only [h, hSR, hR]
  · intro a h
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hW).mpr
    linarith only [ha a h, hSR, hR]
  · intro y hy a hx
    have h := norm_sub_le_path a x y
    rw [vecEuclideanNorm_sub_comm x y] at h
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
    linarith only [h, hy', ha a hx, hSR]

/-- The segment current from Section 8, supported inside the initial
observation ball and outside the higher-generation obstacle. -/
theorem exists_clearing_observation_seed {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {ι : Type} [Fintype ι] (p : ι → Vec d) (b : ι → ℝ)
      (x : Vec d) (R : ℝ), 0 < R →
      (∀ i, 0 < b i) → (∀ i, 10 * Real.sqrt d * R ≤ b i) →
      (∀ i, (3 / 4) * b i ≤ vecEuclideanNorm (x - p i)) →
      (Pairwise fun i j => |vecDot (radialDir (p i) x) (radialDir (p j) x)| ≤ 1 / (10 * (d : ℝ))) →
      ∀ (E O : Set (Vec d)), MeasurableSet E →
        O ∩ euclideanBall x (8 * Real.sqrt d * R) ⊆ ⋃ i, euclideanClosedBall (p i) (b i) →
        Disjoint E (⋃ i, euclideanClosedBall (p i) (b i)) →
        ∀ f : Vec d → ℝ, MemLp f 3 volume → (∫ y, f y) = 0 →
          Function.support f ⊆ euclideanBall x R ∩ E →
        ∃ G : Vec d → Vec d,
          Function.support G ⊆ euclideanClosedBall x ((6 * Real.sqrt d + 1) * R) \ O ∧
          DeRham.has_divergence G (-f) ∧
          GradMemLpOn univ (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) G ∧
          eLpNorm (fun x => vecEuclideanNorm (G x))
            (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) volume ≤
            C * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) * eLpNorm f 3 volume := by
  have hd₀ : 0 < d := by omega
  let L : ℝ := 8 * Real.sqrt d
  have hL : 0 < L := by
    have : (0 : ℝ) < d := by exact_mod_cast hd₀
    dsimp [L]
    positivity
  obtain ⟨D, hD, hAnchor⟩ := exists_clearing_protected_anchor hd₀
  obtain ⟨C, hC, hSeed⟩ := Clearing.exists_clearing_segment_seed hd (D * L ^ d)
    (mul_nonneg hD (pow_nonneg hL.le _))
  let C' := C * ENNReal.ofReal (L ^ (3 / 4 : ℝ))
  have hC' : C' < ∞ := ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top
  refine ⟨C', hC', ?_⟩
  intro ι inst p b x R hR hb hLarge hClose hGram E O hEm hCover hDisj f hf hf₀ hfs
  obtain ⟨v, ψ, hv, hψ, hψc, hψs, _, hψ₁, hψbd, hAvoid, _⟩ :=
    hAnchor p b hb x R hR hLarge hClose hGram E O hCover hDisj
  obtain ⟨hBS, hAS, hBW, hAW, hDist⟩ := seed_window_bounds (x := x) hd₀ hR hv
  have hs := (subset_tsupport ψ).trans hψs
  have hψbd' (a : Vec d) : |ψ a| ≤ (D * L ^ d) / (L * R) ^ d := by
    refine (hψbd a).trans_eq ?_
    rw [mul_pow]
    field_simp [pow_ne_zero d hL.ne', pow_ne_zero d hR.ne']
    simp only [L, mul_pow]
    ring
  obtain ⟨G, hG, hSeg, hDiv, hGp, hBound⟩ :=
    hSeed x (mul_pos hL hR) (euclideanBall x R ∩ E) O
      ((measurableSet_euclideanBall x R).inter hEm) (inter_subset_left.trans hBW) ψ
      hψ hψc (hs.trans hAW) hψ₁ hψbd'
      (fun y hy a ha => hDist y hy.1 a (hs ha)) hAvoid f hf hf₀ hfs
  refine ⟨G, ?_, hDiv, hGp, hBound.trans_eq ?_⟩
  · intro z hz
    obtain ⟨y, hy, a, ha, hzSeg⟩ := hSeg z hz
    exact ⟨(convex_euclideanClosedBall _ _).segment_subset (hBS hy.1) (hAS (hs ha)) hzSeg, (hG hz).2⟩
  · rw [Real.mul_rpow hL.le hR.le, ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _)]
    dsimp [C']
    ac_rfl

end IsotropicDrift.Construction
