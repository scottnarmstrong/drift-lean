/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Frozen.Defs.Label
public import IsotropicDrift.Frozen.Defs.Cube
import IsotropicDrift.Proofs.InstallAssembly.CountBox
import IsotropicDrift.Proofs.UpdateCells.Cover
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# `p.install`(iv), first claim: `|Q₀| ≥ |Q|/2`

The labels of generation `n + 1` whose balls `B_{4 r̂}` meet the cube `Q` of side `T` have their
centers within `2T` of the center of `Q`; there are at most `9^d M` of them (the label count `M`
per cube), each ball has volume at most `(2ρ)^d`, `ρ ≥ 4 r̂`, so the removed part has volume at
most `9^d M (2ρ)^d ≤ T^d / 2` (Section 13, proof of `(iv)`, first sentence).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.install`(iv), `|Q₀| ≥ |Q|/2`.** -/
theorem instAsm_Q_half (H : Set (Label d)) (k M : ℕ) {T ρ : ℝ} (hT : 0 < T) (hρ0 : 0 ≤ ρ) (hρT : ρ ≤ T)
    (hcnt : ∀ y, {β ∈ H | β.generation = k ∧ β.center ∈ cube y T}.encard ≤ M)
    (hρ : ∀ β ∈ H, β.generation = k → 4 * (cRad d * β.radius) ≤ ρ)
    (hsmall : ((9 : ℝ) ^ d * M) * (2 * ρ) ^ d ≤ T ^ d / 2) (x : PDE.Vec d) :
    volume (cube x T) / 2 ≤ volume (cube x T \
      ⋃ β ∈ {β ∈ H | β.generation = k}, eBall β.center (4 * (cRad d * β.radius))) := by
  classical
  set B : Set (PDE.Vec d) :=
    ⋃ β ∈ {β ∈ H | β.generation = k}, eBall β.center (4 * (cRad d * β.radius)) with hB
  set S' : Set (Label d) := {β ∈ H | β.generation = k ∧
    (eBall β.center (4 * (cRad d * β.radius)) ∩ cube x T).Nonempty} with hS'
  have hbox : S' ⊆ {β ∈ H | β.generation = k ∧ ∀ i, |β.center i - x i| ≤ (2 : ℕ) * T} := by
    rintro β ⟨hβ, hk, z, hzB, hzQ⟩
    refine ⟨hβ, hk, fun i => ?_⟩
    have h1 : PDE.vecEuclideanNorm (z - β.center) < 4 * (cRad d * β.radius) := hzB
    have h2 : |z i - β.center i| ≤ PDE.vecEuclideanNorm (z - β.center) :=
      (norm_le_pi_norm (z - β.center) i).trans (PDE.norm_le_vecEuclideanNorm _)
    have h3 := hzQ i (mem_univ i)
    have h4 := hρ β hβ hk
    have h5 := abs_lt.mp (lt_of_le_of_lt h2 h1)
    push_cast
    rw [abs_le]
    constructor <;> linarith only [h5.1, h5.2, h3.1, h3.2, h4, hρT]
  have hcard : S'.encard ≤ (((4 * 2 + 1) ^ d * M : ℕ) : ℕ∞) :=
    (Set.encard_le_encard hbox).trans (instAsm_encard_box H k M hT hcnt x 2)
  have hfin : S'.Finite := Set.finite_of_encard_le_coe hcard
  -- the measure of the removed part
  have hsub : cube x T ∩ B ⊆ ⋃ β ∈ hfin.toFinset,
      eBall β.center (4 * (cRad d * β.radius)) := by
    rintro z ⟨hzQ, hzB⟩
    obtain ⟨β, hβ, hz⟩ := mem_iUnion₂.mp hzB
    exact mem_iUnion₂.mpr ⟨β, hfin.mem_toFinset.mpr ⟨hβ.1, hβ.2, z, hz, hzQ⟩, hz⟩
  have hvol : ∀ β ∈ hfin.toFinset, volume (eBall β.center (4 * (cRad d * β.radius))) ≤
      ENNReal.ofReal ((2 * ρ) ^ d) := by
    intro β hβ
    have hβ' := hfin.mem_toFinset.mp hβ
    have h4 := hρ β hβ'.1 hβ'.2.1
    calc volume (eBall β.center (4 * (cRad d * β.radius)))
        ≤ volume (cube β.center (2 * ρ)) :=
          measure_mono (UpdateCells.eBall_subset_cube _ (by linarith only [h4]))
      _ = ENNReal.ofReal ((2 * ρ) ^ d) := UpdateCells.volume_cube_le _ (by linarith only [hρ0])
  have hcardR : (hfin.toFinset.card : ℝ) ≤ 9 ^ d * M := by
    have h : (hfin.toFinset.card : ℕ∞) ≤ (((4 * 2 + 1) ^ d * M : ℕ) : ℕ∞) := by
      rw [← hfin.encard_eq_coe_toFinset_card]
      exact hcard
    have h' : hfin.toFinset.card ≤ (4 * 2 + 1) ^ d * M := by exact_mod_cast h
    have h'' : (hfin.toFinset.card : ℝ) ≤ (((4 * 2 + 1) ^ d * M : ℕ) : ℝ) := by exact_mod_cast h'
    refine h''.trans (le_of_eq ?_)
    push_cast
    norm_num
  have hrem' : volume (cube x T ∩ B) ≤ ENNReal.ofReal (T ^ d / 2) := by
    calc volume (cube x T ∩ B) ≤ volume (⋃ β ∈ hfin.toFinset,
          eBall β.center (4 * (cRad d * β.radius))) := measure_mono hsub
      _ ≤ ∑ β ∈ hfin.toFinset, volume (eBall β.center (4 * (cRad d * β.radius))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _β ∈ hfin.toFinset, ENNReal.ofReal ((2 * ρ) ^ d) := Finset.sum_le_sum hvol
      _ = ENNReal.ofReal (hfin.toFinset.card * (2 * ρ) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (T ^ d / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (hfin.toFinset.card : ℝ) * (2 * ρ) ^ d ≤ (9 ^ d * M) * (2 * ρ) ^ d :=
                mul_le_mul_of_nonneg_right hcardR (pow_nonneg (by linarith only [hρ0]) _)
            _ ≤ _ := hsmall
  -- conclude
  have hQ : volume (cube x T) = ENNReal.ofReal (T ^ d) := UpdateCells.volume_cube_le _ hT.le
  have hsplit : volume (cube x T) ≤ volume (cube x T ∩ B) + volume (cube x T \ B) :=
    measure_le_inter_add_sdiff _ _ _
  have hhalf : ENNReal.ofReal (T ^ d / 2) + ENNReal.ofReal (T ^ d / 2) = volume (cube x T) := by
    rw [hQ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hfinite : ENNReal.ofReal (T ^ d / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2 : ENNReal.ofReal (T ^ d / 2) + ENNReal.ofReal (T ^ d / 2) ≤
      volume (cube x T \ B) + ENNReal.ofReal (T ^ d / 2) := by
    rw [hhalf]
    refine hsplit.trans ?_
    rw [add_comm (volume (cube x T \ B))]
    exact add_le_add_left hrem' _
  have h3 := (ENNReal.add_le_add_iff_right hfinite).mp h2
  have e : volume (cube x T) / 2 = ENNReal.ofReal (T ^ d / 2) := by
    rw [hQ, ENNReal.ofReal_div_of_pos two_pos]
    simp
  rw [e]
  exact h3

end IsotropicDrift.Construction

end
