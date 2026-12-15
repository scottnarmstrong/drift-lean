/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# Far points are at quotient distance about the Euclidean one

For an admissible hierarchy at beyond-threshold scales, if every collapsed ball `B̄_{4 r̂_β}(x_β)`
has radius at most `s/1000` and `|x - z| ≥ s`, then `dist_n(x, z) ≥ .99 |x - z|`
(`l.quotient`(b), applied as for the cutoffs `φ_α` of `d.admission`, Section 13).
-/

public section

open PDE Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- The quotient distance for the balls `B̄_{4 r̂_β}(x_β)` of an admissible hierarchy is at least
`.99 |x - z|` as soon as `|x - z| ≥ s` and every such ball has radius at most `s/1000`. -/
theorem quotientFar_threshold (hd : 3 ≤ d) (hα : 1 < α)
    (hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (z x : Vec d) (s : ℝ),
      (∀ β ∈ H, 4000 * (cRad d * β.radius) ≤ s) → s ≤ vecEuclideanNorm (x - z) →
      0.99 * vecEuclideanNorm (x - z) ≤ quotientDistBalls
        ((fun β : Label d => (β.center, (4 * cRad d) * β.radius)) '' H) x z := by
  obtain ⟨A, hA⟩ := quotient_paid_threshold hd hα hSep
  refine ⟨A, fun S hS n H hH z x s hsmall hfar => ?_⟩
  let D := 4 * cRad d
  let L := (fun β : Label d => (⟨β, β.center, D * β.radius⟩ : LBall d)) '' H
  have hRad : (2 : ℝ) ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hRad]
  have hAtt : (2 : ℝ) ≤ cAttach d := hRad.trans
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hDA : D ≤ 2 * cRad d * cAttach d := by
    calc
      _ = (2 * cRad d) * 2 := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAtt (by positivity)
  have hL : IsRescaledList H D L := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ he
      change β = β' at he
      rw [he]
    · rintro _ ⟨β, hβ, rfl⟩
      refine ⟨hβ, le_mul_of_one_le_left (hH.1.1 β hβ).1.le hD, le_rfl, ?_⟩
      change vecEuclideanNorm (β.center - β.center) ≤ D * β.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (zero_le_one.trans hD) (hH.1.1 β hβ).1.le
  have he : ballsOfList L = ((fun β : Label d => (β.center, D * β.radius)) '' H) := by
    rw [ballsOfList, Set.image_image]
  have hmR : meetingRadius (ballsOfList L) univ ≤ ENNReal.ofReal (s / 1000) := by
    unfold meetingRadius
    refine iSup_le fun z => iSup_le fun hz => iSup_le fun _ => ?_
    rw [he] at hz
    obtain ⟨β, hβ, rfl⟩ := hz
    apply ENNReal.ofReal_le_ofReal
    change D * β.radius ≤ _
    have := hsmall β hβ
    rw [le_div_iff₀ (by norm_num)]
    dsimp only [D]
    linarith only [this]
  have hbudget : 1000 * meetingRadius (ballsOfList L) univ ≤
      ENNReal.ofReal (vecEuclideanNorm (x - z)) := by
    have hm : (1000 : ℝ≥0∞) * meetingRadius (ballsOfList L) univ ≤
        1000 * ENNReal.ofReal (s / 1000) := by gcongr
    refine hm.trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hfar]
  have hEq : quotientDistBalls ((fun β : Label d => (β.center, (4 * cRad d) * β.radius)) '' H)
      x z = quotientDistBalls (ballsOfList L) x z := by
    rw [he]
  rw [hEq]
  apply le_quotientDistBalls _
  intro P hP
  exact (hA S hS n H hH D hD hDA L hL univ x z P hP (fun _ _ => mem_univ _)).2 hbudget

end IsotropicDrift.Construction

end
