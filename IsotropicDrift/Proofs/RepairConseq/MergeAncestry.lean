/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.MergeFun
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Merge.Round
import IsotropicDrift.Proofs.Merge.Enclosing
import PDEFoundation.Ambient.Basis

/-! # Ancestry and carrier bounds for retained merge outputs -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι κ : Type*}

theorem mergeOutput_ancestral_ball {D u : ℝ} {W : ℕ} {F : Set (MBall d ι)}
    (hD : 1 ≤ D) (hF : IsMergeInput u F) {M : MBall d ι} (hM : M ∈ mergeOutput D W F)
    {a : ι} (ha : a ∈ M.ancestry) :
    ∃ B ∈ F, a ∈ B.ancestry ∧ B.carrier ⊆ M.carrier := by
  suffices ∀ j M, M ∈ mergeRoundsFn D W F j → a ∈ M.ancestry →
      ∃ B ∈ F, a ∈ B.ancestry ∧ B.carrier ⊆ M.carrier by
    exact this _ M hM ha
  intro j
  induction j with
  | zero => exact fun M hM ha => ⟨M, hM, ha, Subset.rfl⟩
  | succ j ih =>
    rintro M ⟨C, hC, hc, hparent⟩ ha
    have hfin := component_finite (mergeRoundsFn_input (W := W) hD hF j).1 hC hc
    obtain ⟨hsub, _, heq⟩ := mergeRound_seed_data hfin hparent
    rw [heq] at ha
    obtain ⟨A, hA, ha⟩ := mem_iUnion₂.mp ha
    obtain ⟨B, hB, hab, hBA⟩ := ih A (joinComponent_subset hC hA) ha
    exact ⟨B, hB, hab, hBA.trans (hsub A hA)⟩

theorem MBall.radius_le_of_carrier_subset (i : Fin d)
    {A M : MBall d ι} (hA : 0 ≤ A.radius) (hAM : A.carrier ⊆ M.carrier) :
    A.radius ≤ M.radius := by
  let v := A.radius • basisVec i
  let x := A.center + v
  let y := A.center - v
  have hv : vecEuclideanNorm v = A.radius := by
    rw [show v = A.radius • basisVec i from rfl, vecEuclideanNorm_smul,
      vecEuclideanNorm_basisVec, abs_of_nonneg hA, mul_one]
  have hx : x ∈ A.carrier := by
    change vecEuclideanNorm (A.center + v - A.center) ≤ A.radius
    rw [add_sub_cancel_left, hv]
  have hy : y ∈ A.carrier := by
    change vecEuclideanNorm (A.center - v - A.center) ≤ A.radius
    rw [sub_right_comm, sub_self, zero_sub, vecEuclideanNorm_neg, hv]
  have hMx : vecEuclideanNorm (x - M.center) ≤ M.radius := hAM hx
  have hMy : vecEuclideanNorm (y - M.center) ≤ M.radius := hAM hy
  have hxy : vecEuclideanNorm (x - y) = 2 * A.radius := by
    have e : x - y = (2 : ℝ) • v := by
      dsimp [x, y]
      module
    rw [e, vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hv]
  have ht := norm_sub_triangle x M.center y
  rw [hxy, vecEuclideanNorm_sub_comm M.center y] at ht
  linarith only [hMx, hMy, ht]

theorem mergeOutput_radius_lower {D u r : ℝ} {W : ℕ} {F : Set (MBall d ι)}
    (i : Fin d) (hD : 1 ≤ D) (hF : IsMergeInput u F) (hr : ∀ B ∈ F, r ≤ B.radius)
    {M : MBall d ι} (hM : M ∈ mergeOutput D W F) : r ≤ M.radius := by
  obtain ⟨a, ha⟩ := ((mergeRoundsFn_input (W := W) hD hF _).1.1 M hM).2.2.2
  obtain ⟨B, hB, _, hsub⟩ := mergeOutput_ancestral_ball hD hF hM ha
  exact (hr B hB).trans (MBall.radius_le_of_carrier_subset i (hF.1 B hB).1 hsub)

end IsotropicDrift.Construction
