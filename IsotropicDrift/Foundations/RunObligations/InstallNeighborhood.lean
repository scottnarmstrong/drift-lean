/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Proofs.Merge.Isolation
import IsotropicDrift.Proofs.Merge.Enclosing
import PDEFoundation.Ambient.Basis

/-! # Local finiteness of the installation balls (Section 13) -/

public section

open Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem radius_le_of_carrier_subset {ι : Type*} (i : Fin d)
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

private theorem lower_radius_rounds {ι : Type*} (i : Fin d) {r D : ℝ} {W : ℕ}
    {F : Set (MBall d ι)} (hr : 0 ≤ r) (hF : ∀ A ∈ F, r ≤ A.radius) (j : ℕ) :
    ∀ M ∈ mergeRoundsFn D W F j, r ≤ M.radius := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rintro M ⟨A, hA, _, ⟨_, rfl⟩ | ⟨_, hM⟩⟩
    · exact ih _ hA
    · have hAM : A.carrier ⊆ M.carrier := fun x hx =>
        hM.1.1 (mem_iUnion₂.mpr ⟨A, mem_joinComponent_self, hx⟩)
      exact (ih A hA).trans (radius_le_of_carrier_subset i (hr.trans (ih A hA)) hAM)

private theorem input_radius_pos (c : RepairCtx d) (n : ℕ) :
    0 < 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) := by
  unfold ScaleParameters.bigL ScaleParameters.r
  positivity

/-- Each retained repair radius is bounded below by the common positive input radius
(Section 13). -/
theorem RepairCtx.install_radius_lower (c : RepairCtx d) (n : ℕ) (hd : 0 < d)
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) :
    2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) ≤ γ.radius := by
  have hF : ∀ A ∈ c.groupInputs (c.activeAfter n) n,
      2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) ≤ A.radius := by
    rintro A ⟨_, α, _, _, _, rfl⟩
    exact le_rfl
  exact lower_radius_rounds ⟨0, hd⟩ (input_radius_pos c n).le hF _ γ hγ.2.1

/-- An admitted group has a positive repair radius (Section 13). -/
theorem RepairCtx.install_radius_pos (c : RepairCtx d) (n : ℕ) (hd : 0 < d)
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) : 0 < γ.radius :=
  (input_radius_pos c n).trans_le (c.install_radius_lower n hd hγ)

/-- Every point has an open neighborhood meeting at most one admitted repair ball
(Section 13). -/
theorem RepairCtx.exists_install_neighborhood (c : RepairCtx d) (n : ℕ) (hd : 0 < d)
    (x : Vec d) :
    ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
      {γ ∈ c.admitted n | (V ∩ repairBall γ).Nonempty}.Subsingleton := by
  let r := 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1)
  have hr : 0 < r := input_radius_pos c n
  let V := eBall x r
  have hV : IsOpen V := continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
    |>.isOpen_preimage _ isOpen_Iio
  have hFx : ∀ B ∈ c.groupInputs (c.activeAfter n) n, 1 ≤ B.weight := by
    rintro B ⟨_, α, hα, ⟨co, hco, _⟩, _, rfl⟩
    exact Nat.succ_le_iff.mpr ((ncard_pos (candidate_cores_finite c _ n α hα)).mpr ⟨co, hco⟩)
  have his := mergeOutput_isolated_of_pos_weight (D := 4) (W := c.p.capW0 n) hFx
  refine ⟨V, hV, ?_, ?_⟩
  · change vecEuclideanNorm (x - x) < r
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr
  · rintro A ⟨hA, y, hyV, hyA⟩ B ⟨hB, z, hzV, hzB⟩
    by_contra hne
    apply his hA.2.1 hB.2.1 hne
    change vecEuclideanNorm (A.center - B.center) ≤ 4 * (A.radius + B.radius)
    change vecEuclideanNorm (y - x) < r at hyV
    change vecEuclideanNorm (z - x) < r at hzV
    change vecEuclideanNorm (y - A.center) < 2 * A.radius at hyA
    change vecEuclideanNorm (z - B.center) < 2 * B.radius at hzB
    have h₁ := norm_sub_triangle A.center y B.center
    have h₂ := norm_sub_triangle y x B.center
    have h₃ := norm_sub_triangle x z B.center
    rw [vecEuclideanNorm_sub_comm A.center y] at h₁
    rw [vecEuclideanNorm_sub_comm x z] at h₃
    have hAr : r ≤ A.radius := c.install_radius_lower n hd hA
    have hBr : r ≤ B.radius := c.install_radius_lower n hd hB
    linarith only [h₁, h₂, h₃, hyV, hzV, hyA, hzB, hAr, hBr, hr]

end IsotropicDrift.Construction
