/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import PDEFoundation.Sobolev.Ch4.Lipschitz

/-!
# The cutoff `θ_γ`: continuity, bounds, support (Section 13)

For a group `γ` with finitely many candidates and positive candidate radii, `θ_γ` is a continuous
function with values in `[0, 1]` (the cutoffs `φ_α` are Lipschitz functions of the quotient
distance `dist_n`); and, if `tsupport φ_α ⊆ B̄_{3.96 r̂_α}(x_α)`, then `θ_γ = 0` off
`⋃_{α ∈ γ} B_{4 r̂_α}(x_α)`.
-/

public section

open MeasureTheory Set Filter
open PDE PDE.Ch4Infra

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem quotientDistBalls_eucLip (F : Set (Vec d × ℝ)) (c : Vec d) :
    EucLip 1 (fun x => quotientDistBalls F x c) := by
  have h (x y : Vec d) :
      quotientDistBalls F x c ≤ vecEuclideanNorm (x - y) + quotientDistBalls F y c := by
    refine (quotientDistBalls_le_prefix F x y c).trans (add_le_add_left ?_ _)
    rw [vecEuclideanNorm_sub_comm x y]
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact le_rfl
  intro x y
  have h₁ := h x y
  have h₂ := h y x
  rw [vecEuclideanNorm_sub_comm y x] at h₂
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- The quotient distance `dist_n(·, z)` is continuous. -/
theorem continuous_distN (c : RepairCtx d) (n : ℕ) (z : Vec d) :
    Continuous fun x => distN c.p (c.st n).labels x z :=
  (quotientDistBalls_eucLip _ z).continuous zero_le_one

/-- The cutoff `φ_α` is continuous. -/
theorem continuous_phi (c : RepairCtx d) (n : ℕ) (α : CandBall d) : Continuous (c.phi n α) := by
  unfold RepairCtx.phi
  have := continuous_distN c n α.center
  fun_prop

/-- `0 ≤ φ_α ≤ 1` when `r̂_α > 0`. -/
theorem phi_mem_Icc (c : RepairCtx d) (n : ℕ) {α : CandBall d} (hα : 0 < cRad d * α.radius)
    (x : Vec d) : c.phi n α x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, min_le_left _ _⟩
  unfold RepairCtx.phi
  exact le_min zero_le_one (div_nonneg (le_max_right _ _) (by positivity))

private theorem theta_eq_prod (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hfin : γ.ancestry.Finite) (x : Vec d) :
    c.theta n γ x = 1 - ∏ α ∈ hfin.toFinset, (1 - c.phi n α x) := by
  rw [RepairCtx.theta, finprod_mem_eq_finite_toFinset_prod _ hfin]

/-- `θ_γ` is continuous. -/
theorem continuous_theta (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (hfin : γ.ancestry.Finite) :
    Continuous (c.theta n γ) := by
  have : c.theta n γ = fun x => 1 - ∏ α ∈ hfin.toFinset, (1 - c.phi n α x) :=
    funext (theta_eq_prod c n hfin)
  rw [this]
  exact continuous_const.sub (continuous_finsetProd _ fun α _ =>
    continuous_const.sub (continuous_phi c n α))

/-- `0 ≤ θ_γ ≤ 1` when all candidate radii are positive. -/
theorem theta_mem_Icc (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (hfin : γ.ancestry.Finite)
    (hrad : ∀ α ∈ γ.ancestry, 0 < α.radius) (x : Vec d) : c.theta n γ x ∈ Icc (0 : ℝ) 1 := by
  have hA : 1 ≤ cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  rw [theta_eq_prod c n hfin]
  have hmem (α) (hα : α ∈ hfin.toFinset) : 1 - c.phi n α x ∈ Icc (0 : ℝ) 1 := by
    have hα' := hfin.mem_toFinset.mp hα
    have := phi_mem_Icc c n (mul_pos (zero_lt_one.trans_le hA) (hrad α hα')) x
    exact ⟨by linarith only [this.2], by linarith only [this.1]⟩
  have hp : 0 ≤ ∏ α ∈ hfin.toFinset, (1 - c.phi n α x) ∧
      ∏ α ∈ hfin.toFinset, (1 - c.phi n α x) ≤ 1 :=
    Finset.prod_induction _ (fun y : ℝ => 0 ≤ y ∧ y ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (by norm_num)⟩)
      ⟨zero_le_one, le_rfl⟩ hmem
  exact ⟨by linarith only [hp.2], by linarith only [hp.1]⟩

/-- **(A5), pointwise**: `θ_γ = 0` off `⋃_{α ∈ γ} B_{4 r̂_α}(x_α)`, from
`tsupport φ_α ⊆ B̄_{3.96 r̂_α}(x_α)` (Section 13). -/
theorem theta_eq_zero_off (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hrad : ∀ α ∈ γ.ancestry, 0 < α.radius)
    (hsupp : ∀ α ∈ γ.ancestry,
      tsupport (c.phi n α) ⊆ closedEBall α.center (3.96 * (cRad d * α.radius)))
    {x : Vec d} (hx : x ∉ ⋃ α ∈ γ.ancestry, eBall α.center (4 * (cRad d * α.radius))) :
    c.theta n γ x = 0 := by
  have hA : 1 ≤ cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have hone : ∀ α ∈ γ.ancestry, 1 - c.phi n α x = 1 := by
    intro α hα
    have hR : 0 < cRad d * α.radius := mul_pos (zero_lt_one.trans_le hA) (hrad α hα)
    have hnot : x ∉ closedEBall α.center (3.96 * (cRad d * α.radius)) := by
      intro hxc
      refine hx (mem_iUnion₂.mpr ⟨α, hα, ?_⟩)
      change vecEuclideanNorm (x - α.center) < _
      have : vecEuclideanNorm (x - α.center) ≤ 3.96 * (cRad d * α.radius) := hxc
      linarith only [this, hR]
    have : c.phi n α x = 0 :=
      Function.notMem_support.mp fun h => hnot (hsupp α hα (subset_tsupport _ h))
    rw [this, sub_zero]
  rw [RepairCtx.theta, finprod_mem_congr rfl hone, finprod_mem_one, sub_self]

/-- **(A5)**: the drift `F = θ_γ e'_t` vanishes off `⋃_{α ∈ γ} B_{4 r̂_α}(x_α)`. -/
theorem drift_eq_zero_off (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hrad : ∀ α ∈ γ.ancestry, 0 < α.radius)
    (hsupp : ∀ α ∈ γ.ancestry,
      tsupport (c.phi n α) ⊆ closedEBall α.center (3.96 * (cRad d * α.radius)))
    (W : Set (Vec d)) :
    ∀ᵐ x ∂volumeOn W, x ∉ (⋃ α ∈ γ.ancestry, eBall α.center (4 * (cRad d * α.radius))) →
      c.theta n γ x • c.eNew n x = 0 :=
  Eventually.of_forall fun _ hx => by rw [theta_eq_zero_off c n hrad hsupp hx, zero_smul]

end IsotropicDrift.Construction

end
