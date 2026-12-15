/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.RunObligations.InstallNeighborhood
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import PDEFoundation.Sobolev.Ch4.Lipschitz

/-!
# Continuity, positivity and skew symmetry of the installation factors (Section 13)

`g_γ = (1 - ζ_γ) + ζ_γ u_γ` in the repair ball and `g_γ = 1` outside. If `ζ_γ` vanishes beyond
`1.49 R_rep` and `u_γ` is continuous and positive in the repair ball, then `g_γ` is continuous and
positive, and so is the locally finite product `g_all` (Section 5). Skew primitives give
skew corrections `h^add_γ` and a skew sum.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem continuous_zeta_install (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) :
    Continuous (c.zeta n γ) := by
  have hq : Continuous (fun x => distN c.p (c.st n).labels x γ.center) := by
    unfold distN quotientDist
    generalize ((fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' (c.st n).labels) = F
    have hle (x y : Vec d) : quotientDistBalls F x γ.center ≤
        vecEuclideanNorm (x - y) + quotientDistBalls F y γ.center := by
      apply (quotientDistBalls_le_prefix F x y γ.center).trans
      rw [vecEuclideanNorm_sub_comm x y]
      split_ifs
      · exact add_le_add_left (vecEuclideanNorm_nonneg _) _
      · exact le_rfl
    have hLip : Ch4Infra.EucLip 1 (fun x => quotientDistBalls F x γ.center) := by
      intro x y
      rw [one_mul, abs_le]
      have hxy := hle x y
      have hyx := hle y x
      rw [vecEuclideanNorm_sub_comm y x] at hyx
      constructor <;> linarith only [hxy, hyx]
    exact hLip.continuous zero_le_one
  unfold RepairCtx.zeta
  exact continuous_const.min (((continuous_const.sub hq).max continuous_const).div_const _)

private theorem isOpen_repairBall (γ : GroupBall d) : IsOpen (repairBall γ) :=
  (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).isOpen_preimage _
    isOpen_Iio

namespace RepairCtx

variable (c : RepairCtx d) (n : ℕ)

private theorem continuous_gGroup (γ : GroupBall d) (hr : 0 < γ.radius) {w : InstallWitness d}
    (hzero : ∀ x, 1.49 * γ.radius < vecEuclideanNorm (x - γ.center) → c.zeta n γ x = 0)
    (hu : ContinuousOn w.u (repairBall γ)) : Continuous (c.gGroup n γ w) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ repairBall γ
  · have hmem := (isOpen_repairBall γ).mem_nhds hx
    have h : ContinuousAt (fun y => 1 + c.zeta n γ y * (w.u y - 1)) x :=
      continuousAt_const.add ((continuous_zeta_install c n γ).continuousAt.mul
        ((hu.continuousAt hmem).sub continuousAt_const))
    refine h.congr (Filter.eventually_of_mem hmem fun y hy => ?_)
    simp only [RepairCtx.gGroup, ite_eq_left hy]
  · have ho : IsOpen {y : Vec d | 1.49 * γ.radius < vecEuclideanNorm (y - γ.center)} :=
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).isOpen_preimage _
        isOpen_Ioi
    have hxfar : 1.49 * γ.radius < vecEuclideanNorm (x - γ.center) := by
      change ¬ vecEuclideanNorm (x - γ.center) < 2 * γ.radius at hx
      linarith only [not_lt.mp hx, hr]
    refine (continuousAt_const (y := (1 : ℝ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hxfar) fun y hy => ?_)
    unfold RepairCtx.gGroup
    split_ifs
    · rw [hzero y hy, zero_mul, add_zero]
    · rfl

private theorem gGroup_pos (γ : GroupBall d) (hr : 0 < γ.radius) {w : InstallWitness d}
    (hu : ∀ x ∈ repairBall γ, 0 < w.u x) (x : Vec d) : 0 < c.gGroup n γ w x := by
  unfold RepairCtx.gGroup
  split_ifs with hx
  · have h0 : 0 ≤ c.zeta n γ x := by
      unfold RepairCtx.zeta
      exact le_min zero_le_one (div_nonneg (le_max_right _ _) (by positivity))
    have h1 : c.zeta n γ x ≤ 1 := min_le_left _ _
    have hux := hu x hx
    rcases h1.lt_or_eq with h | h
    · have := mul_nonneg h0 hux.le
      nlinarith only [this, h]
    · rw [h]
      linarith only [hux]
  · exact one_pos

/-- Near every point `g_all` is a single factor `g_γ` or `1`. -/
private theorem exists_gAll_local (hd : 0 < d) (w : GroupBall d → InstallWitness d) (x : Vec d) :
    ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
      ((∃ γ ∈ c.admitted n, ∀ y ∈ V, c.gAll n w y = c.gGroup n γ (w γ) y) ∨
        ∀ y ∈ V, c.gAll n w y = 1) := by
  classical
  obtain ⟨V, hV, hxV, hs⟩ := c.exists_install_neighborhood n hd x
  refine ⟨V, hV, hxV, ?_⟩
  have hone (γ : GroupBall d) (y : Vec d) (hy : y ∉ repairBall γ) :
      c.gGroup n γ (w γ) y = 1 := by
    simp only [RepairCtx.gGroup, ite_eq_right hy]
  by_cases h : ∃ γ ∈ c.admitted n, (V ∩ repairBall γ).Nonempty
  · obtain ⟨γ, hγ, hne⟩ := h
    refine Or.inl ⟨γ, hγ, fun y hy => ?_⟩
    have hsingle : (↑({γ} : Finset (GroupBall d)) : Set (GroupBall d)) ⊆ c.admitted n := by
      simpa only [Finset.coe_singleton, singleton_subset_iff] using hγ
    unfold RepairCtx.gAll
    rw [finprod_mem_eq_prod_of_subset _ (t := {γ}) ?_ hsingle, Finset.prod_singleton]
    intro γ' h'
    apply Finset.mem_singleton.mpr
    have hy' : y ∈ repairBall γ' := by
      by_contra hc
      exact h'.2 (hone γ' y hc)
    exact hs ⟨h'.1, y, hy, hy'⟩ ⟨hγ, hne⟩
  · refine Or.inr fun y hy => ?_
    exact finprod_mem_eq_one_of_forall_eq_one fun γ hγ =>
      hone γ y fun hy' => h ⟨γ, hγ, y, hy, hy'⟩

/-- `g_all` is continuous and positive (Section 5). -/
theorem continuous_pos_gAll (hd : 0 < d) (w : GroupBall d → InstallWitness d)
    (hzero : ∀ γ ∈ c.admitted n, ∀ x,
      1.49 * γ.radius < vecEuclideanNorm (x - γ.center) → c.zeta n γ x = 0)
    (hu : ∀ γ ∈ c.admitted n, ContinuousOn (w γ).u (repairBall γ))
    (hpos : ∀ γ ∈ c.admitted n, ∀ x ∈ repairBall γ, 0 < (w γ).u x) :
    Continuous (c.gAll n w) ∧ ∀ x, 0 < c.gAll n w x := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_, fun x => ?_⟩
  · obtain ⟨V, hV, hxV, ⟨γ, hγ, h⟩ | h⟩ := c.exists_gAll_local n hd w x
    · refine (c.continuous_gGroup n γ (c.install_radius_pos n hd hγ) (hzero γ hγ)
        (hu γ hγ)).continuousAt.congr (Filter.eventually_of_mem (hV.mem_nhds hxV) ?_)
      exact fun y hy => (h y hy).symm
    · refine (continuousAt_const (y := (1 : ℝ))).congr
        (Filter.eventually_of_mem (hV.mem_nhds hxV) ?_)
      exact fun y hy => (h y hy).symm
  · obtain ⟨V, -, hxV, ⟨γ, hγ, h⟩ | h⟩ := c.exists_gAll_local n hd w x
    · rw [h x hxV]
      exact c.gGroup_pos n γ (c.install_radius_pos n hd hγ) (hpos γ hγ) x
    · rw [h x hxV]
      exact one_pos

/-- A primitive which is skew on the ball of radius `1.50 R_rep` gives a skew correction
`h^add_γ` everywhere (Section 13). -/
theorem isSkew_haddGroup (kit : Kit d) (γ : GroupBall d) (w : InstallWitness d)
    (h : ∀ x ∈ eBall γ.center (1.50 * γ.radius), IsSkew (c.pGroup kit n γ w x)) (x : Vec d) :
    IsSkew (c.haddGroup kit n γ w x) := by
  unfold RepairCtx.haddGroup
  split_ifs with hx
  · change (c.zeta n γ x • c.pGroup kit n γ w x).transpose =
      -(c.zeta n γ x • c.pGroup kit n γ w x)
    rw [Matrix.transpose_smul, show (c.pGroup kit n γ w x).transpose =
      -c.pGroup kit n γ w x from h x hx, smul_neg]
  · exact Matrix.transpose_zero.trans neg_zero.symm

/-- The sum `h^add_all` of skew corrections is skew. -/
theorem isSkew_hAddAll (kit : Kit d) (w : GroupBall d → InstallWitness d) {x : Vec d}
    (h : ∀ γ ∈ c.admitted n, IsSkew (c.haddGroup kit n γ (w γ) x)) :
    IsSkew (c.hAddAll kit n w x) := by
  unfold RepairCtx.hAddAll
  refine finsum_mem_induction (fun M : Mat d => IsSkew M)
    (Matrix.transpose_zero.trans neg_zero.symm) (fun A B hA hB => ?_) h
  change (A + B).transpose = -(A + B)
  rw [Matrix.transpose_add, show A.transpose = -A from hA, show B.transpose = -B from hB, neg_add]

end RepairCtx

end IsotropicDrift.Construction

end
