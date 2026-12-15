/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.RepairConseq.Isolation
import IsotropicDrift.Proofs.RepairConseq.OldRadii
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RepairConseq.Sizes
import PDEFoundation.Sobolev.Ch4.Lipschitz

/-!
# The cutoff `θ_γ` of an admitted group

The facts about `θ_γ` used to solve the unit-trace problem (Section 13):
`θ_γ` is continuous, `|θ_γ| ≤ 1`, and `θ_γ = 0` off `B̄_{R_rep}(x_γ)` by consequences (c), (d). The repair radius is positive by consequence (b).
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem continuous_distN (p : ConstructionParams d) (H : Set (Label d)) (z : Vec d) :
    Continuous fun x => distN p H x z := by
  have h (F : Set (Vec d × ℝ)) (x y : Vec d) :
      quotientDistBalls F x z ≤ vecEuclideanNorm (x - y) + quotientDistBalls F y z := by
    refine (quotientDistBalls_le_prefix F x y z).trans (add_le_add_left ?_ _)
    rw [vecEuclideanNorm_sub_comm x y]
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact le_rfl
  have hl : EucLip 1 (fun x => distN p H x z) := by
    intro x y
    rw [one_mul, abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add.mpr (h _ x y), ?_⟩
    rw [vecEuclideanNorm_sub_comm x y]
    exact sub_le_iff_le_add.mpr (h _ y x)
  exact hl.continuous zero_le_one

private theorem continuous_phi (c : RepairCtx d) (n : ℕ) (α : CandBall d) :
    Continuous (c.phi n α) := by
  have h := continuous_distN c.p (c.st n).labels α.center
  unfold RepairCtx.phi
  exact continuous_const.min (((continuous_const.sub h).max continuous_const).div_const _)

private theorem phi_mem_Icc (c : RepairCtx d) (n : ℕ) {α : CandBall d} (hα : 0 ≤ α.radius)
    (x : Vec d) : c.phi n α x ∈ Icc (0 : ℝ) 1 := by
  have hA : 0 ≤ cRad d := by
    unfold cRad
    positivity
  refine ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) ?_), min_le_left _ _⟩
  exact mul_nonneg (by norm_num) (mul_nonneg hA hα)

/-- The cutoff of an admitted group (Section 13): the repair radius is positive,
`θ_γ` is continuous with `|θ_γ| ≤ 1`, and it vanishes off `B̄_{R_rep}(x_γ)`. -/
theorem unit_group_cutoff :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ∀ γ ∈ c.admitted n, 0 < γ.radius ∧ Continuous (c.theta n γ) ∧
        (∀ x, |c.theta n γ x| ≤ 1) ∧
        ∀ x, x ∉ closedEBall γ.center γ.radius → c.theta n γ x = 0 := by
  refine forParameters_imp₂ (forParameters_imp₂ admission_mergeInputs repair_sizes
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂))
    (forParameters_imp₂ repair_isolation old_radii
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂)) ?_
  intro p ⟨hinputs, hsizes⟩ ⟨hiso, hold⟩ c hc n hn hH hc5 γ hγ
  obtain ⟨_, _, _, hin⟩ := hinputs c hc n hn hH hc5
  obtain ⟨_, hsizeCand, hsizeGroup⟩ := hsizes c hc n hn hH hc5
  obtain ⟨_, _, _, _, hincl, hcount⟩ := hiso c hc n hn hH hc5
  obtain ⟨_, hsupp⟩ := hold c hc n hn hH hc5
  have hγg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  have hr (m : ℕ) : 0 < p.S.r m := by
    unfold ScaleParameters.r
    positivity
  have hR : 0 < γ.radius :=
    (Real.rpow_pos_of_pos (hr n) _).trans_le
      ((hsizeGroup γ hγg).1.trans (hsizeGroup γ hγg).2.1)
  have hfin : γ.ancestry.Finite := finite_of_encard_le_coe (hcount γ hγg).2
  have hcand (α : CandBall d) (hα : α ∈ γ.ancestry) :
      α ∈ c.candidates (c.activeAfter n) n := (c.group_ancestor hin hγg hα).1
  have hαr (α : CandBall d) (hα : α ∈ γ.ancestry) : 0 ≤ α.radius :=
    (mul_pos (Real.rpow_pos_of_pos (hr n) _) (hr _)).le.trans
      (hsizeCand α (hcand α hα)).1
  have hθ : c.theta n γ = fun x => 1 - ∏ α ∈ hfin.toFinset, (1 - c.phi n α x) := by
    funext x
    rw [RepairCtx.theta, finprod_mem_eq_finite_toFinset_prod _ hfin]
  have hbounds (x : Vec d) : (∏ α ∈ hfin.toFinset, (1 - c.phi n α x)) ∈ Icc (0 : ℝ) 1 := by
    have h (α : CandBall d) (hα : α ∈ hfin.toFinset) : 1 - c.phi n α x ∈ Icc (0 : ℝ) 1 := by
      have hφ := phi_mem_Icc c n (hαr α (hfin.mem_toFinset.mp hα)) x
      exact ⟨sub_nonneg.mpr hφ.2, sub_le_self _ hφ.1⟩
    exact ⟨Finset.prod_nonneg fun α hα => (h α hα).1,
      Finset.prod_le_one₀ (fun α hα => (h α hα).1) fun α hα => (h α hα).2⟩
  refine ⟨hR, ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [hθ]
    exact continuous_const.sub (continuous_finsetProd _ fun α _ =>
      continuous_const.sub (continuous_phi c n α))
  · rw [hθ, abs_le]
    have h := hbounds x
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  · have hzero (α : CandBall d) (hα : α ∈ γ.ancestry) : c.phi n α x = 0 := by
      by_contra hne
      have hxs := (hsupp α (hcand α hα)).2 (subset_tsupport _ hne)
      have hA : 0 ≤ cRad d * α.radius := by
        refine mul_nonneg ?_ (hαr α hα)
        unfold cRad
        positivity
      have hincl' := hincl γ hγg α hα
      refine hx (hincl'.2.1 ?_)
      -- `B̄_{3.96 r̂}(x_α)` lies in the ball of radius `2 L^{-1/4} T`
      have hlt : ∀ y : Vec d, y ∈ closedEBall α.center (3.96 * (cRad d * α.radius)) →
          0 < cRad d * α.radius → y ∈ eBall α.center (4 * (cRad d * α.radius)) :=
        fun y hy hpos => (show vecEuclideanNorm (y - α.center) ≤ _ from hy).trans_lt
          (mul_lt_mul_of_pos_right (by norm_num) hpos)
      have hpos : 0 < cRad d * α.radius := by
        refine mul_pos ?_ ((mul_pos (Real.rpow_pos_of_pos (hr n) _) (hr _)).trans_le
          (hsizeCand α (hcand α hα)).1)
        unfold cRad
        positivity
      exact hincl'.1 (hlt x hxs hpos)
    have hone : Set.EqOn (fun α => 1 - c.phi n α x) 1 γ.ancestry := fun α hα => by
      simp only [hzero α hα, sub_zero, Pi.one_apply]
    rw [RepairCtx.theta, finprod_mem_of_eqOn_one hone, sub_self]

end IsotropicDrift.Construction

end
