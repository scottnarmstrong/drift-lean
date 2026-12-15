/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.AssembleCurrent
import IsotropicDrift.Foundations.SweepCore.LocalResponse
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# The componentwise sweep is the global sweep

The printed sweep of Section 8 sums over all balls of a generation.
The sweep assembled component by component agrees with it: every sweep
ball lies in one component of the sweep set, and the corrections of the
other components vanish there. The global form involves no choice of
components, which is convenient for the Borel statement of Section 8.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ}

private theorem sweepBall_eq_round (hd : 0 < d) (β : Label d) (hb : 0 < β.radius) :
    β.radius < sweepRadius n β ∧
      sweepBall n β = euclideanBall β.center (sweepRadius n β) := by
  obtain ⟨hμ, _, hgap⟩ := sweepBall_gap (n := n) hd β hb
  have hR : β.radius < sweepRadius n β :=
    sub_pos.mp ((div_pos (mul_pos hμ hb) (by norm_num : (0 : ℝ) < 4)).trans_le hgap)
  exact ⟨hR, (sweepBall_eq_eBall_sweepRadius n β).trans
    (GoodLambda.eBall_eq_roundBall _ (hb.trans hR))⟩

private theorem sweepIterate_current_eq_zero_off (hd : 0 < d) {Us : Set (Label d)}
    {VA D : Set (Vec d)} (hb : ∀ β ∈ Us, 0 < β.radius) (J : Vec d → Vec d) (k : ℕ)
    {x : Vec d} (hx : x ∉ D) : (sweepIterate n Us VA D J k).1 x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (sweepIterate n Us VA D J k).1 x + sweepStageCurrent n (8 + (k + 1)) Us VA D
      (fun x => J x - (sweepIterate n Us VA D J k).1 x) x = 0
    rw [ih, zero_add]
    unfold sweepStageCurrent
    refine finsum_eq_zero_of_forall_eq_zero fun β => ?_
    have hU : x ∉ euclideanBall β.1.center (sweepRadius n β.1) := by
      intro h
      apply hx
      apply β.2.2.2.2
      rw [(sweepBall_eq_round hd β.1 (hb _ β.2.1)).2]
      exact h
    unfold sweepLabelCurrent sweepBallCurrent
    exact indicator_of_notMem hU _

/-- The componentwise assembled current and potential are the ones of the
single global sweep of Section 8. -/
theorem sweepAssembled_eq_global (hd : 0 < d) {Us : Set (Label d)}
    (hU : IsHierarchy (n + 1) Us) {VA : Set (Vec d)} (hBound : Bornology.IsBounded VA)
    (J : Vec d → Vec d) :
    ((sweepAssembled n Us VA J).1 =ᵐ[volume] (sweepIterate n Us VA univ J (n - 7)).1) ∧
      (sweepAssembled n Us VA J).2 = (sweepIterate n Us VA univ J (n - 7)).2 := by
  classical
  have hb : ∀ β ∈ Us, 0 < β.radius := fun β hβ => (hU.1 β hβ).1
  let W := sweepSet n Us VA
  let I := ↥(components W)
  let : Fintype I := (finite_components_sweep hd hU hBound).fintype
  obtain ⟨_, _, hdis, _⟩ := sweep_components_cover (isOpen_sweepSet (n := n) Us VA)
  let H (D : I) (k : ℕ) := (sweepIterate n Us VA D.1 J k).1
  let Q (D : I) (k : ℕ) := (sweepIterate n Us VA D.1 J k).2
  have key (k : ℕ) :
      ((sweepIterate n Us VA univ J k).1 =ᵐ[volume] fun x => ∑ D : I, H D k x) ∧
        (sweepIterate n Us VA univ J k).2 = fun x => ∑ D : I, Q D k x := by
    induction k with
    | zero =>
      refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
      · change (0 : Vec d) = ∑ D : I, (0 : Vec d)
        rw [Finset.sum_const_zero]
      · funext x
        change (0 : Mat d) = ∑ D : I, (0 : Mat d)
        rw [Finset.sum_const_zero]
    | succ k ih =>
      let j := 8 + (k + 1)
      let G := fun x => J x - (sweepIterate n Us VA univ J k).1 x
      let F (D : I) := fun x => J x - H D k x
      let S := sweepStageLabels n j Us VA univ
      have hS : S.Finite :=
        (finite_sweep_labels hU hBound).subset (fun _ h => ⟨h.1, h.2.2.1⟩)
      have hSD (D : I) : (sweepStageLabels n j Us VA D.1).Finite :=
        hS.subset (fun _ h => ⟨h.1, h.2.1, h.2.2.1, subset_univ _⟩)
      have hcomp (β : Label d) (hβ : β ∈ S) : ∃ D : I, sweepBall n β ⊆ D.1 := by
        have hr := sweepBall_eq_round (n := n) hd β (hb β hβ.1)
        have hc : β.center ∈ sweepBall n β := by
          rw [hr.2]
          exact center_mem_euclideanBall _ ((hb β hβ.1).trans hr.1)
        have hcon : IsPreconnected (sweepBall n β) := by
          rw [hr.2]
          exact (convex_euclideanBall _ _).isPreconnected
        have hW : sweepBall n β ⊆ W := fun y hy =>
          mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ.1, mem_iUnion.mpr ⟨hβ.2.2.1, hy⟩⟩⟩
        exact ⟨⟨connectedComponentIn W β.center, β.center, hW hc, rfl⟩,
          hcon.subset_connectedComponentIn hc hW⟩
      have huniq (β : Label d) (hβ : β ∈ S) (D E : I) (hD : sweepBall n β ⊆ D.1)
          (hE : sweepBall n β ⊆ E.1) : D = E := by
        have hr := sweepBall_eq_round (n := n) hd β (hb β hβ.1)
        have hc : β.center ∈ sweepBall n β := by
          rw [hr.2]
          exact center_mem_euclideanBall _ ((hb β hβ.1).trans hr.1)
        by_contra hne
        exact Set.disjoint_left.mp (hdis hne) (hD hc) (hE hc)
      choose Dof hDof using fun β : S => hcomp β.1 β.2
      have hlab (β : S) :
          (sweepLabelCurrent n β.1 (higherUnion (nominalList Us) j) G =ᵐ[volume]
              sweepLabelCurrent n β.1 (higherUnion (nominalList Us) j) (F (Dof β))) ∧
            sweepLabelPotential n β.1 (higherUnion (nominalList Us) j) G =
              sweepLabelPotential n β.1 (higherUnion (nominalList Us) j) (F (Dof β)) := by
        have hr := sweepBall_eq_round (n := n) hd β.1 (hb _ β.2.1)
        apply sweepLabel_congr β.1 (hb _ β.2.1) hr.1 rfl
        have hm : MeasurableSet (euclideanBall β.1.center (sweepRadius n β.1)) :=
          measurableSet_euclideanBall _ _
        filter_upwards [ae_restrict_of_ae ih.1, ae_restrict_mem hm] with x hx hxm
        have hxD : x ∈ (Dof β).1 := hDof β (hr.2.symm ▸ hxm)
        change J x - (sweepIterate n Us VA univ J k).1 x = J x - H (Dof β) k x
        rw [hx]
        congr 1
        refine Finset.sum_eq_single (Dof β) (fun E _ hE => ?_)
          (fun h => absurd (Finset.mem_univ _) h)
        exact sweepIterate_current_eq_zero_off hd hb J k
          (fun h => Set.disjoint_left.mp (hdis hE) h hxD)
      -- the stage sum splits over the components
      have split {M : Type} [AddCommMonoid M] (g : Label d → I → M) (g' : S → M)
          (hg : ∀ β : S, g' β = g β.1 (Dof β)) :
          (∑ᶠ β : S, g' β) =
            ∑ D : I, ∑ᶠ β : sweepStageLabels n j Us VA D.1, g β.1 D := by
        let : Fintype S := hS.fintype
        rw [finsum_eq_sum_of_fintype]
        have hfib : (∑ β : S, g' β) =
            ∑ D : I, ∑ β ∈ Finset.univ.filter (fun β : S => Dof β = D), g β.1 D := by
          rw [← Finset.sum_fiberwise (Finset.univ : Finset S) Dof g']
          refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun β hβ => ?_
          rw [hg β, (Finset.mem_filter.mp hβ).2]
        rw [hfib]
        refine Finset.sum_congr rfl fun D _ => ?_
        let : Fintype (sweepStageLabels n j Us VA D.1) := (hSD D).fintype
        rw [finsum_eq_sum_of_fintype]
        refine Finset.sum_bij (fun (β : S) hβ =>
          (⟨β.1, β.2.1, β.2.2.1, β.2.2.2.1,
            (Finset.mem_filter.mp hβ).2 ▸ hDof β⟩ : sweepStageLabels n j Us VA D.1))
          (fun _ _ => Finset.mem_univ _) (fun β _ γ _ h => ?_) (fun γ _ => ?_) (fun _ _ => rfl)
        · exact Subtype.ext
            (congrArg (fun t : sweepStageLabels n j Us VA D.1 => t.1) h)
        · let β : S := ⟨γ.1, γ.2.1, γ.2.2.1, γ.2.2.2.1, subset_univ _⟩
          have h : Dof β = D := huniq β.1 β.2 _ _ (hDof β) γ.2.2.2.2
          exact ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      constructor
      · have hae : ∀ᵐ x ∂volume, ∀ β : S,
            sweepLabelCurrent n β.1 (higherUnion (nominalList Us) j) G x =
              sweepLabelCurrent n β.1 (higherUnion (nominalList Us) j) (F (Dof β)) x := by
          let : Fintype S := hS.fintype
          exact ae_all_iff.mpr fun β => (hlab β).1
        filter_upwards [ih.1, hae] with x hx hx'
        change (sweepIterate n Us VA univ J k).1 x + sweepStageCurrent n j Us VA univ G x =
          ∑ D : I, (H D k x + sweepStageCurrent n j Us VA D.1 (F D) x)
        rw [Finset.sum_add_distrib, hx]
        congr 1
        exact split (fun β D => sweepLabelCurrent n β (higherUnion (nominalList Us) j) (F D) x)
          _ hx'
      · funext x
        change (sweepIterate n Us VA univ J k).2 x + sweepStagePotential n j Us VA univ G x =
          ∑ D : I, (Q D k x + sweepStagePotential n j Us VA D.1 (F D) x)
        rw [Finset.sum_add_distrib, congrFun ih.2 x]
        congr 1
        exact split (fun β D => sweepLabelPotential n β (higherUnion (nominalList Us) j) (F D) x)
          _ (fun β => congrFun (hlab β).2 x)
  constructor
  · filter_upwards [(key (n - 7)).1] with x hx
    rw [hx]
    exact finsum_eq_sum_of_fintype _
  · rw [(key (n - 7)).2]
    funext x
    exact finsum_eq_sum_of_fintype _

end IsotropicDrift.Foundations.SweepCore

end
