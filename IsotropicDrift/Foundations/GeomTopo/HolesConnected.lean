/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import IsotropicDrift.Foundations.GeomTopo.CapEuclid

/-! # A closed ball minus balls with disjoint closures is connected (Section 9)

"… the balls `O_β` of the large labels have disjoint closures. Hence `S ≔ B̄_{1+ℓ/2} ∖ ⋃_β O_β` is
path connected: in the segment between two points of `S`, replace each subsegment inside some
`O_β` by a path in the spherical cap `∂O_β ∩ B̄_{1+ℓ/2}`, which is connected and lies in `S`."

`isPreconnected_diff_of_isPreconnected_inter` is the topological step: removing an open set `O` from
a preconnected `A` keeps it preconnected if the trace on `A \ O` of the boundary of `O` is
preconnected. `isPreconnected_closedBall_diff_balls` removes finitely many round open balls with
disjoint closed balls from `B̄_ρ(0)`, using the cap lemma (`d ≥ 3`) at each step.

Only connectedness of `S` is used downstream (the overlap graph of balls covering `S`,
`euclid_cover_graph_connected`), so path connectedness is not proved.
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations

section Abstract

variable {X : Type*} [TopologicalSpace X]

private theorem diff_preconnected_aux {A O Γ U V : Set X} (hA : IsPreconnected A) (hO : IsOpen O)
    (hU : IsOpen U) (hV : IsOpen V) (hΓ : closure O ∩ (A \ O) ⊆ Γ) (hΓV : Γ ∩ V = ∅)
    (hsub : A \ O ⊆ U ∪ V) (hdisj : (A \ O) ∩ (U ∩ V) = ∅) (hAU : ((A \ O) ∩ U).Nonempty)
    (hAV : ((A \ O) ∩ V).Nonempty) : False := by
  have hU' : IsOpen (U ∪ O) := hU.union hO
  have hV' : IsOpen (V \ closure O) := hV.sdiff isClosed_closure
  have hcov : A ⊆ (U ∪ O) ∪ (V \ closure O) := by
    intro a ha
    by_cases haO : a ∈ O
    · exact Or.inl (Or.inr haO)
    rcases hsub ⟨ha, haO⟩ with haU | haV
    · exact Or.inl (Or.inl haU)
    · refine Or.inr ⟨haV, fun hcl => ?_⟩
      have : a ∈ Γ := hΓ ⟨hcl, ha, haO⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hΓV) a ⟨this, haV⟩
  obtain ⟨a, haA, ha1, ha2⟩ := hA _ _ hU' hV' hcov
    (by obtain ⟨x, hx, hxU⟩ := hAU; exact ⟨x, hx.1, Or.inl hxU⟩)
    (by
      obtain ⟨x, hx, hxV⟩ := hAV
      refine ⟨x, hx.1, hxV, fun hcl => ?_⟩
      have : x ∈ Γ := hΓ ⟨hcl, hx⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hΓV) x ⟨this, hxV⟩)
  have haO : a ∉ O := fun h => ha2.2 (subset_closure h)
  rcases ha1 with haU | haO'
  · exact (Set.eq_empty_iff_forall_notMem.mp hdisj) a ⟨⟨haA, haO⟩, haU, ha2.1⟩
  · exact haO haO'

/-- Removing an open set `O` from a preconnected `A` keeps it preconnected when the trace of
`closure O` on `A \ O` lies in a preconnected subset `Γ` of `A \ O`. -/
theorem isPreconnected_diff_of_isPreconnected_inter {A O Γ : Set X} (hA : IsPreconnected A)
    (hO : IsOpen O) (hΓ : IsPreconnected Γ) (hΓsub : Γ ⊆ A \ O)
    (hcl : closure O ∩ (A \ O) ⊆ Γ) : IsPreconnected (A \ O) := by
  intro U V hU hV hsub hAU hAV
  by_contra hne
  have hdisj : (A \ O) ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  -- `Γ` lies in `U` or in `V`
  by_cases hΓV : Γ ∩ V = ∅
  · exact diff_preconnected_aux hA hO hU hV hcl hΓV hsub hdisj hAU hAV
  · by_cases hΓU : Γ ∩ U = ∅
    · refine diff_preconnected_aux (U := V) (V := U) hA hO hV hU hcl hΓU
        (by rwa [Set.union_comm]) ?_ hAV hAU
      rw [Set.inter_comm V U]; exact hdisj
    · obtain ⟨g, hgΓ, hgU, hgV⟩ := hΓ U V hU hV (hΓsub.trans hsub)
        (Set.nonempty_iff_ne_empty.mpr hΓU) (Set.nonempty_iff_ne_empty.mpr hΓV)
      exact (Set.eq_empty_iff_forall_notMem.mp hdisj) g ⟨hΓsub hgΓ, hgU, hgV⟩

end Abstract

variable {d : ℕ} {ι : Type*}

/-- **Section 9.** For `d ≥ 3`, a closed ball minus finitely many round open balls whose closed
balls are pairwise disjoint is preconnected. -/
theorem isPreconnected_closedBall_diff_balls (hd : 3 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ι → Vec d)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hdisj : Pairwise fun i j =>
      Disjoint (euclideanClosedBall (x i) (w i)) (euclideanClosedBall (x j) (w j)))
    (T : Finset ι) :
    IsPreconnected (euclideanClosedBall (0 : Vec d) ρ \ ⋃ i ∈ T, euclideanBall (x i) (w i)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa using (convex_euclideanClosedBall (0 : Vec d) ρ).isPreconnected
  | insert j T hj ih =>
    have heq : euclideanClosedBall (0 : Vec d) ρ \ ⋃ i ∈ insert j T, euclideanBall (x i) (w i) =
        (euclideanClosedBall (0 : Vec d) ρ \ ⋃ i ∈ T, euclideanBall (x i) (w i)) \
          euclideanBall (x j) (w j) := by
      ext z
      simp only [Finset.mem_insert, Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and,
        or_imp, forall_and, forall_eq]
      tauto
    rw [heq]
    have hsph : ∀ z, z ∈ euclideanSphere (x j) (w j) ↔ euclideanSqDist z (x j) = w j ^ 2 :=
      fun z => Iff.rfl
    have hball : ∀ z, z ∈ euclideanBall (x j) (w j) ↔ euclideanSqDist z (x j) < w j ^ 2 :=
      fun z => Iff.rfl
    have hcb : ∀ z, z ∈ euclideanClosedBall (x j) (w j) ↔ euclideanSqDist z (x j) ≤ w j ^ 2 :=
      fun z => Iff.rfl
    refine isPreconnected_diff_of_isPreconnected_inter ih (isOpen_euclideanBall _ _)
      (isPreconnected_euclideanSphere_inter_closedBall hd (x j) (hw j) hρ) ?_ ?_
    · rintro z ⟨hzs, hzB⟩
      refine ⟨⟨hzB, ?_⟩, ?_⟩
      · simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro k hk hzk
        have hkj : k ≠ j := fun h => hj (h ▸ hk)
        have hzj : z ∈ euclideanClosedBall (x j) (w j) := by
          rw [hcb]; exact ((hsph z).mp hzs).le
        exact Set.disjoint_left.mp (hdisj hkj) (euclideanBall_subset_euclideanClosedBall _ _ hzk)
          hzj
      · rw [hball]; rw [(hsph z).mp hzs]; exact lt_irrefl _
    · rintro z ⟨hzcl, hzA, hzO⟩
      have hzc : z ∈ euclideanClosedBall (x j) (w j) :=
        closure_minimal (euclideanBall_subset_euclideanClosedBall _ _)
          (isClosed_euclideanClosedBall _ _) hzcl
      refine ⟨?_, hzA.1⟩
      rw [hsph]
      rw [hcb] at hzc
      rw [hball] at hzO
      exact le_antisymm hzc (not_lt.mp hzO)

end IsotropicDrift.Foundations
