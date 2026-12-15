/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Proofs.Holes.OldComponentInHole
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Holes.HoleRoots

/-!
# Components of the old obstacle inside a hole (Section 11)

A component `i` of `𝒦_n` whose root ball lies in the hole `D` has `B̄_{1.7 b_i}(p_i) ⊆ D`
(Definition `d.bigobstacle`, Section 7; used at Section 11).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem isRootBall_of_mem_oldRoots' {p : ConstructionParams d} {st : State d}
    {B : LBall d} (hi : B.toLabel ∈ oldRoots p st) :
    IsRootBall (obstacleBalls 2.50 (nominalList st.labels)) B := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hy⟩
  obtain ⟨B', h⟩ := mem_iUnion.mp hy
  obtain ⟨hB', hy'⟩ := mem_iUnion.mp h
  have hmem : B'.toLabel ∈ oldBalls p st.labels := ⟨B', hB'.1, rfl⟩
  exact Set.disjoint_left.mp (hi.2 B'.toLabel hmem hB'.2) hx hy'

/-- The root ball of a component of `𝒦_n` that lies in a hole `D` has its `1.7`-dilate in `D`
(Section 7, Section 11). -/
theorem oldRoot_closedBall_subset_hole (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels → ∀ D ∈ holeSet st.labels,
      ∀ i ∈ oldRoots (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) st,
        eBall i.center i.radius ⊆ D.carrier → closedEBall i.center (1.7 * i.radius) ⊆ D.carrier := by
  apply ForHierarchyScales.mono ((old_component_in_hole hd).and (oldRoots_clearHyp hd))
  intro K α T ⟨hold, hclear⟩ E η Λ n st hH D hD i hi hiD
  obtain ⟨B, hB, rfl⟩ := hi.1
  have hroot := isRootBall_of_mem_oldRoots' hi
  have hr : 0 < B.radius := (hclear E η Λ n st hH _ hi).1
  let Bs := obstacleBalls 2.50 (nominalList st.labels)
  let W := ballsUnion Bs
  have hBW : B.ball ⊆ W := fun x hx => mem_ballsUnion_iff.mpr ⟨B, hB, hx⟩
  have hcW : B.center ∈ W := hBW (eBall_center_mem hr)
  have hball : B.ball ⊆ connectedComponentIn W B.center :=
    (eBall_preconnected B.center B.radius).subset_connectedComponentIn (eBall_center_mem hr) hBW
  let Eh : Hole d := ⟨connectedComponentIn W B.center, B.center, B.radius⟩
  have hEh : Eh ∈ oldComponents st.labels :=
    ⟨⟨B.center, hcW, rfl⟩, B, ⟨hB, hroot, hball⟩, rfl, rfl⟩
  obtain ⟨⟨D', ⟨hD'mem, hED'⟩, _⟩, _, hthird⟩ := hold n st.labels hH Eh hEh
  have hcD : B.center ∈ D.carrier := hiD (eBall_center_mem hr)
  have hcD' : B.center ∈ D'.carrier := hED' (mem_connectedComponentIn hcW)
  have hDD' : D.carrier = D'.carrier :=
    (component_eq_at hD.1 hcD).symm.trans (component_eq_at hD'mem.1 hcD')
  have hsub : Eh.carrier ⊆ D.carrier := hDD' ▸ hED'
  exact (hthird D hD hsub).1

/-- A hole is open. -/
theorem hole_isOpen {H : Set (Label d)} {D : Hole d} (hD : D ∈ holeSet H) : IsOpen D.carrier := by
  obtain ⟨x, _, hx⟩ := hD.1
  rw [← hx]
  refine IsOpen.connectedComponentIn ?_
  exact isOpen_biUnion fun B _ => eBall_isOpen B.center B.radius

/-- Only finitely many lattice points `z` have `x ∈ B_r(z)`. -/
theorem finite_lattice_near (x : Vec d) (r : ℝ) :
    {z : Fin d → ℤ | vecEuclideanNorm (x - latticePoint z) < r}.Finite := by
  refine (Set.Finite.pi (t := fun i : Fin d => (Finset.Icc ⌊x i - r⌋ ⌈x i + r⌉ : Set ℤ))
    (fun i => Finset.finite_toSet _)).subset ?_
  intro z hz i _
  have h := (abs_apply_le_vecEuclideanNorm (x - latticePoint z) i).trans_lt hz
  have h' : |x i - (z i : ℝ)| < r := h
  rw [abs_lt] at h'
  simp only [Finset.coe_Icc, Set.mem_Icc]
  constructor
  · have h1 := Int.floor_le (x i - r)
    have : ((⌊x i - r⌋ : ℤ) : ℝ) ≤ (z i : ℝ) := by linarith only [h1, h'.2]
    exact_mod_cast this
  · have h1 := Int.le_ceil (x i + r)
    have : (z i : ℝ) ≤ ((⌈x i + r⌉ : ℤ) : ℝ) := by linarith only [h1, h'.1]
    exact_mod_cast this

/-- A hole whose root centre is in the support of `η_z` lies in `B_{2S}(z)` (Section 11). -/
theorem hole_subset_trial_ball (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels → ∀ (ν : ℕ) (D : Hole d), D ∈ holeSet st.labels →
      ∀ z : Fin d → ℤ,
        etaPart st (substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1)) z
          D.rootCenter ≠ 0 →
        D.carrier ⊆ eBall (latticePoint z)
          (2 * substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1)) := by
  apply ForHierarchyScales.mono ((update_partition_scale_margins hd).and
    ((etaPart_tsupport_subset hd).and (hole_roots hd)))
  intro K α T ⟨hscale, hsupp, hroots⟩ E η Λ n st hH ν D hD z hz
  obtain ⟨hs, hr, hcap, _⟩ := hscale E η Λ n st hH ν
  obtain ⟨_, hR, _, hDsub⟩ := hroots n st.labels hH D hD
  have hxD : D.rootCenter ∈ eBall (latticePoint z)
      (1.02 * substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1)) :=
    hsupp n st _ hH hr hcap z (subset_tsupport _ hz)
  intro x hx
  have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hDsub hx
  have h2 : vecEuclideanNorm (D.rootCenter - latticePoint z) <
      1.02 * substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1) := hxD
  have h3 := euclidean_dist_triangle x D.rootCenter (latticePoint z)
  have hRpos : 0 ≤ D.rootRadius := by
    have := (vecEuclideanNorm_nonneg (x - D.rootCenter)).trans_lt h1
    nlinarith only [this]
  show vecEuclideanNorm (x - latticePoint z) < 2 * _
  linarith only [h1, h2, h3, hR, hr, hs]

end IsotropicDrift.Construction

end
