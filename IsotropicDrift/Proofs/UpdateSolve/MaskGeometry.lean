/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateSolve.CloseOffMask

/-!
# Holes near the closure of the mask (Section 11)

"A hole meeting `𝒫_n^-` lies in it, and a hole missing it has positive distance from it
(Definition `d.attached`(ii), local finiteness)": near each point of `closure 𝒫_n^-` every hole
that comes close is contained in `𝒫_n^-`.
-/

public section

open MeasureTheory Filter Topology
open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Near a point of `closure Pm`, every set of a locally finite family that comes close to it is
inside `Pm`, if each set meeting `Pm` lies in it and each set missing `Pm` stays away from
`closure Pm`. -/
theorem exists_ball_sets_subset_mask {ι : Type*} {S : ι → Set (Vec d)} {Pm : Set (Vec d)}
    (hlf : LocallyFinite S) (hG1 : ∀ i, ¬ Disjoint (S i) Pm → S i ⊆ Pm)
    (hG3 : ∀ i, Disjoint (S i) Pm → ∀ z ∈ closure Pm, z ∉ closure (S i)) {x : Vec d}
    (hx : x ∈ closure Pm) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, (S i ∩ euclideanBall x r).Nonempty → S i ⊆ Pm := by
  classical
  obtain ⟨N, hN, hfin⟩ := hlf x
  let f : ι → Set (Vec d) := fun i => if Disjoint (S i) Pm then (closure (S i))ᶜ else Set.univ
  have hf : ∀ i, f i ∈ 𝓝 x := fun i => by
    by_cases hi : Disjoint (S i) Pm
    · simp only [f, ite_eq_left hi]
      exact isClosed_closure.isOpen_compl.mem_nhds (hG3 i hi x hx)
    · simp only [f, ite_eq_right hi]
      exact Filter.univ_mem
  have hW : (N ∩ ⋂ i ∈ {i | (S i ∩ N).Nonempty}, f i) ∈ 𝓝 x :=
    Filter.inter_mem hN ((Filter.biInter_mem hfin).mpr fun i _ => hf i)
  obtain ⟨r, hr, hball⟩ := exists_euclideanBall_subset hW
  refine ⟨r, hr, fun i hi => ?_⟩
  by_contra hsub
  have hnd : Disjoint (S i) Pm := by
    by_contra hnd
    exact hsub (hG1 i hnd)
  obtain ⟨y, hyS, hyb⟩ := hi
  obtain ⟨hyN, hyW⟩ := hball hyb
  have hmem := Set.mem_iInter₂.mp hyW i ⟨y, hyS, hyN⟩
  simp only [f, ite_eq_left hnd] at hmem
  exact hmem (subset_closure hyS)

end IsotropicDrift.Construction

end
