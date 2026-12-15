/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateResidual.Geometry
public import IsotropicDrift.Construction.KitClearing

/-!
# On a hole, `Σ_{i ∈ I_z, B_i ⊆ D} (λ_i 𝐪_z + 𝐰_{zi}) = 𝐪_z - 𝒥𝐪_z` (Section 11)

By `e.upd.pou` (`Π + Σ_{i ∈ I_z} λ_i = 1` near `z`), and because the cutoff `λ_i` and the lift
`𝐰_{zi}` of a component not inside `D` vanish on `D` (the component lies in another hole, and
holes are disjoint).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A root whose ball is not inside `D` has its `1.62 b` ball disjoint from `D`. -/
theorem root_ball_disjoint_of_notin {p : ConstructionParams d} {n : ℕ} {st : State d}
    (hG : UpdResGeom p n st) {D : Hole d} (hD : D ∈ holes p st.labels) {i : Label d}
    (hi : i ∈ oldRoots p st) (hnot : ¬ eBall i.center i.radius ⊆ D.carrier) {x : Vec d}
    (hx : x ∈ D.carrier) : x ∉ eBall i.center (1.62 * i.radius) := by
  intro hxi
  obtain ⟨hr, ⟨D', hD', hsub⟩, -⟩ := hG.root i hi
  have hx' : x ∈ D'.carrier := hsub (by
    change vecEuclideanNorm (x - i.center) ≤ _
    exact (show vecEuclideanNorm (x - i.center) < 1.62 * i.radius from hxi).le.trans
      (by linarith only [hr]))
  by_cases hDD : D = D'
  · subst hDD
    refine hnot fun y hy => hsub ?_
    change vecEuclideanNorm (y - i.center) ≤ _
    exact (show vecEuclideanNorm (y - i.center) < i.radius from hy).le.trans
      (by linarith only [hr])
  · exact Set.disjoint_left.mp (hG.disjoint D hD D' hD' hDD) hx hx'

/-- The cutoff of a root outside `D` vanishes on `D`. -/
theorem lamAnn_eq_zero_of_notin {p : ConstructionParams d} {n : ℕ} {st : State d}
    (hG : UpdResGeom p n st) {D : Hole d} (hD : D ∈ holes p st.labels) {i : Label d}
    (hi : i ∈ oldRoots p st) (hnot : ¬ eBall i.center i.radius ⊆ D.carrier) {x : Vec d}
    (hx : x ∈ D.carrier) : lamAnn p st i x = 0 := by
  have hout := root_ball_disjoint_of_notin hG hD hi hnot hx
  have hnt : x ∉ tsupport (annularRamp p st i) := fun h =>
    hout (by
      have h1 := (hG.root i hi).2.2 h
      change vecEuclideanNorm (x - i.center) < 1.62 * i.radius
      have h2 : vecEuclideanNorm (x - i.center) < 1.39 * i.radius := h1
      linarith only [h2, (hG.root i hi).1])
  rw [lamAnn, image_eq_zero_of_notMem_tsupport hnt, zero_mul]

/-- **`q_z - 𝒥q_z` on a hole** (Section 11): the sum over the components inside `D`. -/
theorem shell_sum_eq {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ}
    {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ} {D : Hole d}
    (hG : UpdResGeom p n st) (hD : D ∈ holes p st.labels)
    (hfin : ∀ z : Fin d → ℤ, (annInHole p st (substepScale p n (ν + 1)) z D).Finite)
    (z : Fin d → ℤ) (x : Vec d) (hx : x ∈ D.carrier)
    (hx11 : x ∈ eBall (latticePoint z) (1.1 * substepScale p n (ν + 1)))
    (hw : ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      x ∉ clearAplus i.center i.radius → liftZI p kit dat n σ Pm st ω ν z i x = 0) :
    ∑ i ∈ (hfin z).toFinset, (lamAnn p st i x • trialQ p dat n σ Pm st ω ν z x +
          liftZI p kit dat n σ Pm st ω ν z i x) =
      trialQ p dat n σ Pm st ω ν z x - jQ p kit dat n σ Pm st ω ν z x := by
  classical
  set S := substepScale p n (ν + 1) with hS
  have hIfin := hG.index_finite S z
  have hsub : (hfin z).toFinset ⊆ hIfin.toFinset := fun i hi =>
    hIfin.mem_toFinset.mpr (hfin z |>.mem_toFinset.mp hi).1
  have hzero : ∀ i ∈ hIfin.toFinset, i ∉ (hfin z).toFinset →
      lamAnn p st i x • trialQ p dat n σ Pm st ω ν z x +
        liftZI p kit dat n σ Pm st ω ν z i x = 0 := by
    intro i hi hni
    have hiI := hIfin.mem_toFinset.mp hi
    have hnot : ¬ eBall i.center i.radius ⊆ D.carrier := fun hsb =>
      hni ((hfin z).mem_toFinset.mpr ⟨hiI, hsb⟩)
    have hout := root_ball_disjoint_of_notin hG hD hiI.1 hnot hx
    rw [lamAnn_eq_zero_of_notin hG hD hiI.1 hnot hx, zero_smul, zero_add]
    refine hw i hiI fun hA => hout ?_
    exact hA.2
  rw [Finset.sum_subset hsub hzero, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hu := hG.unity ν z x hx11
  rw [finsum_mem_eq_finite_toFinset_sum _ hIfin] at hu
  have hj : jQ p kit dat n σ Pm st ω ν z x = piAnn p st x • trialQ p dat n σ Pm st ω ν z x -
      ∑ i ∈ hIfin.toFinset, liftZI p kit dat n σ Pm st ω ν z i x := by
    unfold jQ
    rw [finsum_mem_eq_finite_toFinset_sum _ hIfin]
  rw [hj, show ∑ i ∈ hIfin.toFinset, lamAnn p st i x = 1 - piAnn p st x by linarith only [hu],
    sub_smul, one_smul]
  abel
