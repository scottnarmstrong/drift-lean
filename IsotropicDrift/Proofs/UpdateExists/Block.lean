/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel

/-!
# The linear block of `IsUpdateData`

`UpdateLinearBlock` is the part of `IsUpdateData` up to and including the `∀ ν < nSub d` block
(`f_0`, the cutoffs, the substeps `ν < n_sub`: trials, `∇·𝐉_ν`, linear corrections, `f_{ν+1}`).
`UpdateNonlinearBlock` is the rest (the identification of the linear pair and the generations).
`IsUpdateData` is their conjunction.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
  (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d)

/-- The linear block of `IsUpdateData` (Section 11): `f_0`, the cutoffs and, for each substep
`ν < n_sub`, the trials, the weak divergence of `𝐉_ν`, the linear corrections on the selected
holes and `f_{ν+1}`. -/
def UpdateLinearBlock : Prop :=
  (dat.f 0 =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (st.residual ω (p.S.m n))) ∧
  (∀ ν ≤ nSub d, ∀ K : Set (PDE.Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (dat.f ν)) ∧
  (∀ i ∈ oldRoots p st, VecMemLp ⊤ Set.univ (dat.dlam i) ∧
    PDE.HasWeakGradientOn Set.univ (lamAnn p st i) (dat.dlam i)) ∧
  (∀ ν < (nSub d), ∀ z : Fin d → ℤ, VecMemLp ⊤ Set.univ (dat.deta ν z) ∧
    PDE.HasWeakGradientOn Set.univ (etaPart st (substepScale p n (ν + 1)) z) (dat.deta ν z)) ∧
  (∀ ν < (nSub d),
    (∀ z : Fin d → ℤ,
      let B := eBall (latticePoint z) (6 * substepScale p n (ν + 1))
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose)
        (dat.f ν) (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) ∧
      ∀ K : Set (PDE.Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K (dat.dphi ν z)) ∧
    IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) ∧
    (∀ K : Set (PDE.Vec d), IsCompact K →
      VecMemLp (2 * d : ℕ) K (jNu p kit dat n σ Pm st ω ν) ∧
      MemLp (dat.divJ ν) (2 * d : ℕ) (volume.restrict K)) ∧
    (∀ D ∈ selectedHoles p n Pm st ω, IsPatchOut p kit n st.labels 0 D (st.coeff ω)
      (gNu p kit dat n σ Pm st ω ν) (vLin p dat n σ Pm st ω ν D)
      (dvLin p dat n σ Pm st ω ν D) (xiLin p kit dat n σ Pm st ω ν D) (dat.lin ν D)) ∧
    (dat.f (ν + 1) =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
      (1 - ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
          capTheta p dat n σ Pm st ω ν z) • dat.f ν x + gNu p kit dat n σ Pm st ω ν x +
        ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x)))

/-- The nonlinear block of `IsUpdateData` (Section 11). -/
def UpdateNonlinearBlock : Prop :=
  (dat.rhoSeq 0 =ᵐ[volume] rhoLin p dat n σ Pm st ω) ∧
  (dat.hSeq 0 =ᵐ[volume] hLin p kit dat n σ Pm st ω) ∧
  ∀ g < n - 8,
    let PG : Set (Hole d) := {D | IsPassingHole p n Pm st ω D ∧ holeGen p st.labels D = n - g}
    let c : PDE.Vec d → PDE.Mat d := gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g)
    let v : PDE.Vec d → PDE.Vec d := fun x => dat.rhoSeq g x • deltaB p n ω x
    (∀ D ∈ PG, ∃ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius)) (fun x => (c x).transpose)
        (vecIndicator D.carrier (fun x => u x • v x)) (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
      IsPatchOut p kit n st.labels 2 D c (fun x => u x • v x) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (dat.nl g D)) ∧
    (dat.rhoSeq (g + 1) =ᵐ[volume] fun x =>
      (∏ᶠ D ∈ PG, (1 + (dat.nl g D).w x)) * dat.rhoSeq g x) ∧
    (dat.hSeq (g + 1) =ᵐ[volume] fun x =>
      (∏ᶠ D ∈ PG, (1 + (dat.nl g D).w x)) • dat.hSeq g x + ∑ᶠ D ∈ PG, (dat.nl g D).P x)

/-- `IsUpdateData` is the linear block together with the nonlinear block. -/
theorem isUpdateData_iff_linear_nonlinear :
    IsUpdateData p kit dat n σ Pm st ω ↔
      UpdateLinearBlock p kit dat n σ Pm st ω ∧ UpdateNonlinearBlock p kit dat n σ Pm st ω := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

end IsotropicDrift.Construction

end
