/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Local
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Construction.Configurations
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Frozen.Defs.FaceModified
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Frozen.Defs.Label

/-!
# Fields with weak derivatives, the state and the run (Section 6, Section 3)
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}


/-- A pair `(ρ, h)` with weak derivatives as data: `drho` is `∇ρ`, `dh i j` is `∇h_{ij}`. -/
structure FieldPair (d : ℕ) where
  rho : PDE.Vec d → ℝ
  drho : PDE.Vec d → PDE.Vec d
  h : PDE.Vec d → PDE.Mat d
  dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d

/-- The pair `(1, 0)`. -/
def FieldPair.one : FieldPair d := ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩

/-- The values `ρ, h` are continuous representatives and `drho, dh` are their weak gradients,
with each gradient component in `L^{2d}` on bounded sets (Section 13). -/
def FieldPair.IsRepresentative (F : FieldPair d) : Prop :=
  Continuous F.rho ∧ Continuous F.h ∧
    PDE.HasWeakGradientOn Set.univ F.rho F.drho ∧
    (∀ i j, PDE.HasWeakGradientOn Set.univ (fun x => F.h x i j) (F.dh i j)) ∧
    ∀ K : Set (PDE.Vec d), Bornology.IsBounded K →
      (∀ i, MemLp (fun x => F.drho x i) (2 * d : ℕ) (volume.restrict K)) ∧
      ∀ i j k, MemLp (fun x => F.dh i j x k) (2 * d : ℕ) (volume.restrict K)

/-- The values `(ρ, h_{ij})` as one vector-valued field, for locality. -/
def FieldPair.values (F : FieldPair d) : PDE.Vec d → Option (Fin d × Fin d) → ℝ :=
  fun x o => match o with
    | none => F.rho x
    | some (i, j) => F.h x i j

/-- The random part of the state at one realization: `(ρ_n, h_n)` and `𝔅_n = (ℋ_n, 𝒫_n)`
(Section 6). The scalar `σ_n` is deterministic and lives in `Run.sigma`. -/
structure State (d : ℕ) where
  fields : FieldPair d
  labels : Set (Label d)
  pending : Set (PendingEntry d)

/-- The initial state `ρ₀ = 1`, `h₀ = 0`, `𝔅₀ = (∅, ∅)` (Section 6). -/
def State.initial : State d := ⟨FieldPair.one, ∅, ∅⟩

/-- A run of the construction: the reference scalars, the states, the updated pairs
`(ρ'_{n+1}, h'_{n+1})` and the substep residuals of `d.update`, as functions of the realization. -/
structure Run (d : ℕ) where
  sigma : ℕ → ℝ
  state : ℕ → Realization d → State d
  upd : ℕ → Realization d → FieldPair d
  /-- The incoming residuals `f_ν`, `0 ≤ ν ≤ n_sub`, of the substeps of step `n` (`d.update`);
  the substep tests of `𝒢_{n+1}` read them. -/
  subResid : ℕ → Realization d → ℕ → PDE.Vec d → PDE.Vec d

/-- The gauged coefficient `a_n = ρ_n a - h_n` (`e.an.en`). -/
def State.coeff (st : State d) (ω : Realization d) : PDE.Vec d → PDE.Mat d :=
  gaugedCoeff ω.a st.fields.rho st.fields.h

/-- The residual `e_n = aᵗ∇ρ_n + ρ_n b_{m_n} - ∇·h_n` (`e.an.en`), at truncation level `m`. -/
def State.residual (st : State d) (ω : Realization d) (m : ℕ) : PDE.Vec d → PDE.Vec d :=
  gaugedDrift ω.a (ω.b m) st.fields.rho st.fields.drho st.fields.dh

open scoped Classical in
/-- The cube coefficient `a_n^{∂Q} = (a_n^𝒫)^{∂Q}_{σ}`: `σ Id` on the pending material, then the
face modification for the label pairs (`d.face`, Section 10). -/
noncomputable def cubeCoeff (K : DimensionalConstants d) (D : Set (Hole d)) (st : State d)
    (ω : Realization d) (σ : ℝ) (Q : Set (PDE.Vec d)) : PDE.Vec d → PDE.Mat d :=
  faceModified K st.labels Q σ
    (fun x => if x ∈ pendingMaterial D st.pending then σ • (1 : PDE.Mat d) else st.coeff ω x)


end IsotropicDrift.Construction

end
