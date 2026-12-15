/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDec.PatchE
public import IsotropicDrift.Proofs.UpdateDec.Prefix
public import IsotropicDrift.Proofs.UpdateExistsNl.Context
public import IsotropicDrift.Proofs.UpdateGauge.NlData
import IsotropicDrift.Proofs.UpdateExistsNl.Unique
import IsotropicDrift.Proofs.UpdateExistsNl.Steps
import IsotropicDrift.Proofs.UpdateNonlinear.Clauses
import IsotropicDrift.Proofs.UpdateNonlinear.LinSkew
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateBoundsA.Inclusions
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Proofs.UpdateRecords.Prefix
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.UpdateResidual.Geometry

/-!
# `hdec`: the facts about one update datum used for the estimate of the residual

`DecFacts`: for a datum of `d.update` at a stage, the geometry of the holes, the loop of the
nonlinear step (`NlSetup`, the facts of `l.patch`(b) at every passing hole), the clauses of
`l.patch`(a), and for every passing hole the bound `‖ℰ‖_{L^{2d}} ≤ C_d Λ_n r^{2δ₁} ‖ρ_g Δb‖_{L^{2d}(D)}`
with its supporting facts (Section 11). `dec_stage` proves them from the bounds and the
regularity of the linear pair (`e.upd.linbd`, Section 11).
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.PatchA

variable {d : ℕ}

/-- The facts of one stage and one update datum used for the estimate of `e'` in Step 7. -/
structure DecFacts (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) : Prop where
  geom : UpdResGeom p n st
  rad : ∀ D ∈ holes p st.labels, D.rootRadius ≤ p.S.r n / 4
  cD : 2 ≤ p.E.cDepth
  r_pos : 0 < p.S.r n
  W0 : dilatedSet p n st.labels 0 ⊆ holeUnion p st
  S : NlSetup p dat n Pm st ω (p.E.cDepth ^ (n + 1) * Mraw p.S n)
    (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n)
  F : ∀ g' < n - 8, ∀ D ∈ passSet p n Pm st ω g',
    HoleFacts p dat n st (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) g' D
  linCl : LinPatchClauses p kit dat n σ Pm st ω
  linReg : UpdResLinReg p kit dat n σ Pm st ω
  nlCl : ∀ g < n - 8, ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D
  Esupp : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ y ∂(volume : Measure (Vec d)),
    y ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).E y = 0
  Enorm : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
    vecLpNorm (2 * d : ℕ) univ (dat.nl g D).E ≤
      ENNReal.ofReal (p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α)) *
        vecLpNorm (2 * d : ℕ) D.carrier (fun x => dat.rhoSeq g x • deltaB p n ω x)
  fin : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
    vecLpNorm (2 * d : ℕ) D.carrier (fun x => dat.rhoSeq g x • deltaB p n ω x) ≠ ⊤
  rho : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
    ∀ᵐ x ∂(volume.restrict D.carrier : Measure (Vec d)),
      vecEuclideanNorm (dat.rhoSeq g x • deltaB p n ω x) ≤
        2 * p.S.r n ^ p.K.delta1 p.α * vecEuclideanNorm (deltaB p n ω x)

end IsotropicDrift.Construction

end
