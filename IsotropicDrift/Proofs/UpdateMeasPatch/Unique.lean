/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Flux
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.PatchUnique.Unique

/-!
# Uniqueness of the compact correction, for families of data (Section 11)

For one datum `(F, v, ξ)` on a hole `D` with the setting `PatchCtx` of `l.patch` the output
`(w, P, 𝓔F)` is determined almost everywhere (`PatchCtx.patchOut_ae_unique`, library).  This file
records the two uniqueness statements which the measurability results use:

* `patchCtx_dF_ae_unique`: the Dirichlet solution `d_F` and its gradient are unique a.e. on
  `B_{1.8}`;
* `patchOut_ae_unique_family`: the same for a family `ω ↦ out ω` of outputs.

The a.e. class of the output of a family is therefore independent of the choice of the witnesses
`d_F, ∇d_F, ∇χ, ∇ω_j`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasPatch

open IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA PDE

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ : Vec d → Vec d} {v : Vec d → ℝ}

/-- **The Dirichlet solution `d_F` is unique** (Section 11): two zero-trace
solutions of `-∇·(𝐜ᵗ∇d_F + 1_D F) = 0` in `B_{1.8 r_D}(x_D)` agree a.e. with their gradients. -/
theorem patchCtx_dF_ae_unique (hd : 3 ≤ d) (X : PatchCtx κ p kit n H tr D c)
    (hF : VecMemLp (2 * d : ℕ) D.carrier F) {dF dF' : Vec d → ℝ} {DdF DdF' : Vec d → Vec d}
    (h : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (c x).transpose) (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) dF DdF)
    (h' : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (c x).transpose) (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) dF' DdF') :
    dF =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] dF' ∧
      DdF =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] DdF' := by
  have G := X.geom
  have := isFiniteMeasure_eBall D.rootCenter (1.8 * D.rootRadius)
  obtain ⟨μ, M, hμ, hc⟩ := X.coeff
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hF2 : MemVectorL2On (eBall D.rootCenter (1.8 * D.rootRadius))
      (vecIndicator D.carrier F) := fun i =>
    ((G.memLp_vecIndicator hF i).mono_measure Measure.restrict_le_self).mono_exponent hq
  exact IsotropicDrift.Foundations.PatchCore.patch_dirichlet_unique hd (eBall_isOpen _ _)
    (isBounded_eBall _ _) hμ hc hF2 h h'

/-- **Uniqueness of the compact correction for a family of data.** -/
theorem patchOut_ae_unique_family {Ω : Type*} {H : Ω → Set (Label d)} {D : Ω → Hole d}
    {c : Ω → Vec d → Mat d} {F Dv ξ : Ω → Vec d → Vec d} {v : Ω → Vec d → ℝ}
    (X : ∀ ω, PatchCtx κ p kit n (H ω) tr (D ω) (c ω))
    (hdata : ∀ ω, PatchData (D ω) (c ω) (F ω) (v ω) (Dv ω) (ξ ω))
    {out out' : Ω → PatchOut d}
    (h : ∀ ω, IsPatchOut p kit n (H ω) tr (D ω) (c ω) (F ω) (v ω) (Dv ω) (ξ ω) (out ω))
    (h' : ∀ ω, IsPatchOut p kit n (H ω) tr (D ω) (c ω) (F ω) (v ω) (Dv ω) (ξ ω) (out' ω)) :
    ∀ ω, (out ω).w =ᵐ[volume] (out' ω).w ∧ (out ω).P =ᵐ[volume] (out' ω).P ∧
      (out ω).E =ᵐ[volume] (out' ω).E :=
  fun ω => (X ω).patchOut_ae_unique (hdata ω) (h ω) (h' ω)

end IsotropicDrift.Proofs.UpdateMeasPatch

end
