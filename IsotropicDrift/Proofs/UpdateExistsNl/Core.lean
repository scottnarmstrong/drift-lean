/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
public import IsotropicDrift.Proofs.UpdateExistsNl.Context
import IsotropicDrift.Proofs.UpdateExistsNl.Loop
import IsotropicDrift.Proofs.UpdateExistsNl.Unique
import IsotropicDrift.Foundations.PatchA.Geometry
import IsotropicDrift.Proofs.UpdateNonlinear.PatchHypNl
import IsotropicDrift.Construction.Representative

/-!
# The update relation at one realization (Section 11)

For a stage state satisfying (H3) and any mask which is measurable:

* every datum of the linear block extends to a solution `(upd, f)` of `UpdateRel`
  (`NlxCtx.updateRel_exists`);
* two solutions of `UpdateRel` whose linear blocks have a.e. equal `f_ν` and linear pairs are equal:
  equal continuous values, a.e. equal weak gradients and a.e. equal residuals
  (`NlxCtx.updateRel_unique`).
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.PatchA

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {Ca Cb : ℝ}

/-- A solution of `UpdateRel` from a datum of the linear block with its facts. -/
theorem NlxCtx.updateRel_exists (hd : 3 ≤ d) (X : NlxCtx κ p kit n σ Pm st ω Ca Cb)
    {dat₀ : UpdateData d}
    (h1 : dat₀.f 0 =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (st.residual ω (p.S.m n)))
    (h2 : ∀ ν ≤ nSub d, ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (dat₀.f ν))
    (h3 : ∀ i ∈ oldRoots p st, VecMemLp ⊤ Set.univ (dat₀.dlam i) ∧
      HasWeakGradientOn Set.univ (lamAnn p st i) (dat₀.dlam i))
    (h4 : ∀ ν < (nSub d), ∀ z : Fin d → ℤ, VecMemLp ⊤ Set.univ (dat₀.deta ν z) ∧
      HasWeakGradientOn Set.univ (etaPart st (substepScale p n (ν + 1)) z) (dat₀.deta ν z))
    (h5 : ∀ ν < (nSub d),
      (∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (6 * substepScale p n (ν + 1))
        IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose)
          (dat₀.f ν) (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat₀.phi ν z) (dat₀.dphi ν z) ∧
        ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K (dat₀.dphi ν z)) ∧
      IsWeakDivergence (jNu p kit dat₀ n σ Pm st ω ν) (dat₀.divJ ν) ∧
      (∀ K : Set (Vec d), IsCompact K →
        VecMemLp (2 * d : ℕ) K (jNu p kit dat₀ n σ Pm st ω ν) ∧
        MemLp (dat₀.divJ ν) (2 * d : ℕ) (volume.restrict K)) ∧
      (∀ D ∈ selectedHoles p n Pm st ω, IsPatchOut p kit n st.labels 0 D (st.coeff ω)
        (gNu p kit dat₀ n σ Pm st ω ν) (vLin p dat₀ n σ Pm st ω ν D)
        (dvLin p dat₀ n σ Pm st ω ν D) (xiLin p kit dat₀ n σ Pm st ω ν D) (dat₀.lin ν D)) ∧
      (dat₀.f (ν + 1) =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
        (1 - ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
            capTheta p dat₀ n σ Pm st ω ν z) • dat₀.f ν x + gNu p kit dat₀ n σ Pm st ω ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat₀.lin ν D).E x)))
    (hlin : NlxLinFacts p kit dat₀ n σ Pm st ω) :
    ∃ (upd : FieldPair d) (f : ℕ → Vec d → Vec d),
      UpdateRel p kit n σ Pm st ω upd f := by
  obtain ⟨R, H, N, I⟩ := X.exists_loop hd hlin
  obtain ⟨Dρ, Dh, hρ, hh⟩ := I.w1
  have hbdd : ∀ K : Set (Vec d), Bornology.IsBounded K →
      (∀ i, MemLp (fun x => Dρ x i) (2 * d : ℕ) (volume.restrict K)) ∧
      ∀ i j k, MemLp (fun x => Dh i j x k) (2 * d : ℕ) (volume.restrict K) := by
    intro K hK
    have hc := hK.isCompact_closure
    refine ⟨fun i => ?_, fun i j k => ?_⟩
    · have h : MemLp (fun x => Dρ x i) (2 * d : ℕ) (volume.restrict (closure K)) :=
        hρ.2 i (closure K) hc (subset_univ _)
      exact h.mono_measure (Measure.restrict_mono_set _ subset_closure)
    · have h : MemLp (fun x => Dh i j x k) (2 * d : ℕ) (volume.restrict (closure K)) :=
        (hh i j).2 k (closure K) hc (subset_univ _)
      exact h.mono_measure (Measure.restrict_mono_set _ subset_closure)
  refine ⟨⟨R (n - 8), Dρ, H (n - 8), Dh⟩, dat₀.f,
    ⟨(I.cont (n - 8)).1, (I.cont (n - 8)).2, hρ.1.1.2.2, fun i j => (hh i j).1.1.2.2, hbdd⟩,
    nlxData dat₀ R H N, ?_, fun ν _ => EventuallyEq.rfl, EventuallyEq.rfl, EventuallyEq.rfl,
    fun g _ => I.cont g⟩
  exact nlx_isUpdateData (dat := nlxData dat₀ R H N) h1 h2 h3 h4 h5 I.rho_init I.h_init I.gen

/-- **Uniqueness for `UpdateRel`**: two solutions, whose update data have a.e. equal `f_ν` and
linear pairs, are equal. -/
theorem NlxCtx.updateRel_unique (hd : 3 ≤ d) (X : NlxCtx κ p kit n σ Pm st ω Ca Cb)
    (hfacts : ∀ dat : UpdateData d, IsUpdateData p kit dat n σ Pm st ω →
      NlxLinFacts p kit dat n σ Pm st ω)
    (hlinU : ∀ dat dat' : UpdateData d, IsUpdateData p kit dat n σ Pm st ω →
      IsUpdateData p kit dat' n σ Pm st ω →
      (∀ ν ≤ nSub d, dat.f ν =ᵐ[volume] dat'.f ν) ∧
        rhoLin p dat n σ Pm st ω =ᵐ[volume] rhoLin p dat' n σ Pm st ω ∧
        hLin p kit dat n σ Pm st ω =ᵐ[volume] hLin p kit dat' n σ Pm st ω)
    {upd upd' : FieldPair d} {f f' : ℕ → Vec d → Vec d}
    (hu : UpdateRel p kit n σ Pm st ω upd f) (hu' : UpdateRel p kit n σ Pm st ω upd' f') :
    upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
      upd'.drho =ᵐ[volume] upd.drho ∧
      (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
      ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν := by
  obtain ⟨hrep, dat, hdat, hf, hr, hh, hcont⟩ := hu
  obtain ⟨hrep', dat', hdat', hf', hr', hh', hcont'⟩ := hu'
  obtain ⟨hfU, hρU, hhU⟩ := hlinU dat dat' hdat hdat'
  have heq := X.loop_unique hd hdat hdat' (hfacts dat hdat) hρU hhU hcont hcont'
    (n - 8) le_rfl
  have eρ : upd'.rho =ᵐ[volume] upd.rho := by
    refine hr'.trans (EventuallyEq.trans ?_ hr.symm)
    rw [heq.1]
  have eh : upd'.h =ᵐ[volume] upd.h := by
    refine hh'.trans (EventuallyEq.trans ?_ hh.symm)
    rw [heq.2]
  obtain ⟨a, b, c, e⟩ := hrep'.eq_of_ae_eq hrep hd eρ eh
  refine ⟨a, b, c, e, fun ν hν => ?_⟩
  exact (hf' ν hν).trans ((hfU ν hν).symm.trans (hf ν hν).symm)

end IsotropicDrift.Construction

end
