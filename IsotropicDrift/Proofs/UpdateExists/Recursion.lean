/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Step
public import IsotropicDrift.Proofs.UpdateExists.LinPatch
import IsotropicDrift.Proofs.UpdateExists.Initial
import IsotropicDrift.Proofs.UpdateCutoffs.CutoffGradients
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Existence of the linear block of `IsUpdateData` (Section 11)

By recursion on the substep: `f_0`, the cutoffs, and then for each `ν < n_sub` the trials, the weak
divergence, the linear corrections and `f_{ν+1}` (`update_step_exists`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The base datum of the recursion: `f_0` and the cutoffs are specified; the rest is arbitrary
(and is overwritten by the recursion or belongs to the nonlinear block). -/
noncomputable def baseUpdateData (f0 : Vec d → Vec d) (dlam : Label d → Vec d → Vec d)
    (deta : ℕ → (Fin d → ℤ) → Vec d → Vec d) : UpdateData d :=
  { f := fun ν => if ν = 0 then f0 else fun _ => 0
    phi := fun _ _ _ => 0
    dphi := fun _ _ _ => 0
    dlam := dlam
    deta := deta
    divJ := fun _ _ => 0
    lin := fun _ _ => ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
    rhoSeq := fun _ _ => 0
    hSeq := fun _ _ => 0
    nl := fun _ _ => ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ }

theorem LinearInv.base {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ}
    {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hω : InRealizationSpace Λ ω) (hrep : st.fields.IsRepresentative)
    (hU : MeasurableSet (Pm ∪ holeUnion p st)ᶜ)
    {dlam : Label d → Vec d → Vec d} {deta : ℕ → (Fin d → ℤ) → Vec d → Vec d}
    (hdlam : ∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
      HasWeakGradientOn univ (lamAnn p st i) (dlam i))
    (hdeta : ∀ ν < nSub d, ∀ z : Fin d → ℤ, VecMemLp ⊤ univ (deta ν z) ∧
      HasWeakGradientOn univ (etaPart st (substepScale p n (ν + 1)) z) (deta ν z)) :
    LinearInv p kit (baseUpdateData (vecIndicator (Pm ∪ holeUnion p st)ᶜ
      (st.residual ω (p.S.m n))) dlam deta) n σ Pm st ω 0 where
  f0 := by simp [baseUpdateData]
  fLp := by
    intro ν hν K hK
    have : ν = 0 := by omega
    subst this
    simpa [baseUpdateData] using initial_vecMemLp hΛ hω hrep (p.S.m n) hU hK
  dlam := hdlam
  deta := hdeta
  step := fun ν hν => absurd hν (Nat.not_lt_zero _)

theorem LinearInv.succ {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ}
    {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {N : ℕ} {dat dat' : UpdateData d}
    (h : LinearInv p kit dat n σ Pm st ω N) (hoff : OffSlice dat dat' N)
    (hcl : SubstepClause p kit dat' n σ Pm st ω N)
    (hLp : ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (dat'.f (N + 1))) :
    LinearInv p kit dat' n σ Pm st ω (N + 1) where
  f0 := by rw [hoff.f 0 (by omega)]; exact h.f0
  fLp := by
    intro ν hν K hK
    by_cases hν' : ν = N + 1
    · subst hν'; exact hLp K hK
    · rw [hoff.f ν hν']; exact h.fLp ν (by omega) K hK
  dlam := by rw [hoff.dlam]; exact h.dlam
  deta := by rw [hoff.deta]; exact h.deta
  step := by
    intro ν hν
    by_cases hνN : ν = N
    · subst hνN; exact hcl
    · exact ((hoff.sliceAgree hνN (by omega)).substepClause
        (hoff.f (ν + 1) (by omega)).symm).mp (h.step ν (by omega))

/-- **Existence of the linear block of `IsUpdateData`** (Section 11): for the state and the mask of a
stage of the construction, `f_0`, the cutoffs, and for each substep the trials, the weak divergence
of `𝐉_ν`, the linear corrections on the selected holes and `f_{ν+1}` exist. The last three
hypotheses on the mask are the geometry of the holes and of `𝒫_n^-` used at Section 11
(`mask_geometry`). -/
theorem update_linear_exists (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
      (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm) →
      LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) →
      (∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
        z ∉ closure D.carrier) →
      ∃ dat : UpdateData d, UpdateLinearBlock p kit dat n σ Pm st ω := by
  refine trialClose_forParamsK_of_hierarchy (linPatch_exists hd)
    (Ψ₂ := fun κ K α T =>
      (∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (st : State d),
        IsAdmissibleHierarchy T n st.labels → UpdResGeom ⟨K, E, α, T, η, Λ⟩ n st) ∧
      (∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (st : State d),
        IsAdmissibleHierarchy T n st.labels →
        ∃ (dlam : Label d → Vec d → Vec d) (deta : ℕ → (Fin d → ℤ) → Vec d → Vec d),
          (∀ i ∈ oldRoots (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) st,
            VecMemLp ⊤ univ (dlam i) ∧
            HasWeakGradientOn univ (lamAnn (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) st i)
              (dlam i)) ∧
          ∀ ν : ℕ, ∀ z : Fin d → ℤ, VecMemLp ⊤ univ (deta ν z) ∧
            HasWeakGradientOn univ
              (etaPart st (substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1)) z)
              (deta ν z)) ∧
      UpdateStepSpec κ K α T) ?_ ?_
  · intro κ
    obtain ⟨c₂, h0, H⟩ := update_step_exists hd κ
    have hc : ForHierarchyScales d fun K _ _ => 4 * K.cEff ≤ c₂ :=
      eventuallyDim_mono (fun K E h α hα hαd =>
        Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => by
          linarith only [h.1]) (eventuallyDim_of_cEff_cShell (d := d) (c := c₂ / 4) (s := 0)
            (by positivity))
    refine ForHierarchyScales.mono (ForHierarchyScales.and (updRes_geometry hd)
      (ForHierarchyScales.and (exists_update_cutoff_gradients hd)
        (ForHierarchyScales.and H hc))) ?_
    intro K α T ⟨hgeo, hcut, hH, hcE⟩
    exact ⟨hgeo, hcut, hH hcE⟩
  · intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit hlin ⟨hgeo, hcut, hstep⟩ n σ Pm st ω hH hω hσ hPm
      hrep hρ hskew hH3 hG1 hG2 hG3
    obtain ⟨dlam, deta, hdlam, hdeta⟩ := hcut E η Lam n st hH
    have hopen : ∀ D ∈ holes (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) st.labels,
        IsOpen D.carrier := fun D hD => ((hgeo E η Lam n st hH).hole D hD).1
    have hU : MeasurableSet (Pm ∪ holeUnion (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) st)ᶜ :=
      (hPm.union (isOpen_biUnion hopen).measurableSet).compl
    have key : ∀ N ≤ nSub d, ∃ dat : UpdateData d,
        LinearInv (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) kit dat n σ Pm st ω N := by
      intro N
      induction N with
      | zero =>
        intro _
        exact ⟨_, LinearInv.base hΛ1 hω hrep hU hdlam (fun ν _ => hdeta ν)⟩
      | succ N ih =>
        intro hN
        obtain ⟨dat, hdat⟩ := ih (by omega)
        obtain ⟨dat', hoff, hcl, hLp, -⟩ := hstep E η Lam kit n σ Pm st ω dat N hkit hH hω hΛ1 hΛ
          hσ hPm hrep hρ hskew hH3 hG1 hG2 hG3 (hlin n Pm st ω hH hω hrep hρ hskew hH3)
          hdat.dlam (hdat.deta N (by omega)) (hdat.fLp N le_rfl) (hdat.f_ae_zero le_rfl)
        exact ⟨dat', hdat.succ hoff hcl hLp⟩
    obtain ⟨dat, hdat⟩ := key (nSub d) le_rfl
    exact ⟨dat, hdat.toBlock⟩

end IsotropicDrift.Construction

end

