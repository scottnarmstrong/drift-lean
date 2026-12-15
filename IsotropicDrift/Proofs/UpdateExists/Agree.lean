/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Block

/-!
# Locality of the substep clauses in the data

The clause of `IsUpdateData` for the substep `ν` reads the data `dat` only through the cutoff
gradients, `f_ν`, `f_{ν+1}`, and the `ν`-th trials, divergence and linear corrections. Two data
which agree there satisfy the same clause.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Two data agree on the trials of the substep `ν`: the cutoff gradients, `f_ν`, and the `ν`-th
trial values and gradients. -/
structure TrialAgree (dat dat' : UpdateData d) (ν : ℕ) : Prop where
  f : dat.f ν = dat'.f ν
  phi : dat.phi ν = dat'.phi ν
  dphi : dat.dphi ν = dat'.dphi ν
  dlam : dat.dlam = dat'.dlam
  deta : dat.deta ν = dat'.deta ν

/-- Two data agree on the slice `ν`: on the trials, and on the `ν`-th divergence and linear
corrections (`f_{ν+1}` is not read by the substep objects). -/
structure SliceAgree (dat dat' : UpdateData d) (ν : ℕ) : Prop extends TrialAgree dat dat' ν where
  divJ : dat.divJ ν = dat'.divJ ν
  lin : dat.lin ν = dat'.lin ν

variable {p : ConstructionParams d} {kit : Kit d} {dat dat' : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

theorem TrialAgree.capTheta (h : TrialAgree dat dat' ν) (z : Fin d → ℤ) :
    capTheta p dat n σ Pm st ω ν z = capTheta p dat' n σ Pm st ω ν z := by
  unfold IsotropicDrift.Construction.capTheta
  rw [h.phi, h.f, h.dphi]

theorem TrialAgree.trialPhi (h : TrialAgree dat dat' ν) :
    trialPhi p dat n σ Pm st ω ν = trialPhi p dat' n σ Pm st ω ν := by
  funext z x
  simp only [IsotropicDrift.Construction.trialPhi, h.capTheta (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p) z, h.phi]

theorem TrialAgree.trialDPhi (h : TrialAgree dat dat' ν) :
    trialDPhi p dat n σ Pm st ω ν = trialDPhi p dat' n σ Pm st ω ν := by
  funext z x
  simp only [IsotropicDrift.Construction.trialDPhi, h.capTheta (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p) z, h.dphi]

theorem TrialAgree.trialQ (h : TrialAgree dat dat' ν) :
    trialQ p dat n σ Pm st ω ν = trialQ p dat' n σ Pm st ω ν := by
  funext z x
  simp only [IsotropicDrift.Construction.trialQ, h.capTheta (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p) z, h.dphi, h.f]

theorem TrialAgree.meanPhiAnn (h : TrialAgree dat dat' ν) :
    meanPhiAnn p dat n σ Pm st ω ν = meanPhiAnn p dat' n σ Pm st ω ν := by
  funext z i
  simp only [IsotropicDrift.Construction.meanPhiAnn, h.trialPhi (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p)]

theorem TrialAgree.liftZI (h : TrialAgree dat dat' ν) :
    liftZI p kit dat n σ Pm st ω ν = liftZI p kit dat' n σ Pm st ω ν := by
  funext z i
  simp only [IsotropicDrift.Construction.liftZI, h.trialQ (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.dlam]

theorem TrialAgree.jQ (h : TrialAgree dat dat' ν) :
    jQ p kit dat n σ Pm st ω ν = jQ p kit dat' n σ Pm st ω ν := by
  funext z x
  simp only [IsotropicDrift.Construction.jQ, h.trialQ (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.liftZI (kit := kit) (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p)]

theorem TrialAgree.jNu (h : TrialAgree dat dat' ν) :
    jNu p kit dat n σ Pm st ω ν = jNu p kit dat' n σ Pm st ω ν := by
  funext x
  simp only [IsotropicDrift.Construction.jNu, h.jQ (kit := kit) (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p)]

theorem TrialAgree.gNu (h : TrialAgree dat dat' ν) (hdiv : dat.divJ ν = dat'.divJ ν) :
    gNu p kit dat n σ Pm st ω ν = gNu p kit dat' n σ Pm st ω ν := by
  funext x
  simp only [IsotropicDrift.Construction.gNu, h.jNu (kit := kit) (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.trialPhi (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.deta, hdiv]

theorem TrialAgree.vLin (h : TrialAgree dat dat' ν) :
    vLin p dat n σ Pm st ω ν = vLin p dat' n σ Pm st ω ν := by
  funext D x
  simp only [IsotropicDrift.Construction.vLin, h.trialPhi (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.meanPhiAnn (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p)]

theorem TrialAgree.dvLin (h : TrialAgree dat dat' ν) :
    dvLin p dat n σ Pm st ω ν = dvLin p dat' n σ Pm st ω ν := by
  funext D x
  simp only [IsotropicDrift.Construction.dvLin, h.trialPhi (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.meanPhiAnn (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.trialDPhi (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.dlam]

theorem TrialAgree.xiLin (h : TrialAgree dat dat' ν) :
    xiLin p kit dat n σ Pm st ω ν = xiLin p kit dat' n σ Pm st ω ν := by
  funext D x
  simp only [IsotropicDrift.Construction.xiLin, h.trialPhi (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.meanPhiAnn (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.liftZI (kit := kit) (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (n := n) (p := p), h.dlam]

/-- The first four conjuncts of the `ν`-th substep clause of `UpdateLinearBlock`: the trials, the
weak divergence of `𝐉_ν`, and the linear corrections. -/
def SubstepHead (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) : Prop :=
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
      (dvLin p dat n σ Pm st ω ν D) (xiLin p kit dat n σ Pm st ω ν D) (dat.lin ν D))

/-- The last conjunct of the `ν`-th substep clause: the formula for `f_{ν+1}`. -/
def SubstepNext (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) : Prop :=
  dat.f (ν + 1) =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
      (1 - ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
          capTheta p dat n σ Pm st ω ν z) • dat.f ν x + gNu p kit dat n σ Pm st ω ν x +
        ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x)

/-- The `ν`-th substep clause of `UpdateLinearBlock`. -/
def SubstepClause (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) : Prop :=
  SubstepHead p kit dat n σ Pm st ω ν ∧ SubstepNext p kit dat n σ Pm st ω ν

theorem SliceAgree.substepHead (h : SliceAgree dat dat' ν) :
    SubstepHead p kit dat n σ Pm st ω ν ↔ SubstepHead p kit dat' n σ Pm st ω ν := by
  unfold SubstepHead
  rw [h.f, h.phi, h.dphi, h.divJ, h.lin, h.toTrialAgree.jNu (kit := kit) (σ := σ) (Pm := Pm)
    (st := st) (ω := ω) (n := n) (p := p), h.toTrialAgree.gNu (hdiv := h.divJ) (kit := kit)
    (σ := σ) (Pm := Pm) (st := st) (ω := ω) (n := n) (p := p),
    h.toTrialAgree.vLin (σ := σ) (Pm := Pm) (st := st) (ω := ω) (n := n) (p := p),
    h.toTrialAgree.dvLin (σ := σ) (Pm := Pm) (st := st) (ω := ω) (n := n) (p := p),
    h.toTrialAgree.xiLin (kit := kit) (σ := σ) (Pm := Pm) (st := st) (ω := ω) (n := n) (p := p)]

theorem SliceAgree.substepNext (h : SliceAgree dat dat' ν)
    (hf : dat.f (ν + 1) = dat'.f (ν + 1)) :
    SubstepNext p kit dat n σ Pm st ω ν ↔ SubstepNext p kit dat' n σ Pm st ω ν := by
  unfold SubstepNext
  rw [h.f, hf, h.lin, h.toTrialAgree.gNu (hdiv := h.divJ) (kit := kit)
    (σ := σ) (Pm := Pm) (st := st) (ω := ω) (n := n) (p := p)]
  simp only [h.toTrialAgree.capTheta (σ := σ) (Pm := Pm) (st := st) (ω := ω) (n := n) (p := p)]

theorem SliceAgree.substepClause (h : SliceAgree dat dat' ν)
    (hf : dat.f (ν + 1) = dat'.f (ν + 1)) :
    SubstepClause p kit dat n σ Pm st ω ν ↔ SubstepClause p kit dat' n σ Pm st ω ν :=
  and_congr h.substepHead (h.substepNext hf)

/-- The data `dat'` differs from `dat` only in the slice `N`: the `N`-th trials, divergence and
linear corrections and `f_{N+1}`. -/
structure OffSlice (dat dat' : UpdateData d) (N : ℕ) : Prop where
  f : ∀ ν, ν ≠ N + 1 → dat'.f ν = dat.f ν
  phi : ∀ ν, ν ≠ N → dat'.phi ν = dat.phi ν
  dphi : ∀ ν, ν ≠ N → dat'.dphi ν = dat.dphi ν
  divJ : ∀ ν, ν ≠ N → dat'.divJ ν = dat.divJ ν
  lin : ∀ ν, ν ≠ N → dat'.lin ν = dat.lin ν
  dlam : dat'.dlam = dat.dlam
  deta : dat'.deta = dat.deta

theorem OffSlice.sliceAgree {dat dat' : UpdateData d} {N ν : ℕ} (h : OffSlice dat dat' N)
    (hν : ν ≠ N) (hν' : ν ≠ N + 1) : SliceAgree dat dat' ν :=
  { f := (h.f ν hν').symm, phi := (h.phi ν hν).symm, dphi := (h.dphi ν hν).symm,
    dlam := h.dlam.symm, deta := by rw [h.deta], divJ := (h.divJ ν hν).symm,
    lin := (h.lin ν hν).symm }

/-- The common block of `UpdateLinearBlock`: the cutoffs, `f_ν ∈ L^{2d}_loc` for `ν ≤ N`, and the
substep clauses `ν < N`. -/
structure LinearInv (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (N : ℕ) : Prop where
  f0 : dat.f 0 =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (st.residual ω (p.S.m n))
  fLp : ∀ ν ≤ N, ∀ K : Set (PDE.Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (dat.f ν)
  dlam : ∀ i ∈ oldRoots p st, VecMemLp ⊤ Set.univ (dat.dlam i) ∧
    PDE.HasWeakGradientOn Set.univ (lamAnn p st i) (dat.dlam i)
  deta : ∀ ν < nSub d, ∀ z : Fin d → ℤ, VecMemLp ⊤ Set.univ (dat.deta ν z) ∧
    PDE.HasWeakGradientOn Set.univ (etaPart st (substepScale p n (ν + 1)) z) (dat.deta ν z)
  step : ∀ ν < N, SubstepClause p kit dat n σ Pm st ω ν

theorem LinearInv.f_ae_zero {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ}
    {σ : ℝ} {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {N : ℕ}
    (h : LinearInv p kit dat n σ Pm st ω N) {ν : ℕ} (hν : ν ≤ N) :
    ∀ᵐ x ∂volume, x ∈ Pm ∪ holeUnion p st → dat.f ν x = 0 := by
  have key : ∀ g : PDE.Vec d → PDE.Vec d,
      dat.f ν =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ g →
      ∀ᵐ x ∂volume, x ∈ Pm ∪ holeUnion p st → dat.f ν x = 0 := by
    intro g hg
    filter_upwards [hg] with x hx hxh
    rw [hx]
    have : x ∉ (Pm ∪ holeUnion p st)ᶜ := fun h => h hxh
    unfold vecIndicator
    rw [ite_eq_right this]
  cases ν with
  | zero => exact key _ h.f0
  | succ k => exact key _ (h.step k (by omega)).2

/-- The linear block follows from the invariant at `N = n_sub`. -/
theorem LinearInv.toBlock {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ}
    {σ : ℝ} {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d}
    (h : LinearInv p kit dat n σ Pm st ω (nSub d)) : UpdateLinearBlock p kit dat n σ Pm st ω := by
    unfold UpdateLinearBlock
    refine ⟨h.f0, h.fLp, h.dlam, h.deta, fun ν hν => ?_⟩
    obtain ⟨⟨a, b, c, e⟩, f⟩ := h.step ν hν
    exact ⟨a, b, c, e, f⟩

end IsotropicDrift.Construction

end
