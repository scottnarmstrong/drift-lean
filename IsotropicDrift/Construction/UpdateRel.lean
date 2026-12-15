/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects

/-!
# The substeps of `d.update` and the update relation (Section 11)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
  (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d)

/-! ### C3. The substeps (Section 11) -/

/-- The capped trial `φ_z = ϑ_z φ*_z` of substep `ν` (Section 11). -/
noncomputable def trialPhi (ν : ℕ) (z : Fin d → ℤ) (x : PDE.Vec d) : ℝ :=
  capTheta p dat n σ Pm st ω ν z * dat.phi ν z x

/-- Its gradient `ϑ_z ∇φ*_z`. (Section 11) -/
noncomputable def trialDPhi (ν : ℕ) (z : Fin d → ℤ) (x : PDE.Vec d) : PDE.Vec d :=
  capTheta p dat n σ Pm st ω ν z • dat.dphi ν z x

/-- The capped current `𝐪_z = ϑ_z 𝐪*_z`, `𝐪*_z = f_ν + a_n^{Z,t} ∇φ*_z` (Section 11). -/
noncomputable def trialQ (ν : ℕ) (z : Fin d → ℤ) (x : PDE.Vec d) : PDE.Vec d :=
  capTheta p dat n σ Pm st ω ν z •
    (dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z x))

/-- The mean `c_{zi}` of `φ_z` on `A_i ∩ V_ext` (Section 11). -/
noncomputable def meanPhiAnn (ν : ℕ) (z : Fin d → ℤ) (i : Label d) : ℝ :=
  ⨍ x in clearA i.center i.radius ∩ Vext p st.labels, trialPhi p dat n σ Pm st ω ν z x

/-- `𝐰_{zi} = L_{A_i}(∇λ_i · 𝐪_z)` (Proposition p.clearing(i) with `K = closure 𝒦_n`,
`k = k_i`; Section 11). -/
noncomputable def liftZI (ν : ℕ) (z : Fin d → ℤ) (i : Label d) : PDE.Vec d → PDE.Vec d :=
  kit.lift (oldBalls p st.labels) i.center i.radius i.generation
    (fun y => PDE.vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y))

/-- `𝒲φ_z = Π φ_z + Σ_{i ∈ I_z} λ_i c_{zi}` (Section 11). -/
noncomputable def wPhi (ν : ℕ) (z : Fin d → ℤ) (x : PDE.Vec d) : ℝ :=
  piAnn p st x * trialPhi p dat n σ Pm st ω ν z x +
    ∑ᶠ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      lamAnn p st i x * meanPhiAnn p dat n σ Pm st ω ν z i

/-- `𝒥𝐪_z = Π 𝐪_z - Σ_{i ∈ I_z} 𝐰_{zi}` (Section 11). -/
noncomputable def jQ (ν : ℕ) (z : Fin d → ℤ) (x : PDE.Vec d) : PDE.Vec d :=
  piAnn p st x • trialQ p dat n σ Pm st ω ν z x -
    ∑ᶠ i ∈ annIndex p st (substepScale p n (ν + 1)) z, liftZI p kit dat n σ Pm st ω ν z i x

/-- `ψ_ν = Σ_z η_z 𝒲φ_z` (Section 11). -/
noncomputable def psiNu (ν : ℕ) (x : PDE.Vec d) : ℝ :=
  ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
    wPhi p dat n σ Pm st ω ν z x

/-- `𝐉_ν = Σ_z η_z 𝒥𝐪_z` (Section 11). -/
noncomputable def jNu (ν : ℕ) (x : PDE.Vec d) : PDE.Vec d :=
  ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x •
    jQ p kit dat n σ Pm st ω ν z x

/-- `(𝕛_ν)_{ij} = ∂_jΓ_S * (𝐉_ν)_i - ∂_iΓ_S * (𝐉_ν)_j` (Section 11). -/
noncomputable def jjNu (ν : ℕ) (x : PDE.Vec d) : PDE.Mat d :=
  Matrix.of fun i j =>
    (∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j * jNu p kit dat n σ Pm st ω ν y i) -
    ∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) i * jNu p kit dat n σ Pm st ω ν y j

/-- `𝐠_ν = a_n^{Z,t} Σ_z φ_z ∇η_z + Φ_S * 𝐉_ν - ∇Γ_S * ∇·𝐉_ν` (Section 11). -/
noncomputable def gNu (ν : ℕ) (x : PDE.Vec d) : PDE.Vec d :=
  matTVec (trialCoeff σ Pm st ω x)
      (∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x) +
    (fun j => ∫ y, mollifierScaled kit.mollifier (substepScale p n (ν + 1)) (x - y) *
      jNu p kit dat n σ Pm st ω ν y j) -
    fun j => ∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j * dat.divJ ν y

/-- The components `i ∈ I_z` of `𝒦_n` that lie in `D` (their root ball is in `D`). (Section 11) -/
def annInHole (S : ℝ) (z : Fin d → ℤ) (D : Hole d) : Set (Label d) :=
  {i ∈ annIndex p st S z | eBall i.center i.radius ⊆ D.carrier}

/-- The datum `v = Σ_z η_z(x_D) Σ_i λ_i (φ_z - c_{zi})` of the linear correction on `D`
(Section 11). -/
noncomputable def vLin (ν : ℕ) (D : Hole d) (x : PDE.Vec d) : ℝ :=
  ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z D.rootCenter *
    ∑ᶠ i ∈ annInHole p st (substepScale p n (ν + 1)) z D,
      lamAnn p st i x * (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i)

/-- The weak gradient of `v` (product rule). (Section 11) -/
noncomputable def dvLin (ν : ℕ) (D : Hole d) (x : PDE.Vec d) : PDE.Vec d :=
  ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z D.rootCenter •
    ∑ᶠ i ∈ annInHole p st (substepScale p n (ν + 1)) z D,
      ((trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
          dat.dlam i x + lamAnn p st i x • trialDPhi p dat n σ Pm st ω ν z x)

/-- The datum `ξ = Σ_z η_z(x_D) Σ_i (𝐰_{zi} - (φ_z - c_{zi}) a_nᵗ ∇λ_i)` (Section 11). -/
noncomputable def xiLin (ν : ℕ) (D : Hole d) (x : PDE.Vec d) : PDE.Vec d :=
  ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z D.rootCenter •
    ∑ᶠ i ∈ annInHole p st (substepScale p n (ν + 1)) z D,
      (liftZI p kit dat n σ Pm st ω ν z i x -
        (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
          matTVec (st.coeff ω x) (dat.dlam i x))

/-- The selected holes. (Section 11) -/
def selectedHoles : Set (Hole d) := {D | IsSelectedHole p n Pm st ω D}

/-- `χ_lin = 1 + Σ_ν (ψ_ν + Σ_D w_{ν,D})` (Section 11). -/
noncomputable def chiLin (x : PDE.Vec d) : ℝ :=
  1 + ∑ ν ∈ Finset.range (nSub d), (psiNu p dat n σ Pm st ω ν x +
    ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).w x)

/-- The linear pair `ρ = χ_lin ρ_n`, `h = χ_lin h_n + Σ_ν (𝕛_ν + Σ_D P_{ν,D})` (Section 11). -/
noncomputable def rhoLin (x : PDE.Vec d) : ℝ := chiLin p dat n σ Pm st ω x * st.fields.rho x

/-- The skew field of the linear pair. (Section 11) -/
noncomputable def hLin (x : PDE.Vec d) : PDE.Mat d :=
  chiLin p dat n σ Pm st ω x • st.fields.h x +
    ∑ ν ∈ Finset.range (nSub d), (jjNu p kit dat n σ Pm st ω ν x +
      ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x)

/-- The conditions on the data of one run of d.update (Section 11): `f_0`, the cutoffs, for
each substep the trials (weak Dirichlet problems, `∃`-witnessed), the weak divergence of `𝐉_ν`,
the linear corrections on the selected holes, `f_{ν+1}`; then the linear pair and the
nonlinear corrections in decreasing order of generation (simultaneously on the passing holes of
one generation, where `𝔥_D = 1 + w`). -/
def IsUpdateData : Prop :=
  -- `f_0 = 1_{ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)} e_n`
  (dat.f 0 =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (st.residual ω (p.S.m n))) ∧
  (∀ ν ≤ nSub d, ∀ K : Set (PDE.Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (dat.f ν)) ∧
  -- weak gradients of the cutoffs
  (∀ i ∈ oldRoots p st, VecMemLp ⊤ Set.univ (dat.dlam i) ∧
    PDE.HasWeakGradientOn Set.univ (lamAnn p st i) (dat.dlam i)) ∧
  (∀ ν < (nSub d), ∀ z : Fin d → ℤ, VecMemLp ⊤ Set.univ (dat.deta ν z) ∧
    PDE.HasWeakGradientOn Set.univ (etaPart st (substepScale p n (ν + 1)) z) (dat.deta ν z)) ∧
  (∀ ν < (nSub d),
    -- (i) the trials
    (∀ z : Fin d → ℤ,
      let B := eBall (latticePoint z) (6 * substepScale p n (ν + 1))
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose)
        (dat.f ν) (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) ∧
      ∀ K : Set (PDE.Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K (dat.dphi ν z)) ∧
    -- (iii) `∇·𝐉_ν`
    IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) ∧
    (∀ K : Set (PDE.Vec d), IsCompact K →
      VecMemLp (2 * d : ℕ) K (jNu p kit dat n σ Pm st ω ν) ∧
      MemLp (dat.divJ ν) (2 * d : ℕ) (volume.restrict K)) ∧
    -- (iv) the linear corrections on the selected holes, and `f_{ν+1}`
    (∀ D ∈ selectedHoles p n Pm st ω, IsPatchOut p kit n st.labels 0 D (st.coeff ω)
      (gNu p kit dat n σ Pm st ω ν) (vLin p dat n σ Pm st ω ν D)
      (dvLin p dat n σ Pm st ω ν D) (xiLin p kit dat n σ Pm st ω ν D) (dat.lin ν D)) ∧
    (dat.f (ν + 1) =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
      (1 - ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
          capTheta p dat n σ Pm st ω ν z) • dat.f ν x + gNu p kit dat n σ Pm st ω ν x +
        ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x))) ∧
  -- the nonlinear step, generation by generation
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

/-- **The update before repair** (d.update, Section 11) at stage `n` on the realization `ω`,
for the reference scalar `σ = σ_n`, the mask `Pm = 𝒫_n^-` and the stage-`n` state `st`: `upd` is
the continuous representative of the pair `(ρ'_{n+1}, h'_{n+1})`, with its weak gradients. Its
values agree a.e. with the last pair of the generation loop. The functions `f ν` are the
incoming residuals `f_ν`, `0 ≤ ν ≤ n_sub`. The pairs of the generation loop, to which
l.patch(b) is applied, are the continuous representatives (Section 3, Section 6). -/
def UpdateRel (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d) : Prop :=
  upd.IsRepresentative ∧
  ∃ dat : UpdateData d, IsUpdateData p kit dat n σ Pm st ω ∧
    (∀ ν ≤ (nSub d), f ν =ᵐ[volume] dat.f ν) ∧
    upd.rho =ᵐ[volume] dat.rhoSeq (n - 8) ∧ upd.h =ᵐ[volume] dat.hSeq (n - 8) ∧
    ∀ g ≤ n - 8, Continuous (dat.rhoSeq g) ∧ Continuous (dat.hSeq g)


end IsotropicDrift.Construction

end
