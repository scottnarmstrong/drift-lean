/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Construction.KitFill

/-!
# `l.patch`: the compact correction (Section 11) and the Dirichlet problems of `d.update`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} (p : ConstructionParams d) (kit : Kit d)

/-! ## The update before repair (d.update, Section 11) and l.patch (Section 11)

All PDE solutions enter as `∃ u, equation ∧ boundary condition`; the explicit operators of the
paper are the kit's (`kit.lift`, `kit.sweepTheta`). The relation `UpdateRel` is satisfiable
exactly when the paper's step is well posed (`update_exists_unique`). -/

/-- `u` solves `-∇·(A ∇u + F) = s` weakly in `B` with `u - g ∈ H¹₀(B)`; `Du`, `Dg` are the weak
gradients of the `H¹(B)` fields `u` and `g`. Each term in the weak equation is integrable.
(Section 11) -/
def IsDirichletSolution (B : Set (PDE.Vec d)) (A : PDE.Vec d → PDE.Mat d)
    (F : PDE.Vec d → PDE.Vec d) (s g : PDE.Vec d → ℝ) (Dg : PDE.Vec d → PDE.Vec d)
    (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d) : Prop :=
  MemLp g 2 (volume.restrict B) ∧ VecMemLp 2 B Dg ∧ PDE.HasWeakGradientOn B g Dg ∧
  MemLp u 2 (volume.restrict B) ∧ VecMemLp 2 B Du ∧ PDE.HasWeakGradientOn B u Du ∧
  IsW10pIn 2 B (fun x => u x - g x) (fun x => Du x - Dg x) ∧
    ∀ ψ : PDE.H10Function B,
      IntegrableOn (fun x => PDE.vecDot (PDE.matVecMul (A x) (Du x) + F x) (ψ.grad x)) B ∧
      IntegrableOn (fun x => s x * ψ x) B ∧
      ∫ x in B, PDE.vecDot (PDE.matVecMul (A x) (Du x) + F x) (ψ.grad x) = ∫ x in B, s x * ψ x

/-- The weak divergence `D ∈ L¹_loc` satisfies `∫ D φ = -∫ J·∇φ` for every `φ ∈ C_c^∞(ℝ^d)`. (Section 11) -/
def IsWeakDivergence (J : PDE.Vec d → PDE.Vec d) (D : PDE.Vec d → ℝ) : Prop :=
  LocallyIntegrable J volume ∧ LocallyIntegrable D volume ∧
    ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, D x * φ x = -∫ x, PDE.vecDot (J x) (fun i => fderiv ℝ φ x (PDE.basisVec i))

open scoped Classical in
/-- A vector field `F` restricted to `D` (zero off `D`): `1_D F`. (Section 8) -/
noncomputable def vecIndicator (D : Set (PDE.Vec d)) (F : PDE.Vec d → PDE.Vec d) :
    PDE.Vec d → PDE.Vec d := fun x => if x ∈ D then F x else 0

/-- The transpose-coefficient product `Aᵗ v`. (Section 11) -/
def matTVec (A : PDE.Mat d) (v : PDE.Vec d) : PDE.Vec d := PDE.matVecMul A.transpose v

/-! ### C1. Substep scales and the compact correction of l.patch -/

/-- `s_ν = r_n 3^{⌊ν (m_{n+1} - m_n)/n_sub⌋}` (Section 11, d.update). -/
noncomputable def substepScale (n ν : ℕ) : ℝ :=
  p.S.r n * (3 : ℝ) ^ (ν * (p.S.m (n + 1) - p.S.m n) / (nSub d))

/-- The balls `B_{6S}(z)`, `z ∈ ℤ^d`, `S = s_{ν+1}`, on which the trials of substep `ν` live
(Section 11, d.update(i)): (centre, radius). -/
noncomputable def substepBalls (n ν : ℕ) : Set (PDE.Vec d × ℝ) :=
  {q | ∃ z : Fin d → ℤ, q = (latticePoint z, 6 * substepScale p n (ν + 1))}

/-- The cutoff `ζ_{D'} = ψ(dist_{𝓕(D')}(·, x_{D'}) / r_{D'})` of l.patch (Section 11): `ψ` is the ramp
`1` on `[0, 1.21]`, `0` on `[1.37, ∞)`; `𝓕(D')` the balls `B̄_{1.65 r_{D''}}(x_{D''})` of the holes
of lower root generation. -/
noncomputable def holeCutoff (H : Set (Label d)) (D' : Hole d) (x : PDE.Vec d) : ℝ :=
  ramp 1.21 1.37 (quotientDistBalls {q | ∃ D'' ∈ holes p H, holeGen p H D'' < holeGen p H D' ∧
      q = (D''.rootCenter, 1.65 * D''.rootRadius)} x D'.rootCenter / D'.rootRadius)

/-- The output `(w, P, 𝓔F)` of the compact correction. (Section 11) -/
structure PatchOut (d : ℕ) where
  w : PDE.Vec d → ℝ
  P : PDE.Vec d → PDE.Mat d
  E : PDE.Vec d → PDE.Vec d

/-- The data `(F, v, ξ)` of `l.patch`(a) for the coefficient `c`: `F ∈ L^{2d}(D; ℝ^d)`, `v ∈ W^{1,2d}`
and `ξ ∈ L^{2d}` with compact support in `D` (off a compact set they vanish a.e.), and `cᵗ∇v + ξ`
solenoidal after extension by zero. (Section 11) -/
def PatchData (D : Hole d) (c : PDE.Vec d → PDE.Mat d)
    (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ) (Dv ξ : PDE.Vec d → PDE.Vec d) : Prop :=
  VecMemLp (2 * d : ℕ) D.carrier F ∧ MemLp v (2 * d : ℕ) volume ∧
    PDE.HasWeakGradientOn Set.univ v Dv ∧
    VecMemLp (2 * d : ℕ) Set.univ Dv ∧ VecMemLp (2 * d : ℕ) Set.univ ξ ∧
    (∃ S : Set (PDE.Vec d), IsCompact S ∧ S ⊆ D.carrier ∧
      ∀ᵐ x ∂volume, x ∉ S → v x = 0 ∧ Dv x = 0 ∧ ξ x = 0) ∧
    IsDivFreeOn Set.univ (fun x => matTVec (c x) (Dv x) + ξ x)

open scoped Classical in
/-- The *compact correction* `(w, P)` and error `𝓔F` of `(F, v, ξ)` on the hole `D` for the
coefficient `c`, formulas (e.patch), (e.patch.err), Section 11 (the lemma l.patch). `tr` is
the triple: `tr = 0` for `(𝒲₀, 𝒲₁, 𝒲₂)`, `tr = 2` for `(𝒲₂, 𝒲₃, 𝒲₄)`; the sweep pair is
`(V, U') = (𝒲_{tr+1}, 𝒲_{tr+2})` built on `H = ℋ_n` as a hierarchy at stage `n + 1`
(Section 11). `Dv` is the weak gradient of `v`. The existence of `d_F` (Lax–Milgram) is part of the
relation. The sweep correction is extended by zero and specified a.e. on the whole space. -/
noncomputable def IsPatchOut (n : ℕ) (H : Set (Label d)) (tr : ℕ) (D : Hole d)
    (c : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ)
    (Dv ξ : PDE.Vec d → PDE.Vec d) (out : PatchOut d) : Prop :=
  let R := D.rootRadius
  let Hs := holes p H
  -- the other holes meeting `B_{1.4}`
  let I : Set (Hole d) := {D' ∈ Hs | D' ≠ D ∧ (D'.carrier ∩ eBall D.rootCenter (1.4 * R)).Nonempty}
  let K := obstacleSet (holeBalls p H)
  let χ := holeCutoff p H D
  let Pi : PDE.Vec d → ℝ := fun x => ∏ᶠ D' ∈ I, (1 - holeCutoff p H D' x)
  let ω : Hole d → PDE.Vec d → ℝ := fun D' x =>
    holeCutoff p H D' x * ∏ᶠ (D'' ∈ I) (_ : holeGen p H D' < holeGen p H D''),
      (1 - holeCutoff p H D'' x)
  -- the pair `(V, U')` of the sweep and its active union (the components of `U'` inside `D`)
  let Vs := dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩
  let Us' := dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩
  let VA : Set (PDE.Vec d) := ⋃ x ∈ {x ∈ ballsSet Us' | connectedComponentIn (ballsSet Us') x ⊆ D.carrier},
    connectedComponentIn (ballsSet Us') x
  PatchData D c F v Dv ξ ∧
  ∃ (dF : PDE.Vec d → ℝ) (DdF Dχ : PDE.Vec d → PDE.Vec d) (Dω : Hole d → PDE.Vec d → PDE.Vec d),
    IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
      (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
    VecMemLp ⊤ Set.univ Dχ ∧ PDE.HasWeakGradientOn Set.univ χ Dχ ∧
    (∀ D' ∈ I, VecMemLp ⊤ Set.univ (Dω D') ∧
      PDE.HasWeakGradientOn Set.univ (ω D') (Dω D')) ∧
    let Y : PDE.Vec d → PDE.Vec d := fun x =>
      matTVec (c x) (DdF x + Dv x) + vecIndicator D.carrier F x + ξ x
    let fj : Hole d → PDE.Vec d → ℝ := fun D' x =>
      if D' = D then PDE.vecDot (Dχ x) (Y x) else -(χ D'.rootCenter * PDE.vecDot (Dω D' x) (Y x))
    let dbar : Hole d → ℝ := fun D' => ⨍ x in clearA D'.rootCenter D'.rootRadius \ K, dF x
    let a : Hole d → PDE.Vec d → PDE.Vec d := fun D' =>
      kit.lift (holeBalls p H) D'.rootCenter D'.rootRadius (holeGen p H D') (fun x => -(fj D' x))
    out.w =ᵐ[volume] (fun x => v x + Pi x * χ x * dF x +
        ∑ᶠ D' ∈ I, χ D'.rootCenter * ω D' x * dbar D') ∧
    out.P =ᵐ[volume] (eBall D.rootCenter (1.65 * R)).indicator
      (kit.sweepTheta n Vs Us' D.rootCenter (1.65 * R) SweepDomain.outward VA
        (fun x => (Pi x * χ x) • Y x - ∑ᶠ D' ∈ insert D I, a D' x)) ∧
    out.E =ᵐ[volume] (fun x => dF x • matTVec (c x) (Dχ x) -
        ∑ᶠ D' ∈ I, (χ D'.rootCenter * (dF x - dbar D')) • matTVec (c x) (Dω D' x) +
        ∑ᶠ D' ∈ insert D I, a D' x)

/-- The hypotheses of `l.patch` on the data at the hole `D ∈ 𝒟_n`, `R = r_D`, `B_{1.8} = B_{1.8R}(x_D)`,
for the triple `(U, V, U') = (𝒲_tr, 𝒲_{tr+1}, 𝒲_{tr+2})`: `ρ ∈ W^{1,2d}(B_{1.8})` positive and
continuous, `h ∈ W^{1,2d}(B_{1.8}; 𝔰𝔬(d))`, `a` satisfies the normalized small-contrast
condition (`λ = 1`, `Λ ≤ 1 + c₀`), `𝐜 = ρ a - h` is bounded and qualitatively coercive on `B_{1.8}`,
`σ_𝐜 ≥ c r^{-δ₁} Id` on `D` (`c = (2C)⁻¹`, `C` the constant of the lemma, Section 11: "the floor
constant `c = c(d)` may be taken at most `1/2`"), and `|𝐜 - Id| ≤ 2 c_eff` on `B_{1.8} ∖ U`. -/
def PatchHyp (p : ConstructionParams d) (C : ℝ) (n : ℕ) (H : Set (Label d)) (tr : ℕ) (D : Hole d)
    (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
    (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) : Prop :=
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  AEStronglyMeasurable a (volume.restrict B) ∧
  (∀ᵐ x ∂volume.restrict B, ∀ ξ : PDE.Vec d,
    PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a x) ξ) ∧
      (1 + p.K.c0)⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a x)⁻¹ ξ)) ∧
  (∃ u : PDE.W1pFunction B (2 * d : ℕ), u.toFun = ρ ∧ u.grad = Dρ) ∧ Continuous ρ ∧ (∀ x, 0 < ρ x) ∧
  IsW1pMat (2 * d : ℕ) B h Dh ∧ (∀ x, IsSkew (h x)) ∧
  (∃ M : ℝ, ∀ᵐ x ∂volume.restrict B, OpNormLe (gaugedCoeff a ρ h x) M) ∧
  (∃ μ : ℝ, 0 < μ ∧ ∀ᵐ x ∂volume.restrict B, ∀ ξ : PDE.Vec d,
    μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (gaugedCoeff a ρ h x)) ξ)) ∧
  (∀ᵐ x ∂volume.restrict D.carrier, ∀ ξ : PDE.Vec d,
    (2 * C)⁻¹ * p.S.r n ^ (-(p.K.delta1 p.α)) * PDE.vecNormSq ξ ≤
      PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (gaugedCoeff a ρ h x)) ξ)) ∧
  (∀ᵐ x ∂volume.restrict (B \ ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩)),
    OpNormLe (gaugedCoeff a ρ h x - 1) (2 * p.K.cEff))


end IsotropicDrift.Construction

end
