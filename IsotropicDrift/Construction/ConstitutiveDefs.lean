/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Frozen.Defs.ExcessAtMost

/-!
# Objects of `t.constitutive` (Section 11)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### D3. `t.constitutive` (Section 11) -/

/-- The sampling ball of the label `β` of `l.flattening` in `t.constitutive`:
`B_{3 r̂_β/4}(x_β)` with the generation of `β` (Section 11). -/
noncomputable def sampLabel (β : Label d) : Label d :=
  ⟨β.center, 3 / 4 * (cRad d * β.radius), β.generation⟩

/-- The cutoff `ψ₀(dist_𝓕(·, x_β)/r̂_β)` of `t.constitutive` (Section 11): `ψ₀` the linear ramp from `1`
on `[0, 1/4]` to `0` on `[1/2, ∞)`, `𝓕` the closed sampling balls of lower generation. Indexed by the
sampling label `s`. -/
noncomputable def sampCutoff (H : Set (Label d)) (s : Label d) (x : PDE.Vec d) : ℝ :=
  ramp (1 / 4) (1 / 2) (quotientDistBalls {q | ∃ s' ∈ sampLabel '' H, s'.generation < s.generation ∧
    q = (s'.center, s'.radius)} x s.center / (4 / 3 * s.radius))

/-- `u_*`: the largest `r̂_β` with `B_{10 r̂_β}(x_β) ∩ U ≠ ∅` (`0` if there is none). (Section 11) -/
noncomputable def uStar (H : Set (Label d)) (U : Set (PDE.Vec d)) : ℝ :=
  sSup {r | ∃ β ∈ H, r = cRad d * β.radius ∧ (eBall β.center (10 * r) ∩ U).Nonempty}

open scoped Classical in
/-- The current representative `q̂` of `(q, f)` of `t.constitutive` (Section 11): the kit's `q̂` of
`l.flattening`(ii) on each component of `⋃_β B_{10 r̂_β}(x_β)` with closure in `U`, `q` elsewhere. -/
noncomputable def constitutiveQhat (kit : Kit d) (H : Set (Label d)) (U : Set (PDE.Vec d))
    (q : PDE.Vec d → PDE.Vec d) (f : PDE.Vec d → ℝ) : PDE.Vec d → PDE.Vec d :=
  fun y =>
    if y ∈ fillBalls H 10 ∧ closure (connectedComponentIn (fillBalls H 10) y) ⊆ U then
      kit.currentRep (connectedComponentIn (fillBalls H 10) y)
        (sampLabel '' {β ∈ H | eBall β.center (10 * (cRad d * β.radius)) ⊆
          connectedComponentIn (fillBalls H 10) y}) (sampCutoff H) q f y
    else q y

open scoped Classical in
/-- The cut-mode fill `T` of `p.fill`(ii) on `U` (components of `H(3.6)` meeting `U`, intersected
with `U`); the identity off those components (Section 11). -/
-- NOTE: `T` (p.fill(ii) on `U`) is only defined on the components meeting `U`; taken as the identity elsewhere (so `V♭ = V` there).
noncomputable def cutFill (kit : Kit d) (H : Set (Label d)) (U : Set (PDE.Vec d))
    (w : PDE.Vec d → ℝ) : PDE.Vec d → ℝ :=
  fun y =>
    if y ∈ ⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x then
      kit.fillComp {β ∈ H | eBall β.center (3.6 * (cRad d * β.radius)) ⊆
          ⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x}
        (U ∩ ⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x) w y
    else w y

/-- The hypotheses of `t.constitutive` (Section 11) on `(U, l, σ, λ_*, e_*, ℋ, 𝐜, Z)`, `U = cube xU LU`. -/
def ConstitutiveHyp (p : ConstructionParams d) (N : ℕ) (H : Set (Label d)) (xU : PDE.Vec d)
    (LU l σ lamS eS : ℝ) (c : PDE.Vec d → PDE.Mat d) (Z : Set (PDE.Vec d)) : Prop :=
  let U := cube xU LU
  (∃ j : ℕ, l = 3 ^ j) ∧ 8 * l ≤ LU ∧ 1 / 2 ≤ σ ∧ σ ≤ 2 ∧ 0 < lamS ∧ lamS ≤ 1 ∧ 0 ≤ eS ∧ eS ≤ 1 ∧
  IsAdmissibleHierarchy p.S N H ∧ 22 * uStar H U < l ∧
  AEStronglyMeasurable c (volume.restrict U) ∧
  (∃ M : ℝ, ∀ᵐ x ∂volume.restrict U, OpNormLe (c x) M) ∧
  (∃ μ : ℝ, 0 < μ ∧ ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
    μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (c x)) ξ)) ∧
  (∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), OpNormLe (c x - 1) (2 * p.K.cEff)) ∧
  (∃ Z' : Set (PDE.Vec d), IsClosed Z' ∧ Z = U ∩ Z') ∧
  ∀ y : Fin d → ℤ, cube (latticePoint y) l ⊆ U → Disjoint (cube (latticePoint y) l) Z →
    (∀ q ∈ cube (latticePoint y) l, ∀ b ∈ frontier U, 2 * l ≤ dist q b) →
    (∀ᵐ x ∂volume.restrict (cube (latticePoint y) l), ∀ ξ : PDE.Vec d,
      lamS * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (c x)) ξ)) ∧
    ExcessAtMost (cube (latticePoint y) l) (faceModified p.K H (cube (latticePoint y) l) σ c) σ eS

/-- The conclusions (a), (b) of `t.constitutive` for the coefficient `c`
(`Λ_N = C_d^{N+1}`, `C_d = E.cDepth`; norms unnormalized `L²` on `U`, normalized on `W'`). (Section 11) -/
def ConstitutiveConcl (kit : Kit d) (p : ConstructionParams d) (N : ℕ) (H : Set (Label d))
    (xU : PDE.Vec d) (LU l σ lamS eS : ℝ) (c : PDE.Vec d → PDE.Mat d) (Z : Set (PDE.Vec d)) :
    Prop :=
  let U := cube xU LU
  ∀ (g : PDE.H1Function U) (F : PDE.Vec d → ℝ) (DG V DV : _),
    MemLp F 2 (volume.restrict U) →
    IsDirichletSolution U c (fun _ => 0) F (freeFill kit H xU LU g.toFun) DG V DV →
    let Vflat : PDE.Vec d → ℝ := fun y => freeFill kit H xU LU g.toFun y +
      cutFill kit H U (fun y' => V y' - freeFill kit H xU LU g.toFun y') y
    let qhat := constitutiveQhat kit H U (fun x => PDE.matVecMul (c x) (DV x)) F
    let uS := uStar H U
    let θ : ℝ := if uS = 0 then 0 else lamS ^ (-(1 / 2 : ℝ)) * ((1 + uS) / l) ^ (1 / 2 : ℝ)
    let D0 : ℝ := Real.sqrt (∫ x in U, PDE.vecDot (DV x) (PDE.matVecMul (PDE.symmPart (c x)) (DV x))) +
      (vecLpNorm 2 U DG).toReal + uS * (eLpNorm F 2 (volume.restrict U)).toReal
    -- (a)
    (∃ (y₀ : Fin d → ℤ) (DVf : PDE.Vec d → PDE.Vec d),
      MemLp Vflat 2 (volume.restrict U) ∧ VecMemLp 2 U DVf ∧ PDE.HasWeakGradientOn U Vflat DVf ∧
      Real.sqrt (∑ᶠ z ∈ {z : Fin d → ℤ | cube (latticePoint y₀ + l • latticePoint z) l ⊆ U ∧
            Disjoint (cube (latticePoint y₀ + l • latticePoint z) l) Z ∧
            ∀ q ∈ cube (latticePoint y₀ + l • latticePoint z) l, ∀ b ∈ frontier U, 2 * l ≤ dist q b},
          l ^ d * PDE.vecNormSq (⨍ x in cube (latticePoint y₀ + l • latticePoint z) l,
            (qhat x - σ • DVf x))) ≤
        p.E.cDepth ^ (N + 1) * ((Real.sqrt eS + θ) * D0 +
          (l + uS * lamS ^ (-(1 / 2 : ℝ))) * (eLpNorm F 2 (volume.restrict U)).toReal)) ∧
    -- (b)
    (Z = ∅ → (∀ x, F x = 0) → (∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
        lamS * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (c x)) ξ)) →
      ∀ (xW : Fin d → ℤ) (H' : ℝ) (pp : PDE.Vec d), xU = latticePoint xW → LU = 2 * H' → 40 * l ≤ H' →
        g.toFun = (fun x => PDE.vecDot pp x) →
        let W' := cube xU (7 / 4 * H')
        let κ' : ℝ := p.E.cDepth ^ (N + 1) * (Real.sqrt eS + θ + (l / H') ^ (1 / 2 : ℝ))
        avgLpNorm 2 W' (fun x => |V x - PDE.vecDot pp x|) ≤
            ENNReal.ofReal (κ' * H' * PDE.vecEuclideanNorm pp) ∧
        ∀ t : Fin d → PDE.H10Function W',
          |∫ x in W', PDE.vecDot (qhat x - σ • pp) (fun i => (t i).toFun x) / volume.real W'| ≤
            κ' * H' * PDE.vecEuclideanNorm pp *
              Real.sqrt (⨍ x in W', ∑ i, PDE.vecNormSq ((t i).grad x)))


end IsotropicDrift.Construction

end
