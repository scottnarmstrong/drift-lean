/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# `p.sweep`: skew potentials with estimates off the holes (Section 8)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### B4. p.sweep: skew potentials with estimates off the holes (Section 8; uses Section 11
(l.patch), Section 13 (d.install), Section 11) -/

/-- The Frobenius norm `|M|` of a matrix. (Section 8) -/
noncomputable def matNorm (M : PDE.Mat d) : ℝ := Real.sqrt (∑ i, ∑ j, M i j ^ 2)

/-- The set `B'` of p.sweep: `ℝ^d` (outward) or `B_{ρ'}(x₀)` (inward). (Section 8) -/
def sweepBprime (x₀ : PDE.Vec d) : SweepDomain → Set (PDE.Vec d)
  | .outward => Set.univ
  | .inward ρ' => eBall x₀ ρ'

/-- The balls used by p.sweep are those meeting `B'` in the inward case and `B` in
the outward case (Section 8). -/
def sweepRelevantBalls (x₀ : PDE.Vec d) (ρ : ℝ) (dom : SweepDomain)
    (Bs : Set (Label d)) : Set (Label d) :=
  labelsMeeting (match dom with | .outward => eBall x₀ ρ | .inward ρ' => eBall x₀ ρ') Bs

/-- `∇·J = 0` weakly in `S`: `J` is locally integrable on `S` and `∫_S J·∇φ = 0` for every `φ ∈ C_c^∞(S)`. (Section 8) -/
def IsDivFreeOn (S : Set (PDE.Vec d)) (J : PDE.Vec d → PDE.Vec d) : Prop :=
  LocallyIntegrableOn J S volume ∧
  ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ S →
    ∫ x in S, PDE.vecDot (J x) (fun i => fderiv ℝ φ x (PDE.basisVec i)) = 0

/-- The setting of p.sweep on `J`, `B = B_ρ(x₀)` and the pair with balls `Us`, `Vs`
(Section 8): `J ∈ L^{2d}(B')`, `∇·J = 0` in `B'`; outward: `J = 0` off `B`; inward: `ρ' > ρ`
and `B'` contains every component of `V` meeting `closure B`. -/
def SweepSetting (Vs : Set (Label d)) (x₀ : PDE.Vec d) (ρ : ℝ) (dom : SweepDomain)
    (J : PDE.Vec d → PDE.Vec d) : Prop :=
  0 < ρ ∧ VecMemLp (2 * d : ℕ) (sweepBprime x₀ dom) J ∧ IsDivFreeOn (sweepBprime x₀ dom) J ∧
    (match dom with
      | .outward => ∀ᵐ x ∂volume, x ∉ eBall x₀ ρ → J x = 0
      | .inward ρ' => ρ < ρ' ∧ ∀ x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ),
          connectedComponentIn (ballsSet Vs) x ⊆ eBall x₀ ρ')

/-- The component of `V` through `x` meeting `closure B` is *active* (Section 8): `J` is nonzero
on a set of positive measure in a component of `U` that it contains. -/
def IsActiveComponent (Us Vs : Set (Label d)) (J : PDE.Vec d → PDE.Vec d) (x : PDE.Vec d) : Prop :=
  ∃ y ∈ ballsSet Us, connectedComponentIn (ballsSet Us) y ⊆ connectedComponentIn (ballsSet Vs) x ∧
    0 < volume {z | z ∈ connectedComponentIn (ballsSet Us) y ∧ J z ≠ 0}

/-- `V_A` is the union of an *active family*: components of `V` meeting `closure B` that contains
every active component (Section 8; this covers the fixed family of all active components). -/
def IsActiveUnion (Us Vs : Set (Label d)) (x₀ : PDE.Vec d) (ρ : ℝ) (J : PDE.Vec d → PDE.Vec d)
    (VA : Set (PDE.Vec d)) : Prop :=
  ∃ F : Set (Set (PDE.Vec d)),
    (∀ C ∈ F, ∃ x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ), C = connectedComponentIn (ballsSet Vs) x) ∧
    (∀ x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ), IsActiveComponent Us Vs J x →
      connectedComponentIn (ballsSet Vs) x ∈ F) ∧ VA = ⋃₀ F

/-- The canonical active union from the Borel construction of p.sweep (Section 8).
Include a component of the relevant `V`-balls if it meets `closure B` and the integral of
`|J|^{2d}` on its intersection with `U` is positive. -/
noncomputable def activeUnion (Us Vs : Set (Label d)) (x₀ : PDE.Vec d) (ρ : ℝ) (dom : SweepDomain)
    (J : PDE.Vec d → PDE.Vec d) : Set (PDE.Vec d) :=
  let V := ballsSet (sweepRelevantBalls x₀ ρ dom Vs)
  ⋃ x ∈ {x ∈ V ∩ closure (eBall x₀ ρ) | 0 <
      ∫⁻ y in ballsSet Us ∩ connectedComponentIn V x, ENNReal.ofReal (PDE.vecEuclideanNorm (J y)) ^ (2 * d)},
    connectedComponentIn V x

/-- The sweep ball of a ball `β` of `U`: `(1 + μ_n/4) B_b(p)`, except that the ball
`B_{1.10 r̃_β}(x_β)` of a label of generation `n + 1` contributes `B_{1.25 r̃_β}(x_β)`
(Section 8; the balls of generation `n + 1` of `U` are exactly of this form, Section 7). -/
-- NOTE: the exceptional ball is identified by generation `n + 1` (the balls of that generation of `U` are exactly `B_{1.10 r̃_β}(x_β)`, Section 7).
def sweepBall (n : ℕ) (β : Label d) : Set (PDE.Vec d) :=
  if β.generation = n + 1 then eBall β.center ((1.25 / 1.10) * β.radius)
  else eBall β.center ((1 + muStage d n / 4) * β.radius)

/-- `W_A`: the union of the sweep balls of the balls of `U` inside `V_A`. (Section 8) -/
def sweepSet (n : ℕ) (Us : Set (Label d)) (VA : Set (PDE.Vec d)) : Set (PDE.Vec d) :=
  ⋃ β ∈ Us, ⋃ (_ : eBall β.center β.radius ⊆ VA), sweepBall n β

/-- The conclusions (i)–(iii) of p.sweep for a pair `(Q, Θ)` (Section 8), with `C = κ.C`;
`J̃ = J - ∇·Q`. -/
-- NOTE: 'Θ has compact support in B if J has' read as: J vanishing off a compact subset of B gives Θ vanishing off a compact subset of B.
def SweepConcl (κ : KitConstants d) (n : ℕ) (Us : Set (Label d)) (x₀ : PDE.Vec d) (ρ : ℝ)
    (dom : SweepDomain) (VA : Set (PDE.Vec d)) (J : PDE.Vec d → PDE.Vec d)
    (Q Θ : PDE.Vec d → PDE.Mat d) : Prop :=
  ∃ DQ DΘ : Fin d → Fin d → PDE.Vec d → PDE.Vec d,
    -- `Q ∈ W^{1,2d}_0(V_A; 𝔰𝔬(d))` extended by zero, `Θ ∈ W^{1,2d}(B; 𝔰𝔬(d))`
    IsW10pMat (2 * d : ℕ) VA Q DQ ∧ (∀ x, IsSkew (Q x)) ∧
    IsW1pMat (2 * d : ℕ) (eBall x₀ ρ) Θ DΘ ∧ (∀ x ∈ eBall x₀ ρ, IsSkew (Θ x)) ∧
    -- (i)
    (∀ᵐ x ∂volume.restrict (eBall x₀ ρ), colDiv DΘ x = J x) ∧
    (dom = SweepDomain.outward → IsW10pMat (2 * d : ℕ) (eBall x₀ ρ) Θ DΘ) ∧
    (dom = SweepDomain.outward → (∃ S : Set (PDE.Vec d), IsCompact S ∧ S ⊆ eBall x₀ ρ ∧
        ∀ᵐ x ∂volume, x ∉ S → J x = 0) →
      ∃ S : Set (PDE.Vec d), IsCompact S ∧ S ⊆ eBall x₀ ρ ∧ ∀ x, x ∉ S → Θ x = 0) ∧
    -- (ii)
    (∀ᵐ x ∂volume, x ∉ sweepSet n Us VA → colDiv DQ x = 0) ∧
    (∀ x ∈ sweepSet n Us VA,
      connectedComponentIn (sweepSet n Us VA) x ⊆ connectedComponentIn VA x) ∧
    (∀ q ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞), ∀ x ∈ sweepSet n Us VA,
      vecLpNorm q (connectedComponentIn (sweepSet n Us VA) x) (fun y => J y - colDiv DQ y) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
          vecLpNorm q (connectedComponentIn (sweepSet n Us VA) x \ ballsSet Us) J) ∧
    -- (iii)
    (∀ x ∈ eBall x₀ ρ \ VA, matNorm (Θ x) ≤
      κ.C * ∫ y in eBall x₀ ρ, PDE.vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) *
        PDE.vecEuclideanNorm (J y - colDiv DQ y)) ∧
    (∀ x ∈ eBall x₀ ρ \ VA, ENNReal.ofReal (matNorm (Θ x)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2) * ρ ^ (1 / 2 : ℝ)) *
        vecLpNorm (2 * d : ℕ) (sweepBprime x₀ dom \ ballsSet Us) J)

/-- An admissible input for p.sweep with a specified active union (Section 8). -/
def SweepInput (Us Vs : Set (Label d)) (x₀ : PDE.Vec d) (ρ : ℝ) (dom : SweepDomain)
    (VA : Set (PDE.Vec d)) (J : PDE.Vec d → PDE.Vec d) : Prop :=
  SweepSetting Vs x₀ ρ dom J ∧ IsActiveUnion Us Vs x₀ ρ J VA ∧
    (dom = SweepDomain.outward → closure VA ⊆ eBall x₀ ρ)

open scoped Classical in
/-- **p.sweep** for the operators `(Q, Θ)` of the kit (Section 8), including (iv): linear in
`J` for a fixed stage and prescribed active union, determined by `J`, `B` and the balls of `U` and `V`
meeting `B'` (meeting `B` in the outward case), covariant, Borel in the data. -/
def SweepSpec (κ : KitConstants d) (p : ConstructionParams d)
    (SQ SΘ : ℕ → Set (Label d) → Set (Label d) → PDE.Vec d → ℝ → SweepDomain → Set (PDE.Vec d) →
      (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Mat d) : Prop :=
  κ.Standing p → ∀ n : ℕ,
    (∀ (Us Vs : Set (Label d)), IsIncreasingPairBalls p n Us Vs →
      ∀ (x₀ : PDE.Vec d) (ρ : ℝ) (dom : SweepDomain) (VA : Set (PDE.Vec d)),
        let Sdom := SweepInput Us Vs x₀ ρ dom VA
        (∀ J, Sdom J → SweepConcl κ n Us x₀ ρ dom VA J (SQ n Us Vs x₀ ρ dom VA J)
          (SΘ n Us Vs x₀ ρ dom VA J)) ∧
        -- (iv) linear
        (∀ J J' (c : ℝ), Sdom J → Sdom J' →
          (SQ n Us Vs x₀ ρ dom VA (fun x => J x + c • J' x) =ᵐ[volume]
            fun x => SQ n Us Vs x₀ ρ dom VA J x + c • SQ n Us Vs x₀ ρ dom VA J' x) ∧
          (SΘ n Us Vs x₀ ρ dom VA (fun x => J x + c • J' x) =ᵐ[volume.restrict (eBall x₀ ρ)]
            fun x => SΘ n Us Vs x₀ ρ dom VA J x + c • SΘ n Us Vs x₀ ρ dom VA J' x)) ∧
        -- (iv) determined by `J` on `B'`, `B`, and the balls of `U`, `V` meeting `B'` (or `B`)
        (∀ (Us' Vs' : Set (Label d)), IsIncreasingPairBalls p n Us' Vs' →
          sweepRelevantBalls x₀ ρ dom Us =
            sweepRelevantBalls x₀ ρ dom Us' →
          sweepRelevantBalls x₀ ρ dom Vs =
            sweepRelevantBalls x₀ ρ dom Vs' →
          ∀ J J', Sdom J → (∀ᵐ x ∂volume.restrict (sweepBprime x₀ dom), J x = J' x) →
            SQ n Us Vs x₀ ρ dom VA J =ᵐ[volume] SQ n Us' Vs' x₀ ρ dom VA J' ∧
            SΘ n Us Vs x₀ ρ dom VA J =ᵐ[volume.restrict (eBall x₀ ρ)] SΘ n Us' Vs' x₀ ρ dom VA J') ∧
        -- (iv) covariant
        (∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O → ∀ z : Fin d → ℤ, ∀ J, Sdom J →
          SQ n (Label.act O z '' Us) (Label.act O z '' Vs) (actPoint O z x₀) ρ dom (actPoint O z '' VA)
              (actVec O z J) =ᵐ[volume] actMat O z (SQ n Us Vs x₀ ρ dom VA J) ∧
          SΘ n (Label.act O z '' Us) (Label.act O z '' Vs) (actPoint O z x₀) ρ dom (actPoint O z '' VA)
              (actVec O z J) =ᵐ[volume.restrict (eBall (actPoint O z x₀) ρ)]
            actMat O z (SΘ n Us Vs x₀ ρ dom VA J))) ∧
    -- (iv) Borel dependence. The sum records the outward case or the inward radius.
    (let SweepData := Set (Label d) × Set (Label d) × PDE.Vec d × ℝ × (Unit ⊕ ℝ) × (PDE.Vec d → PDE.Vec d)
      let m : MeasurableSpace SweepData := MeasurableSpace.prod ballsSigma
        (MeasurableSpace.prod ballsSigma (MeasurableSpace.prod inferInstance
          (MeasurableSpace.prod inferInstance (MeasurableSpace.prod inferInstance (fieldsSigma (Fin d))))))
      let domain : Unit ⊕ ℝ → SweepDomain := fun r => r.elim (fun _ => .outward) .inward
      let borel (select : SweepData → Set (PDE.Vec d)) :=
        let admissible (a : SweepData) :=
          let (Us, Vs, x₀, ρ, r, J) := a
          IsIncreasingPairBalls p n Us Vs ∧ SweepInput Us Vs x₀ ρ (domain r) (select a) J
        IsBorelIn (ι := Fin d × Fin d) m {a | admissible a}
          (fun a x ij =>
            let (Us, Vs, x₀, ρ, r, J) := a
            SQ n Us Vs x₀ ρ (domain r) (select a) J x ij.1 ij.2) ∧
        IsBorelIn (ι := Fin d × Fin d) m {a | admissible a}
          (fun a x ij =>
            let (Us, Vs, x₀, ρ, r, J) := a
            SΘ n Us Vs x₀ ρ (domain r) (select a) J x ij.1 ij.2)
      borel (fun (Us, Vs, x₀, ρ, r, J) => activeUnion Us Vs x₀ ρ (domain r) J) ∧
      -- A prescribed union is Borel when its indicator is Borel in the field σ-algebra.
      ∀ select : SweepData → Set (PDE.Vec d),
        IsBorelIn (ι := Unit) m univ (fun a x _ => (select a).indicator (fun _ => (1 : ℝ)) x) →
        borel select)


end IsotropicDrift.Construction

end
