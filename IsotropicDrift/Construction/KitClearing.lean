/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle

/-!
# `p.clearing` and `p.extension` as specifications of the kit (Section 8)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### B1. p.clearing(i): the annular lift `L_A` (Section 8; uses Section 11) -/

/-- The annulus `A = {1.10 R < |x - x_*| < 1.60 R}` of p.clearing(i). (Section 8) -/
def clearA (xs : PDE.Vec d) (R : ℝ) : Set (PDE.Vec d) := eAnnulus xs (1.10 * R) (1.60 * R)

/-- The annulus `A⁺ = {1.08 R < |x - x_*| < 1.62 R}` of p.clearing(i). (Section 8) -/
def clearAplus (xs : PDE.Vec d) (R : ℝ) : Set (PDE.Vec d) := eAnnulus xs (1.08 * R) (1.62 * R)

/-- The hypotheses of p.clearing(i) on `(K, x_*, R, k)` for the obstacle with retained balls
`Bs` at stage `n`: `9 ≤ k ≤ n + 1`, `R ≥ r_{k-1}^{2.1τ} r_{k-9}`, and no nonsubsumed ball (closure of
a retained ball) of generation `≥ k` meets `A⁺`. (Section 8) -/
def ClearHyp (p : ConstructionParams d) (n : ℕ) (Bs : Set (Label d)) (xs : PDE.Vec d) (R : ℝ)
    (k : ℕ) : Prop :=
  0 < R ∧ 9 ≤ k ∧ k ≤ n + 1 ∧ p.S.r (k - 1) ^ (2.1 * p.K.tau p.α) * p.S.r (k - 9) ≤ R ∧
    ∀ β ∈ Bs, k ≤ β.generation → closure (eBall β.center β.radius) ∩ clearAplus xs R = ∅

/-- The domain of `L_A`: `g ∈ L^{2d}(A ∖ K)` with `∫_{A∖K} g = 0`. (Section 8) -/
def ClearDomain (K : Set (PDE.Vec d)) (xs : PDE.Vec d) (R : ℝ) (g : PDE.Vec d → ℝ) : Prop :=
  MemLp g (2 * d : ℕ) (volume.restrict (clearA xs R \ K)) ∧ ∫ x in clearA xs R \ K, g x = 0

/-- The σ-algebra on the data `(balls, x_*, R, g)` of the lift. (Section 8) -/
@[reducible] noncomputable def liftSigma :
    MeasurableSpace (Set (Label d) × PDE.Vec d × ℝ × (PDE.Vec d → Unit → ℝ)) :=
  MeasurableSpace.prod ballsSigma
    (MeasurableSpace.prod (inferInstance : MeasurableSpace (PDE.Vec d))
      (MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ) (fieldsSigma Unit)))

/-- **p.clearing(i)** for the lift operator `lift`: linear, a.e.-class respecting, `L^{4d}`,
zero on `K` and off a compact subset of `A⁺`, the weak identity, the estimate, covariance,
dependence on the balls meeting `A⁺` only, and Borel dependence on the data. The constant is
`κ.C`; the standing assumptions of Section 8 are a hypothesis (Section 8). -/
-- NOTE: covariance only under `ℤ^d`-translations and signed permutations (all that consumers use); `x_*`, `R` are measurable data (the text names only `g` and the balls).
def LiftSpec (κ : KitConstants d) (p : ConstructionParams d)
    (lift : Set (Label d) → PDE.Vec d → ℝ → ℕ → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d) :
    Prop :=
  κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
  ∀ (xs : PDE.Vec d) (R : ℝ) (k : ℕ), ClearHyp p n Bs xs R k →
    let K := obstacleSet Bs
    let A := clearA xs R
    let Ap := clearAplus xs R
    -- every domain element: the output and its properties
    (∀ g, ClearDomain K xs R g →
      VecMemLp (4 * d : ℕ) Set.univ (lift Bs xs R k g) ∧
      (∀ᵐ x ∂volume, x ∈ K → lift Bs xs R k g x = 0) ∧
      (∃ S : Set (PDE.Vec d), IsCompact S ∧ S ⊆ Ap ∧ ∀ᵐ x ∂volume, x ∉ S → lift Bs xs R k g x = 0) ∧
      (∀ v : PDE.W1pFunction (Ap \ K) (conjExp (4 * d)),
        ∫ x in Ap \ K, PDE.vecDot (lift Bs xs R k g x) (v.grad x) = ∫ x in A \ K, g x * v x) ∧
      vecAvgLpNorm (4 * d : ℕ) Ap (lift Bs xs R k g) ≤
        ENNReal.ofReal (κ.C * R) * avgLpNorm (2 * d : ℕ) A (Kᶜ.indicator fun x => |g x|)) ∧
    -- linear on the domain, and respects a.e. classes of the datum on `A ∖ K`
    (∀ g g' (c : ℝ), ClearDomain K xs R g → ClearDomain K xs R g' →
      lift Bs xs R k (fun x => g x + c * g' x) =ᵐ[volume]
        fun x => lift Bs xs R k g x + c • lift Bs xs R k g' x) ∧
    (∀ g g', ClearDomain K xs R g → ClearDomain K xs R g' →
      g =ᵐ[volume.restrict (A \ K)] g' → lift Bs xs R k g =ᵐ[volume] lift Bs xs R k g') ∧
    -- covariant under translations by `ℤ^d` and signed permutations
    (∀ (O : PDE.Mat d), Homogenization.IsSignedPermutationMatrix O → ∀ z : Fin d → ℤ,
      ∀ g, ClearDomain K xs R g →
        lift (Label.act O z '' Bs) (actPoint O z xs) R k (actScalar O z g) =ᵐ[volume]
          actVec O z (lift Bs xs R k g)) ∧
    -- depends on the balls meeting `A⁺` only
    (∀ (Bs' : Set (Label d)), IsFixedObstacleBalls p n Bs' →
      labelsMeeting Ap Bs = labelsMeeting Ap Bs' → ∀ g, ClearDomain K xs R g →
        lift Bs xs R k g =ᵐ[volume] lift Bs' xs R k g) ∧
    -- jointly Borel in the data
    (∀ n' k', IsBorelIn (liftSigma (d := d)) {a | ∃ Bs, a.1 = Bs ∧ IsFixedObstacleBalls p n' Bs ∧
        ClearHyp p n' Bs a.2.1 a.2.2.1 k' ∧ ClearDomain (obstacleSet Bs) a.2.1 a.2.2.1
          (fun x => a.2.2.2 x ())}
      (fun a x => lift a.1 a.2.1 a.2.2.1 k' (fun y => a.2.2.2 y ()) x))

/-! ### B2. p.extension: the extension `T` across a fixed obstacle (Section 8; uses Section 9,
Section 11, Section 10 (threshold only)) -/

/-- The exponents `p ∈ {2, 2d, 4d}` of p.extension. (Section 8) -/
def extExponents (d : ℕ) : Set ℝ≥0∞ := {2, ((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)}

/-- **p.extension** for the operator `ext` (Borel in `(balls, u)`, covariant, linear on each
`W^{1,p}(ℝ^d ∖ K)`, preserving constants, `T u = u` off `K`, the estimates (i) with `C = κ.C`,
the locality (ii) with the threshold `η_ext`). The clause "`T u` has the trace of `u` on `∂K`" is
implied by `T u = u` off `K` and `T u ∈ W^{1,p}(ℝ^d)` and is not restated. (Section 8) -/
def ExtSpec (κ : KitConstants d) (p : ConstructionParams d)
    (ext : Set (Label d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ) : Prop :=
  κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
    let K := obstacleSet Bs
    (∀ u x, x ∉ K → ext Bs u x = u x) ∧
    (∀ c : ℝ, ext Bs (fun _ => c) =ᵐ[volume] fun _ => c) ∧
    (∀ q ∈ extExponents d, ∀ (u u' : PDE.W1pFunction Kᶜ q) (c : ℝ),
      ext Bs (fun x => u x + c * u' x) =ᵐ[volume] fun x => ext Bs u x + c * ext Bs u' x) ∧
    (∀ q ∈ extExponents d, ∀ u u' : PDE.W1pFunction Kᶜ q,
      u =ᵐ[volume.restrict Kᶜ] u' → ext Bs u =ᵐ[volume] ext Bs u') ∧
    (∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O → ∀ z : Fin d → ℤ,
      ∀ q ∈ extExponents d, ∀ u : PDE.W1pFunction Kᶜ q,
        ext (Label.act O z '' Bs) (actScalar O z u) =ᵐ[volume] actScalar O z (ext Bs u)) ∧
    -- (i)
    (∀ q ∈ extExponents d, ∀ u : PDE.W1pFunction Kᶜ q, ∃ DT : PDE.Vec d → PDE.Vec d,
      MemLp (ext Bs u) q volume ∧ VecMemLp q Set.univ DT ∧
      PDE.HasWeakGradientOn Set.univ (ext Bs u) DT ∧
      vecLpNorm q Set.univ DT ≤ ENNReal.ofReal κ.C * vecLpNorm q Kᶜ u.grad ∧
      eLpNorm (ext Bs u) q volume ≤ ENNReal.ofReal κ.C * eLpNorm u q (volume.restrict Kᶜ)) ∧
    (∀ q ∈ extExponents d, q ≠ 2 → ∀ u : PDE.H1Function Kᶜ, VecMemLp q Kᶜ u.grad →
      ∃ DT : PDE.Vec d → PDE.Vec d, PDE.HasWeakGradientOn Set.univ (ext Bs u) DT ∧
        MemLp (ext Bs u) 2 volume ∧ VecMemLp 2 Set.univ DT ∧ VecMemLp q Set.univ DT ∧
        vecLpNorm q Set.univ DT ≤ ENNReal.ofReal κ.C * vecLpNorm q Kᶜ u.grad) ∧
    -- (ii)
    (∀ (x₀ : PDE.Vec d) (R : ℝ), 0 < R →
      (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall x₀ R).Nonempty →
        β.radius ≤ etaExt d * R) →
      (∀ q ∈ extExponents d, ∀ u u' : PDE.W1pFunction Kᶜ q,
        u =ᵐ[volume.restrict (eBall x₀ (1.05 * R) \ K)] u' →
          ext Bs u =ᵐ[volume.restrict (eBall x₀ R)] ext Bs u') ∧
      (∀ q ∈ extExponents d, ∀ u : PDE.W1pFunction Kᶜ q, ∃ DT : PDE.Vec d → PDE.Vec d,
        PDE.HasWeakGradientOn Set.univ (ext Bs u) DT ∧
        MemLp (ext Bs u) q volume ∧ VecMemLp q Set.univ DT ∧
        vecLpNorm q (eBall x₀ R) DT ≤
          ENNReal.ofReal κ.C * vecLpNorm q (eBall x₀ (1.05 * R) \ K) u.grad ∧
        eLpNorm (ext Bs u) q (volume.restrict (eBall x₀ R)) ≤
          ENNReal.ofReal κ.C * eLpNorm u q (volume.restrict (eBall x₀ (1.05 * R) \ K)))) ∧
    -- Borel in the data `(Bs, u)`
    (∀ n' : ℕ, IsBorelIn (ι := Unit) (MeasurableSpace.prod ballsSigma (fieldsSigma Unit))
      {a | IsFixedObstacleBalls p n' a.1 ∧ ∃ q ∈ extExponents d,
        ∃ u : PDE.W1pFunction (obstacleSet a.1)ᶜ q, (fun x => a.2 x ()) = u.toFun}
      (fun a x _ => ext a.1 (fun y => a.2 y ()) x))


end IsotropicDrift.Construction

end
