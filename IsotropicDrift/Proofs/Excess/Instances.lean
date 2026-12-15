/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.Run

/-! # The cited statements of Sections 8, 10 and 12 at fixed scales

Each definition is the body of a cited statement after its scale prefix. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `marked_closure_props` at the scales `S`. -/
@[expose] def MarkedInstance {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ seed : Set (PDE.Vec d), IsClosed seed →
    let F := markedClosure H n seed
    let M := markedLabels H n seed
    IsClosed F ∧ seed ⊆ F ∧
    (∀ x ∈ F, eucInfDist x seed ≤ ENNReal.ofReal (36 * ∑ k ∈ Finset.Icc 9 n, markedMaxRadius H k)) ∧
    (∀ β ∈ H \ M, ENNReal.ofReal (23 * (cRad d * β.radius)) < eucInfDist β.center F) ∧
    (∀ β ∈ M, closedEBall β.center (12 * (cRad d * β.radius)) ⊆ F) ∧
    ∀ (x : PDE.Vec d) (R : ℝ), 0 < R → ∀ I : Finset (Label d), (I : Set (Label d)) ⊆ H →
      let W := cube x R
      (∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W) →
      (∀ β ∈ (I : Set (Label d)) ∩ M,
        closedEBall β.center (9 * (cRad d * β.radius)) ⊆ (F ∩ closure W) ∩ W) ∧
      (∀ β ∈ (I : Set (Label d)) \ M,
        closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W \ (F ∩ closure W))

/-- `gauge_sensitivity` (Lemma `l.S`) at the scales `S`, with `Λ_n = C_d^{n+1}`. -/
@[expose] def GaugeInstance (E : ExtraConstants d) {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) : Prop :=
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ (x₀ : PDE.Vec d) (R σ : ℝ), 0 < R → 0 < σ →
    ∀ F : Set (PDE.Vec d), IsClosed F → F ⊆ closure (cube x₀ R) →
    ∀ aplus aminus : PDE.Vec d → PDE.Mat d,
      IsCGData (cube x₀ R) aplus → IsCGData (cube x₀ R) aminus →
    ∀ Im Iu : Finset (Label d), (Im : Set (Label d)) ⊆ H → (Iu : Set (Label d)) ⊆ H →
    -- (S1)
    (∀ β ∈ Im, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ F ∩ cube x₀ R) →
    (∀ β ∈ Iu, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ cube x₀ R \ F) →
    -- (S2)
    ∀ (M : ℝ) (Kplus Kminus : Set (PDE.Vec d)), 1 ≤ M → IsClosed Kplus → IsClosed Kminus →
      Kplus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
        closedEBall β.center (6 * (cRad d * β.radius))) →
      Kminus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
        closedEBall β.center (6 * (cRad d * β.radius))) →
    ∀ Aplus Aminus : Mat2 d, IsCoarseGrainedMatrix (cube x₀ R) aplus Aplus →
      IsCoarseGrainedMatrix (cube x₀ R) aminus Aminus →
      LoewnerLE Aplus (M • bSigma σ) → LoewnerLE Aminus (M • bSigma σ) →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kplus), matOpNorm (aplus x) ≤ 2) →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kminus), matOpNorm (aminus x) ≤ 2) →
      (∀ (c : PDE.Vec d → PDE.Mat d) (Kc : Set (PDE.Vec d)),
        (c = aplus ∧ Kc = Kplus) ∨ (c = aminus ∧ Kc = Kminus) →
        ∀ (p q : PDE.Vec d) (u v : PDE.H1Function (cube x₀ R)),
          IsCGPotentials (cube x₀ R) c p q u v →
          avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (cube x₀ R) ((cube x₀ R \ Kc).indicator fun x =>
              Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x) +
                PDE.vecNormSq (u.grad x + v.grad x) +
                PDE.vecNormSq (PDE.matVecMul (c x) (u.grad x) -
                  PDE.matVecMul (c x).transpose (v.grad x)))) ≤
            ENNReal.ofReal (M * Real.sqrt (loadEnergy σ p q))) →
    -- (S3)
    ∀ lamStar : ℝ, 0 < lamStar → lamStar ≤ 1 →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ F), ∀ ξ : PDE.Vec d,
        lamStar * PDE.vecNormSq ξ ≤
            PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aplus x)) ξ) ∧
          lamStar * PDE.vecNormSq ξ ≤
            PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aminus x)) ξ)) →
    ∀ (χ : PDE.Vec d → ℝ) (Dχ : PDE.Vec d → PDE.Vec d) (j : PDE.Vec d → PDE.Mat d)
      (Dj : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
      IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) χ Dχ →
      (∀ i k, IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) (fun x => j x i k) (Dj i k)) →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ F),
        0 < χ x ∧ (j x).transpose = -j x ∧ aplus x = χ x • aminus x - j x) →
    ∀ G : PDE.Vec d → PDE.Vec d,
      (G = fun x k => PDE.matVecMul (aminus x).transpose (Dχ x) k - ∑ i, Dj i k x i) →
      MemLp (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ) (volume.restrict (cube x₀ R \ F)) →
      MemLp (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
        (volume.restrict (cube x₀ R \ F)) →
    -- conclusion `e.lemmaS`
    ∀ p q : PDE.Vec d,
      ENNReal.ofReal |dotProduct (vec2 p q) (Matrix.mulVec (Aplus - Aminus) (vec2 p q))| ≤
        ENNReal.ofReal (E.cDepth ^ (n + 1) * M ^ 2 * loadEnergy σ p q) *
          (ENNReal.ofReal
              (((volume F).toReal / (volume (cube x₀ R)).toReal) ^ (1 - 1 / (2 * (d : ℝ)))) +
            avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) (cube x₀ R)
              (((cube x₀ R \ F) \ ⋃ β ∈ Iu,
                  closedEBall β.center (6 * (cRad d * β.radius))).indicator
                fun x => matOpNorm (aplus x - aminus x)) +
            ENNReal.ofReal lamStar⁻¹ *
              (eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ)
                  (volume.restrict (cube x₀ R \ F)) +
                eLpNorm (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
                  (volume.restrict (cube x₀ R \ F))))

/-- The energy and gradient estimates of `p.faces`(ii) at the scales `S`. -/
@[expose] def FacesInstance (CE CG : ℝ) {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) : Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ (y : PDE.Vec d) (h : ℝ),
    0 < h → ∀ IQ ⊆ H, (∀ β ∈ IQ, eBall β.center (K.rSep * β.radius) ⊆ cube y h) →
    ∀ ρ : Label d → ℝ, (∀ β ∈ IQ, β.radius ≤ ρ β ∧ ρ β ≤ 2 * cRad d * β.radius) →
    ∀ t₁ t₂ : ℝ, 1.05 ≤ t₁ → t₁ < t₂ → t₂ ≤ 2.50 → 1 / 50 ≤ (t₂ - t₁) / (2 * t₁) →
    ∀ a : PDE.Vec d → PDE.Mat d,
    IsNearIdentityOff K.cEff (cube y h)
      (closure (fixedObstacle t₁ ((fun β => (⟨β, β.center, ρ β⟩ : LBall d)) '' IQ))) a →
    (∀ (p q : PDE.Vec d) (A : Mat2 d), IsCoarseGrainedMatrix (cube y h) a A →
      dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) ≤
        CE * (PDE.vecNormSq p + PDE.vecNormSq q)) ∧
    (LabelCountFive S IQ →
      ∀ (p q : PDE.Vec d) (A : Mat2 d), IsCoarseGrainedMatrix (cube y h) a A →
      ∀ (φ : PDE.H10Function (cube y h)) (g : PDE.Vec d → PDE.Vec d), IsSolZero (cube y h) g →
      cgEnergy (cube y h) a (fun x => p + φ.grad x) (fun x => q + g x) =
        1 / 2 * dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) →
      ∀ u v : PDE.H1Function (cube y h),
      (∀ᵐ x ∂volume.restrict (cube y h), p + φ.grad x = u.grad x + v.grad x) →
      (∀ᵐ x ∂volume.restrict (cube y h), q + g x =
        PDE.matVecMul (a x) (u.grad x) - PDE.matVecMul (a x).transpose (v.grad x)) →
      avgLpNorm (4 * d : ℕ) (cube y h) ((cube y h \
          closure (fixedObstacle t₂ ((fun β => (⟨β, β.center, ρ β⟩ : LBall d)) '' IQ))).indicator
          fun x => Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x))) ≤
        ENNReal.ofReal (CG * Real.sqrt (PDE.vecNormSq p + PDE.vecNormSq q)))

end IsotropicDrift.Construction

end
