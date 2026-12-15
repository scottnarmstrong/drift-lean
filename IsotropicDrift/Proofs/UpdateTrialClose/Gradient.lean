/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.CloseHarmonic.Gradient
import IsotropicDrift.Proofs.UpdateTrialCap.Cap
import IsotropicDrift.Proofs.UpdateTrialCap.Cover
import IsotropicDrift.Proofs.UpdateTrialCap.GradientBound

/-!
# The gradient bounds of the trials, with `t.gradient` discharged

Section 11. The three results of `UpdateTrialCap` which take `t.gradient`(i)
(Section 8) as an explicit hypothesis are restated with the hypothesis supplied
by the library theorem `t_gradient`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

/-- **`t.gradient`(i)** (Section 8), the first conjunct of `t_gradient`, in the
form consumed by `UpdateTrialCap`. -/
theorem trialClose_gradient_estimate (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
      0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
        (u : PDE.H1Function (eBall y (2 * R))),
        (∀ ψ : PDE.H10Function (eBall y (2 * R)),
          ∫ x in eBall y (2 * R),
            PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
        (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
          NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
          ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            VecMemLp q (eBall y (2 * R)) F →
            VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
            vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
              ENNReal.ofReal κ.C *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                  avgLpNorm q (eBall y (2 * R)) (sourceSize a F))) := by
  obtain ⟨κ, h⟩ := t_gradient hd
  exact ⟨κ, fun p hp y R hR a F u hu => (h p hp y R hR a F u hu).1⟩

/-- **The gradient bound on one ball of radius `S`** (Section 11). The constant
depends on `d` and the constants of `t.gradient`(i) only. -/
theorem trialClose_gradient_ball (hd : 3 ≤ d) :
    ∃ (κ : KitConstants d) (C : ℝ), 0 < C ∧ ∀ p : ConstructionParams d, κ.Standing p →
      ∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
      ∀ U : Set (Vec d), U ⊆ obstacleSet Bs₁ → obstacleSet Bs₁ ⊆ obstacleSet Bs₂ →
      ∀ (z y : Vec d) (S : ℝ), 0 < S → eBall y (2 * S) ⊆ eBall z (6 * S) →
      ∀ (A : Vec d → Mat d) (μ M : ℝ), 0 < μ → IsBoundedCoercive A (eBall z (6 * S)) μ M →
      (∀ᵐ x ∂volume.restrict (eBall z (6 * S)), x ∉ U → OpNormLe (A x - 1) (2 * p.K.cEff)) →
      ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall z (6 * S)) F →
      (∀ᵐ x ∂volume.restrict (eBall z (6 * S)), x ∈ obstacleSet Bs₂ → F x = 0) →
      ∀ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
        IsDirichletSolution (eBall z (6 * S)) A F (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
        AEStronglyMeasurable (fun x => vecEuclideanNorm
            (vecIndicator (obstacleSet Bs₂)ᶜ (fun x => F x + matVecMul (A x) (dφ x)) x))
          (volume.restrict (eBall y S)) ∧
        vecAvgLpNorm (2 * d : ℕ) (eBall y S)
            (vecIndicator (obstacleSet Bs₂)ᶜ (fun x => F x + matVecMul (A x) (dφ x))) ≤
          ENNReal.ofReal C * vecAvgLpNorm (2 * d : ℕ) (eBall z (6 * S)) F :=
  trialCap_gradient_ball (trialClose_gradient_estimate hd) (by omega)

/-- **The gradient bound on `B_{4S}(z)`** (Section 11). -/
theorem trialClose_gradient_bound (hd : 3 ≤ d) :
    ∃ (κ : KitConstants d) (C : ℝ), 0 < C ∧ ∀ p : ConstructionParams d, κ.Standing p →
      ∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
      ∀ U : Set (Vec d), U ⊆ obstacleSet Bs₁ → obstacleSet Bs₁ ⊆ obstacleSet Bs₂ →
      ∀ (z : Vec d) (S : ℝ), 0 < S →
      ∀ (A : Vec d → Mat d) (μ M : ℝ), 0 < μ → IsBoundedCoercive A (eBall z (6 * S)) μ M →
      (∀ᵐ x ∂volume.restrict (eBall z (6 * S)), x ∉ U → OpNormLe (A x - 1) (2 * p.K.cEff)) →
      ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall z (6 * S)) F →
      (∀ᵐ x ∂volume.restrict (eBall z (6 * S)), x ∈ obstacleSet Bs₂ → F x = 0) →
      ∀ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
        IsDirichletSolution (eBall z (6 * S)) A F (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
        vecAvgLpNorm (2 * d : ℕ) (eBall z (4 * S))
            (vecIndicator (obstacleSet Bs₂)ᶜ (fun x => F x + matVecMul (A x) (dφ x))) ≤
          ENNReal.ofReal C * vecAvgLpNorm (2 * d : ℕ) (eBall z (6 * S)) F :=
  trialCap_gradient_bound (trialClose_gradient_estimate hd) (by omega)

/-- **The two a priori bounds of a trial** (Section 11):
`‖φ*‖_{L^∞(Ω)} ≤ C S ‖f‖_{L̲^{2d}(Ω)}` and
`‖1_{V_ext} (f + a^{Z,t}∇φ*)‖_{L̲^{2d}(B_{4S}(z))} ≤ C ‖f‖_{L̲^{2d}(Ω)}`. -/
theorem trialClose_trial_bounds (hd : 3 ≤ d) :
    ∃ (κ : KitConstants d) (C : ℝ), 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      ∀ (z : Vec d) (S : ℝ), 0 < S →
      ∀ f : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall z (6 * S)) f →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ holeUnion p st → f x = 0) →
      ∀ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
        IsDirichletSolution (eBall z (6 * S)) (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
        eLpNorm φ ⊤ (volume.restrict (eBall z (6 * S))) ≤
            ENNReal.ofReal (C * S) * vecAvgLpNorm (2 * d : ℕ) (eBall z (6 * S)) f ∧
          vecAvgLpNorm (2 * d : ℕ) (eBall z (4 * S)) (vecIndicator (Vext p st.labels)
              (fun x => f x + matTVec (trialCoeff σ Pm st ω x) (dφ x))) ≤
            ENNReal.ofReal C * vecAvgLpNorm (2 * d : ℕ) (eBall z (6 * S)) f :=
  trialCap_trial_bounds hd (trialClose_gradient_estimate hd)

end IsotropicDrift.Construction

end
