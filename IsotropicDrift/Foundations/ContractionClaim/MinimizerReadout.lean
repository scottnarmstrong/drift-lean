/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.TrialField
public import PDEFoundation.Sobolev.H1.VectorMeanOscillation
import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import Mathlib.Tactic.Linarith

/-! # The adjoint potential of the glued minimizer

The paper, Section 10.
The adjoint potential and its field readouts apply to the same minimizing
pair that is used in the gluing identity.
-/

public section

open MeasureTheory Matrix PDE
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

variable {d : ℕ} {U : Set (Vec d)} {c : Vec d → Mat d} {μ M : ℝ}

private theorem average_eq_coordinates (G : Vec d → Vec d) (i : Fin d) :
    (⨍ x in U, G x i) = vectorIntegralAverage U G i := by
  rw [vectorIntegralAverage_apply, setAverage_eq, integralAverage, Measure.real, smul_eq_mul]

/-- The adjoint potential of a given minimizer solves the adjoint equation;
its weighted energy and gradient mean read off the doubled matrix. -/
theorem exists_adjoint_potential_readout (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hconv : Convex ℝ U) (hne : U.Nonempty) (hc : EllipticOn U c μ M)
    {A : Mat2 d} (hA : IsCoarseGrained U c A) (p q : Vec d)
    (φ : H10Function U) {g : Vec d → Vec d} (hg : IsSolenoidalZero U g)
    (hmin : IsLeast (cgEnergies U c p q)
      (cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x))) :
    let P := Sum.elim p q
    let Y := fun x => weightedAdjointGradient (c x) (p + φ.grad x) (q + g x)
    ∃ v : H1Function U,
      (∀ ψ : H10Function U, ∫ x in U, vecDot ((c x)ᵀ *ᵥ v.grad x) (ψ.grad x) = 0) ∧
      (∀ᵐ x ∂volume.restrict U, Y x = CFC.sqrt (symmPart (c x)) *ᵥ v.grad x) ∧
      4 * integralAverage U (fun x => vecEuclideanNorm (Y x) ^ 2) =
        P ⬝ᵥ (A *ᵥ P) - 2 * (p ⬝ᵥ q) ∧
      (∀ i, vectorIntegralAverage U v.grad i = (p i - (A *ᵥ P) (Sum.inr i)) / 2) := by
  intro P Y
  obtain ⟨Φ, G, hG, he, u, v, hu, hv, _, hsol, hE⟩ :=
    coarseGrained_minimizer_potentials hU hUb hconv hne hc hA p q
  have hmin₀ := hmin
  rw [cgEnergy_eq_setAverage_blockMatrix] at hmin₀
  have hmin₁ : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + Φ.grad x) (q + G x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + Φ.grad x) (q + G x)))) ≤ e := by
    intro e hem
    rw [← he]
    exact (hA.2 p q).2 hem
  obtain ⟨hφ, hflux⟩ := minimizer_unique_ae hU hUb hconv hne hc p q φ Φ hg hG hmin₀.2 hmin₁
  have hY : ∀ᵐ x ∂volume.restrict U, Y x = CFC.sqrt (symmPart (c x)) *ᵥ v.grad x := by
    filter_upwards [hφ, hflux, hu, hv, hc.elliptic] with x hφx hgx hux hvx hcx
    dsimp only [Y]
    rw [hφx, hgx, hux, hvx]
    exact weightedAdjointGradient_eq _ (isUnit_det_symmPart hc.pos hcx) _ _
  refine ⟨v, hsol, hY, ?_, ?_⟩
  · have hquad : (⨍ x in U, v.grad x ⬝ᵥ (symmPart (c x) *ᵥ v.grad x)) =
        integralAverage U (fun x => vecEuclideanNorm (Y x) ^ 2) := by
      rw [setAverage_eq, smul_eq_mul, integralAverage, Measure.real]
      congr 1
      apply integral_congr_ae
      filter_upwards [hY, hc.symmPart_posSemidef_ae] with x hx ha
      rw [hx, vecEuclideanNorm_sq_sqrt_mulVec ha]
    rw [hquad] at hE
    linarith only [hE]
  · intro i
    rw [← average_eq_coordinates v.grad]
    exact minimizer_adjoint_average hU hUb hne hc hA p q Φ hG u v he hu hv i

end IsotropicDrift.Foundations.ContractionClaim

end
