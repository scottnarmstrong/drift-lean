/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import PDEFoundation.Ambient.EllipticNormalization
import IsotropicDrift.Proofs.ContrPremises.PrefixTools
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.ContractionStep2.Contrast
import IsotropicDrift.Proofs.ContractionStep2.FacePairs
import IsotropicDrift.Proofs.FacesGrad.Current
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Premise (c) of the contraction claim for the glued coefficient (`p.cstep#step3-c-flux`, Section 10)

For a child cube `Q_i = z + R □₀` of the glued coefficient, `K₁ ⊆ K₂` the closures of
`K^{(2.05)}`, `K^{(2.50)}` on the labels interior to `Q_i`, the field `J^a` is the field `Y^a`
of `p.faces`(i) at `P = (0, a)`, translated to `Q_0`: it satisfies `J^a - a ∈ L²_{sol,0}(Q_0)` and
`⨍ |s^{-1/2} J^a - a|² ≤ ξ₁ |a|²` with `ξ₁ = κ² + C f_*`, `κ = 2 c_eff`,
`f_* = Σ_j r_j^{-dτ/8}` (`faces_centered_current`, with the coverage fraction of `l.hierarchy`(c)).
Here the near-identity premise of `p.faces` is the library `cubeCoeff_nearIdentityOff_of_induction`
for the stage cube coefficient `a_n^{∂Q_i}`.
-/

public section

open MeasureTheory Set Matrix PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.cstep#step3-c-flux`** (Section 10). For every realization, child cube `Q_i = z + R □₀`
with `r_n ≤ R` and load `P = (0, a)`, there is a field `J` with `J - a ∈ L²_{sol,0}(Q_0)` and
`⨍_{Q_0} |s_{c_i}^{-1/2} J - a|² ≤ (κ² + C f_*) |a|²`, where `c_i = a_n^{∂Q_i}(z + ·)`. -/
theorem flux_premise (hd : 3 ≤ d) :
    ∃ C : ℝ, ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω, InRealizationSpace p.Lam ω →
      ∀ (z : Vec d) (R : ℝ), 0 < R → p.S.r n ≤ R → ∀ a : Vec d, ∃ J : Vec d → Vec d,
        Foundations.IsSolenoidalZero (cube 0 R) (fun x => J x - a) ∧
        (⨍ x in cube 0 R, vecEuclideanNorm (ellipticNormalizer
            (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
              (cube z R) (z + x)) *ᵥ J x - a) ^ 2) ≤
          ((2 * p.K.cEff) ^ 2 + C * (∑' j, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8)))) *
            vecEuclideanNorm a ^ 2 := by
  obtain ⟨C, hC⟩ := faces_centered_current hd
  refine ⟨C, ?_⟩
  refine ForConstructionsK.of_env (trivialForConstructionsK (d := d)) _
    ((hC.and (nominal_face_pair hd)).and (removed_subset_holes hd)) ?_
  intro κ p kit Ω _ P _ a bs hα hαd hη hη' hL1 hL2 _ _ _ _ _ _ ⟨⟨hCur, hPair⟩, hRem⟩ _
    run n hRun hInd ω hω z R hR hrn q
  have hLam' : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hη'.le _)
  have hH := (hInd.h2 ω hω).1
  let st := run.state n ω
  let IQ : Set (Label d) := {β ∈ st.labels | eBall β.center (p.K.rSep * β.radius) ⊆ cube z R}
  have hIQ : IQ ⊆ st.labels := fun _ h => h.1
  have hdet : ∀ β ∈ IQ, eBall β.center (p.K.rSep * β.radius) ⊆ cube z R := fun _ h => h.2
  obtain ⟨_, hK₁, _, _, _⟩ := hPair n st.labels hH z R IQ hIQ hdet
  have hnear : IsNearIdentityOff p.K.cEff (cube z R)
      (closure (fixedObstacle 2.05 (nominalList IQ)))
      (cubeCoeff p.K (holes p st.labels) st ω (run.sigma n) (cube z R)) :=
    cubeCoeff_nearIdentityOff_of_induction hRun hInd hL1 hLam' hω z R _ isClosed_closure
      (hRem n st.labels hH).1 fun β hβ hd' x hx =>
        hK₁ (mem_iUnion₂.mpr ⟨β, ⟨hβ, hd'⟩, hx⟩)
  have hcRad (β : Label d) (hβ : β ∈ IQ) : β.radius ≤ β.radius ∧ β.radius ≤ 2 * cRad d * β.radius :=
    ⟨le_rfl, le_mul_of_one_le_left (hH.1.1 β (hIQ hβ)).1.le (by
      unfold cRad
      have hp : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
      linarith only [hp])⟩
  exact hCur n st.labels hH z R hR hrn IQ hIQ hdet (fun β => β.radius) hcRad 2.05 2.50
    (by norm_num) (by norm_num) le_rfl (by norm_num) _ hnear q

end IsotropicDrift.Construction

end
