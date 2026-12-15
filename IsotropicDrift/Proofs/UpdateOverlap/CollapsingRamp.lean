/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCells.CellRamp
public import IsotropicDrift.Proofs.UpdateOverlap.RampEnergy
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The Caccioppoli step with the ramps `ζ_{y,ε}` of the update

Section 11: for `B_ε(y) ⊆ V` and `ε ≥ h = r_{n-2}`, testing the equation
`∇·(Aᵗ ∇u) = 0` with `ζ_{y,ε}² u`, where `ζ_{y,ε}` is the ramp of the quotient distance to `y`
collapsing the balls `B̄_{4 r̂_β}(x_β)` (`UpdateCells.cellRamp`), gives
`∫_{B_{ε/4}(y) ∖ K} |∇u|² ≤ 384 ε^{-2} ∫_{B_ε(y) ∖ H(4)} u²`.
Here `K = K^{(1.60)}` is any measurable set inside `H(4) = ⋃_β B_{4 r̂_β}(x_β)`; the
coefficient is within `1/4` of the identity off `K` and coercive.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- The balls `B_{4 r̂_β}(x_β)`, `β ∈ H`: the set `H(4)`. -/
@[expose] def overlapHFour (H : Set (Label d)) : Set (Vec d) :=
  ⋃ β ∈ H, eBall β.center (4 * (cRad d * β.radius))

/-- **Target 1**: the Caccioppoli step with the collapsing ramps (Section 11). -/
theorem overlap_cellRamp_energy (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (y : Vec d) (ε : ℝ), (3 : ℝ) ^ S.mShifted n ≤ ε →
      ∀ {V : Set (Vec d)}, IsOpen V → eBall y ε ⊆ V →
      ∀ {B : Vec d → Mat d} {μ M : ℝ}, 0 < μ → IsBoundedCoercive B V μ M →
      ∀ {u : Vec d → ℝ} {Du : Vec d → Vec d},
        IsDirichletSolution V B (fun _ => 0) (fun _ => 0) u Du u Du →
      ∀ {K : Set (Vec d)}, MeasurableSet K → K ⊆ overlapHFour H →
      ∀ {δ : ℝ}, δ ≤ 1 / 4 → (∀ᵐ x ∂volume.restrict V, x ∉ K → OpNormLe (B x - 1) δ) →
        ∫ x in eBall y (ε / 4) \ K, vecNormSq (Du x) ≤
          384 * (ε ^ 2)⁻¹ * ∫ x in eBall y ε \ overlapHFour H, u x ^ 2 := by
  refine ForHierarchyScales.mono (UpdateCells.cellRamp_spec hd) ?_
  intro K α S hspec n H hH y ε hε V hV hball B μ M hμ hB u Du h Kset hKm hKZ δ hδ hnear
  obtain ⟨hLip, h01, hone, hsupp, hgrad, hflat⟩ := hspec n H hH y ε hε
  have hZ : MeasurableSet (overlapHFour H) :=
    (isOpen_biUnion fun β _ => isOpen_lt
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  exact overlap_ramp_energy hV hμ hB h hZ hKm hKZ hδ hnear hε0 hball hLip h01 hone hsupp hgrad
    (fun x hx => by
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
      exact hflat β hβ x hxβ)

end IsotropicDrift.UpdateOverlap

end
