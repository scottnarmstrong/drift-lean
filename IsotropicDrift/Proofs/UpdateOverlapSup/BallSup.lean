/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import IsotropicDrift.Proofs.UpdateOverlap.CollapsingRamp
import IsotropicDrift.Proofs.UpdateOverlapSup.MaxPrinciple
import IsotropicDrift.Proofs.UpdateOverlapSup.Restriction
import IsotropicDrift.Proofs.UpdateCells.CellRamp
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The supremum on a ball from the supremum off the obstacle

Section 11 invokes "the weak maximum principle near the components of `𝒦_n`".  We use it in
the form `sup_{B_{ε/36}(y)} |u| ≤ sup_{B_{ε/9}(y) ∖ 𝒦_n} |u|`.  With `ζ = ζ_{y,ε/9}` the ramp of
the update (collapsing the balls of `H(4) ⊇ 𝒦_n` a.e.), the maximum principle of `MaxPrinciple`
(test with `ζ (u - t)⁺`) shows `|u| ≤ t` a.e. on `{ζ = 1} ⊇ B_{ε/36}(y)`, as soon as `|u| ≤ t`
a.e. on `B_{ε/9}(y) ∖ 𝒦_n`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- **The supremum on `B_{2R/9}(y)`** (`ε = 8R`; Section 11). -/
theorem ovSup_ball_sup (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (y : Vec d) (R : ℝ), 9 * (3 : ℝ) ^ S.mShifted n ≤ 8 * R →
      ∀ {A : Vec d → Mat d} {μ M : ℝ}, 0 < μ → IsBoundedCoercive A (eBall y R) μ M →
      ∀ u : H1Function (eBall y R),
      (∀ ψ : H10Function (eBall y R),
        ∫ x in eBall y R, vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0) →
      ∀ {Kobs : Set (Vec d)}, MeasurableSet Kobs →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Kobs → x ∈ overlapHFour H) →
      ∀ T : ℝ≥0∞, (∀ᵐ x ∂volume.restrict (eBall y (8 * R / 9) \ Kobs), ‖u.toFun x‖ₑ ≤ T) →
      ∀ᵐ x ∂volume.restrict (eBall y (2 * R / 9)), ‖u.toFun x‖ₑ ≤ T := by
  refine ForHierarchyScales.mono (UpdateCells.cellRamp_spec hd) ?_
  intro K α S hspec n H hH y R hR A μ M hμ hA u hsol Kobs hKm hKZ T hT
  have hm : (0 : ℝ) < 3 ^ S.mShifted n := by positivity
  have hR0 : 0 < R := by linarith only [hm, hR]
  have hd0 : 0 < d := by omega
  set ρ : ℝ := 8 * R / 9 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ3 : (3 : ℝ) ^ S.mShifted n ≤ ρ := by rw [hρdef]; linarith only [hR]
  obtain ⟨hLip, h01, hone, hsupp, -, hflat⟩ := hspec n H hH y ρ hρ3
  by_cases hTtop : T = ∞
  · filter_upwards with x
    rw [hTtop]; exact le_top
  have hT0 : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  have hVopen : IsOpen (eBall y R) := Foundations.HarnackCore.isOpen_eBall y hR0
  have hρR : eBall y ρ ⊆ eBall y R :=
    Foundations.HarnackCore.eBall_mono_radius y (by rw [hρdef]; linarith only [hR0])
  have hmeasB : MeasurableSet (eBall y ρ) :=
    (Foundations.HarnackCore.isOpen_eBall y hρ).measurableSet
  have hcomp : HasCompactSupport (UpdateCells.cellRamp H y ρ) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ?_
    refine (Metric.isBounded_ball (x := y) (r := ρ)).subset (hsupp.trans ?_)
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm (x - y)).trans_lt hx
  have hT' : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ eBall y ρ \ Kobs → ‖u.toFun x‖ₑ ≤ T :=
    (ae_restrict_iff' (hmeasB.diff hKm)).mp hT
  have hbd : ∀ᵐ x ∂volume.restrict (eBall y R), x ∉ overlapHFour H →
      UpdateCells.cellRamp H y ρ x ≠ 0 → |u.toFun x| ≤ T.toReal := by
    filter_upwards [ae_restrict_of_ae hKZ, ae_restrict_of_ae hT'] with x hxK hxT hxZ hζ
    have hxρ : x ∈ eBall y ρ := hsupp (subset_tsupport _ hζ)
    have hxn : x ∉ Kobs := fun hk => hxZ (hxK hk)
    have h := hxT ⟨hxρ, hxn⟩
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hTtop] at h
    simpa [Real.norm_eq_abs] using h
  have hZ' : ∀ x ∈ overlapHFour H, classicalGradient (UpdateCells.cellRamp H y ρ) x = 0 := by
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    exact hflat β hβ x hxβ
  have hmax := ovSup_max_principle hR0 hd0 hμ hA u hsol hLip (by positivity) h01 hcomp
    (hsupp.trans hρR) hZ' hT0 hbd
  have h29 : eBall y (2 * R / 9) ⊆ eBall y R :=
    Foundations.HarnackCore.eBall_mono_radius y (by linarith only [hR0])
  have hmeas29 : MeasurableSet (eBall y (2 * R / 9)) :=
    (Foundations.HarnackCore.isOpen_eBall y (by positivity)).measurableSet
  filter_upwards [ae_restrict_of_ae_restrict_of_subset h29 hmax, ae_restrict_mem hmeas29]
    with x hx hxm
  have hx1 : UpdateCells.cellRamp H y ρ x = 1 :=
    hone x (by
      have : ρ / 4 = 2 * R / 9 := by rw [hρdef]; ring
      rw [this]; exact hxm)
  have h := hx hx1
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hTtop]
  simpa [Real.norm_eq_abs] using h

end IsotropicDrift.UpdateOverlap

end
