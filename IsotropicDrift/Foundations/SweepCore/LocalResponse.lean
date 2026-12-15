/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.GenerationCorrection
import IsotropicDrift.Foundations.SweepCore.ResponseLinearity

/-!
# Local dependence of a single sweep correction

The cutoff, balanced source, segment current, and Neumann response of
Section 8 use the incoming field up to equality a.e. on the solve ball.
This is the one-ball locality needed for Section 8.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem indicator_congr_ambient {U : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume] g) : U.indicator f =ᵐ[volume] U.indicator g := by
  filter_upwards [h] with x hx
  by_cases hU : x ∈ U
  · rw [indicator_of_mem hU, indicator_of_mem hU, hx]
  · rw [indicator_of_notMem hU, indicator_of_notMem hU]

private theorem sweepBallSource_congr (U Ω Z : Set (Vec d)) {s t : Vec d → ℝ}
    (h : s =ᵐ[volume] t) :
    sweepBallSource U Ω Z s =ᵐ[volume] sweepBallSource U Ω Z t := by
  unfold sweepBallSource
  split
  · exact h
  · have hh : (U \ Ω).indicator s =ᵐ[volume] (U \ Ω).indicator t := indicator_congr_ambient h
    have hi := integral_congr_ae (ae_restrict_of_ae (s := U) hh)
    unfold balanceSweepSource
    filter_upwards [hh] with x hx
    rw [hi, hx]

private theorem sweepParentResponse_congr (U Ω Z : Set (Vec d)) {s t : Vec d → ℝ}
    (h : s =ᵐ[volume] t) : sweepParentResponse U Ω Z s = sweepParentResponse U Ω Z t := by
  unfold sweepParentResponse
  split
  · rfl
  · funext x i
    unfold bogovskiiCurrent kernelIntegral
    apply integral_congr_ae
    filter_upwards [h, sweepBallSource_congr U Ω Z h] with z hz hg
    change _ * (s z - sweepBallSource U Ω Z s z) = _ * (t z - sweepBallSource U Ω Z t z)
    rw [hz, hg]

/-- At fixed parent region, the solve current depends only on the class
of its incoming field on the larger ball. -/
theorem sweepBallCurrent_congr {c : Vec d} {b R : ℝ} (hb : 0 < b) (hR : b < R)
    (Ω Z : Set (Vec d)) {F G : Vec d → Vec d}
    (h : F =ᵐ[volumeOn (euclideanBall c R)] G) :
    sweepBallCurrent c b R Ω Z F =ᵐ[volume] sweepBallCurrent c b R Ω Z G := by
  let U := euclideanBall c R
  let η := sweepCollar c b R
  let s := cutoffDivergence η F
  let t := cutoffDivergence η G
  have hU := measurableSet_euclideanBall c R
  have hsupport := (sweepCollar_spec c hb hR).2.2.1
  have he : s =ᵐ[volume] t := by
    filter_upwards [(ae_restrict_iff' hU).mp h] with x hx
    by_cases hU₀ : x ∈ U
    · have hFG := hx hU₀
      unfold s t cutoffDivergence
      rw [hFG]
    · have hderiv : fderiv ℝ η x = 0 := fderiv_of_notMem_tsupport ℝ
        (fun h => hU₀ (hsupport h))
      unfold s t cutoffDivergence
      simp only [hderiv, zero_apply, mul_zero, Finset.sum_const_zero]
  have hw : sweepBallGradient c b R Ω Z F = sweepBallGradient c b R Ω Z G :=
    sweepNeumannResponse_congr (hb.trans hR) (ae_restrict_of_ae (sweepBallSource_congr U Ω Z he))
  have hv := sweepParentResponse_congr U Ω Z he
  unfold sweepBallCurrent
  rw [hw]
  change U.indicator (fun x => η x • F x + sweepBallGradient c b R Ω Z G x - sweepParentResponse U Ω
      Z s x)
    =ᵐ[volume] U.indicator (fun x => η x • G x + sweepBallGradient c b R Ω Z G x -
        sweepParentResponse U Ω Z t x)
  rw [hv]
  filter_upwards [(ae_restrict_iff' hU).mp h] with x hx
  by_cases hU₀ : x ∈ U
  · simp only [indicator_of_mem hU₀, hx hU₀]
  · simp only [indicator_of_notMem hU₀]

/-- The selected labelled current and its skew potential depend on the
part of the parent region inside the solve ball, and on the incoming
field there up to equality a.e. -/
theorem sweepLabel_congr {n : ℕ} (β : Label d) (hb : 0 < β.radius)
    (hR : β.radius < sweepRadius n β) {A A' : Set (Vec d)} {F G : Vec d → Vec d}
    (hA : euclideanBall β.center (sweepRadius n β) ∩ A =
      euclideanBall β.center (sweepRadius n β) ∩ A')
    (hF : F =ᵐ[volumeOn (euclideanBall β.center (sweepRadius n β))] G) :
    (sweepLabelCurrent n β A F =ᵐ[volume] sweepLabelCurrent n β A' G) ∧
      sweepLabelPotential n β A F = sweepLabelPotential n β A' G := by
  have hH : sweepLabelCurrent n β A F =ᵐ[volume] sweepLabelCurrent n β A' G := by
    unfold sweepLabelCurrent
    dsimp only
    rw [hA]
    exact sweepBallCurrent_congr hb hR _ _ hF
  refine ⟨hH, ?_⟩
  funext x
  ext i j
  unfold sweepLabelPotential Bogovskii.roundHomotopy
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hH] with z hz
  rw [hz]

end IsotropicDrift.Foundations.SweepCore
