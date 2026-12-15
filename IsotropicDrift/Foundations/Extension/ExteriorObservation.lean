/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorAverage
public import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# Observation patches for the exterior fill

Section 4 of an earlier version, Section 4 of an earlier version. Restriction to the observation
pair and the embedding of finite-measure Lᵖ into Lˢ give the oscillation
input for E.7 from the separately proved exterior Poincaré inequality.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

/-- An exterior Poincaré estimate at exponent s on the observation pair
applies to the restriction of W¹ᵖ data for any p ≥ s. -/
theorem exterior_oscillation_of_local_poincare {d : ℕ} {E V : Set (Vec d)}
    (hE : IsOpen E) {s p A P : ℝ} (hsp : s ≤ p) (hA : 0 < A)
    {x : Vec d} (hne : E.Nonempty) (hx : x ∉ closure E)
    (hobs : euclideanBall x (3 * A * exteriorDepth E x) ⊆ V)
    (hP : ∀ u : W1pFunction (euclideanBall x (3 * A * exteriorDepth E x) ∩ E) (ENNReal.ofReal s),
      ∃ a : ℝ, eLpNorm (fun y => u.toFun y - a) (ENNReal.ofReal s)
          (volumeOn (euclideanBall x (3 * exteriorDepth E x) ∩ E)) ≤
        ENNReal.ofReal (P * exteriorDepth E x) *
          eLpNorm (fun y => vecEuclideanNorm (u.grad y)) (ENNReal.ofReal s)
            (volumeOn (euclideanBall x (3 * A * exteriorDepth E x) ∩ E)))
    (u : W1pFunction (V ∩ E) (ENNReal.ofReal p)) :
    ∃ a : ℝ, eLpNorm (fun y => u.toFun y - a) (ENNReal.ofReal s)
        (volumeOn (euclideanBall x (3 * exteriorDepth E x) ∩ E)) ≤
      ENNReal.ofReal (P * exteriorDepth E x) *
        eLpNorm (fun y => vecEuclideanNorm (u.grad y)) (ENNReal.ofReal s)
          (volumeOn (euclideanBall x (3 * A * exteriorDepth E x) ∩ E)) := by
  let R := 3 * A * exteriorDepth E x
  let B := euclideanBall x R ∩ E
  have ht := exteriorDepth_pos hne hx
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : IsOpen B := (isOpen_euclideanBall x R).inter hE
  have hsub : B ⊆ V ∩ E := inter_subset_inter_left _ hobs
  have : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (volume_euclideanBall_ne_top x hR.le) (measure_mono inter_subset_left))
  let v := u.restrict hB hsub
  have hq := ENNReal.ofReal_le_ofReal hsp
  let w : W1pFunction B (ENNReal.ofReal s) :=
    ⟨v.toFun, v.grad, v.memLp.mono_exponent hq,
      fun i => (v.gradMemLp i).mono_exponent hq, v.hasWeakGradient⟩
  exact hP w

/-- A depth bound at points of a target ball gives the padded observation
ball in the localized version of (E.7). -/
theorem exterior_observation_subset_ball {d : ℕ} {E : Set (Vec d)} {x z : Vec d}
    {R δ A : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hA : 0 < A) (hne : E.Nonempty)
    (hx : x ∈ euclideanBall z R \ closure E)
    (hdepth : 3 * A * exteriorDepth E x ≤ δ * R) :
    euclideanBall x (3 * A * exteriorDepth E x) ⊆ euclideanBall z ((1 + δ) * R) := by
  have ht := exteriorDepth_pos hne hx.2
  apply euclideanBall_subset_of_center_norm_add_le (by positivity) (by positivity)
  have hn := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).1 hx.1
  linarith only [hdepth, hn]

end IsotropicDrift.Foundations.Extension
