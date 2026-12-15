/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.LocalGradient
public import IsotropicDrift.Foundations.ExtensionCore.ObservationMaximal
import Mathlib.Analysis.Calculus.Rademacher

/-! # The pointwise inequalities e.pe.pointwise (Section 8) -/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE PDE.Trudinger Set MeasureTheory Filter
open scoped ENNReal

/-- Joint pointwise estimates at Section 8, including the intermediate
unnormalized L³ᐟ² estimate. For the global statement take the whole space
for the observation patch. Masking gives the form used at Section 8. -/
theorem extension_pointwise {d : ℕ} (hd : 3 ≤ d) {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {Bs : Set (Label d)} {V : Set (Vec d)} {p : ℝ},
      3 / 2 ≤ p →
      (obstacleSet Bs)ᶜ.Nonempty →
      (∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
        (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
      (∀ (z : Vec d) (r : ℝ), 0 < r →
        ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
          (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
            (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
              ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad) →
      ∀ u : W1pFunction (V ∩ (obstacleSet Bs)ᶜ) (ENNReal.ofReal p),
        ∀ᵐ x ∂volume, x ∈ interior (obstacleSet Bs) →
          let E := (obstacleSet Bs)ᶜ
          let t := exteriorDepth E x
          let B := euclideanBall x (3 * cZero d * t)
          B ⊆ V →
          let f := fun y => vecEuclideanNorm (u.grad y)
          let N := (ENNReal.ofReal t ^ (2 * (d : ℝ) / 3))⁻¹ *
            eLpNorm f (ENNReal.ofReal (3 / 2)) (volumeOn (B ∩ E))
          let M := centeredBallMaximal (fun y => |(V ∩ E).indicator f y| ^ (3 / 2 : ℝ)) x ^ (2 / 3 : ℝ)
          ENNReal.ofReal (vecEuclideanNorm (classicalGradient (extend Bs u) x)) ≤ C * N ∧
          N ≤ C * M ∧
          ENNReal.ofReal (vecEuclideanNorm (classicalGradient (extend Bs u) x)) ≤ C * M ∧
          ‖extend Bs u x‖ₑ ≤ C * centeredBallMaximal ((V ∩ E).indicator u.toFun) x := by
  obtain ⟨C₁, hC₁, hlocal⟩ := extend_gradient_local hd hθ hP
  obtain ⟨C₂, hC₂, hmax⟩ := observation_norm_le_centered hd
  obtain ⟨C₃, hC₃, hmain⟩ := extend_gradient_maximal hd hθ hP
  obtain ⟨C₄, hC₄, hval⟩ := extend_value_pointwise d hθ
  let C := max (max C₁ C₂) (max C₃ C₄)
  have h₁ : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ _)
  have h₂ : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ _)
  have h₃ : C₃ ≤ C := (le_max_left C₃ C₄).trans (le_max_right _ _)
  have h₄ : C₄ ≤ C := (le_max_right C₃ C₄).trans (le_max_right _ _)
  refine ⟨C, max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hC₁, hC₂⟩, max_lt_iff.mpr ⟨hC₃, hC₄⟩⟩, ?_⟩
  intro Bs V p hp hne hdens hclear u
  let E := (obstacleSet Bs)ᶜ
  filter_upwards [(lipschitzWith_exteriorDepth hne).ae_differentiableAt] with x hdx hx
  dsimp only
  intro hobs
  have hxc : x ∉ closure E := by simpa only [E, closure_compl, notMem_compl_iff] using hx
  let t := exteriorDepth E x
  let B := euclideanBall x (3 * cZero d * t)
  let B' := euclideanBall x (3 * t)
  have ht : 0 < t := exteriorDepth_pos hne hxc
  have hE : MeasurableSet E := isClosed_closure.measurableSet.compl
  have hS : MeasurableSet (B ∩ E) := (isOpen_euclideanBall _ _).measurableSet.inter hE
  have hST : B ∩ E ⊆ V ∩ E := inter_subset_inter_left _ hobs
  have hF := u.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono hST le_rfl)
  have hsub : B' ⊆ B := euclideanBall_mono (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith only [four_thirds_le_cZero hd] : 3 ≤ 3 * cZero d) ht.le)
  have hsub' := hsub.trans hobs
  have hfin := ne_top_of_le_ne_top (volume_euclideanBall_ne_top x (by positivity))
    (measure_mono (inter_subset_left : B' ∩ E ⊆ B'))
  let : IsFiniteMeasure (volumeOn (B' ∩ E)) := isFiniteMeasure_restrict.mpr hfin
  have hui : IntegrableOn u.toFun (B' ∩ E) :=
    (u.memLp.mono_measure (Measure.restrict_mono (inter_subset_inter_left E hsub') le_rfl)).integrable
      (ENNReal.one_le_ofReal.mpr (by linarith only [hp]))
  have hloc := hlocal hp hne hdens hclear hx hdx hobs u
  rw [mul_assoc] at hloc
  exact ⟨hloc.trans (mul_le_mul_left h₁ _),
    (hmax x ht _ hS inter_subset_left hST hF).trans (mul_le_mul_left h₂ _),
    (hmain hp hne hdens hclear hx hdx hobs u).trans (mul_le_mul_left h₃ _),
    (hval hne hdens hx hsub' hui).trans (mul_le_mul_left h₄ _)⟩

end IsotropicDrift.Foundations.ExtensionCore

end
