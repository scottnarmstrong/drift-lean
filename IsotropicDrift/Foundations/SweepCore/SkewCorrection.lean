/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.Homotopy
public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
import IsotropicDrift.Foundations.SweepCore.ZeroExtension

/-!
# Skew potentials of the one-ball corrections

The fixed mass-one radial density in Section 8 can be taken to be the
existing radial mollifier at radius (1/8). The outward homotopy
then produces (Q_\gamma) in Section 8, with zero extension to
the active union.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE Bogovskii DeRham NewtonGreen IsotropicDrift.Construction

variable {d : ℕ}

/-- The fixed choice of density in Section 8 is smooth, has unit mass,
and is supported strictly inside the quarter ball. -/
theorem sweep_radialDensity_spec (d : ℕ) :
    let φ := radialMollifier (d := d) (1 / 8)
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ euclideanBall 0 (1 / 4) ∧ (∫ x, φ x) = 1 := by
  intro φ
  have ht : tsupport φ = euclideanClosedBall 0 (1 / 8) :=
    tsupport_radialMollifier_eq_closedBall d (by norm_num)
  refine ⟨contDiff_radialMollifier d _, hasCompactSupport_radialMollifier d (by norm_num),
    ht ▸ euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num),
    integral_radialMollifier d (by norm_num)⟩

/-- The actual outward potential of (H_\gamma) has zero trace in the
sweep ball and in any enclosing open set, and its zero-extended weak
gradients recover the current on the ambient space (Section 8). -/
theorem sweep_round_correction (hd : 2 ≤ d) (c : Vec d) {R : ℝ} (hR : 0 < R)
    {H : Vec d → Vec d} (hH : VecMemLp (2 * d : ℕ) (euclideanBall c R) H)
    (hHs : is_solenoidal H) (hH₀ : ∀ x ∉ euclideanBall c R, H x = 0) :
    let U := euclideanBall c R
    let θ := scaledRoundDensity c R (radialMollifier (d := d) (1 / 8))
    let Q := roundHomotopy c R θ H
    Continuous Q ∧ (∀ x, IsSkew (Q x)) ∧ (∀ x ∉ U, Q x = 0) ∧
      ∃ D : Fin d → Fin d → Vec d → Vec d,
        (∀ V : Set (Vec d), IsOpen V → U ⊆ V →
          IsW10pMat (2 * d : ℕ) V Q D ∧ IsW1pMat (2 * d : ℕ) V Q D) ∧
        colDiv D =ᵐ[volume] H ∧ (∀ i j x, x ∉ U → D i j x = 0) := by
  intro U θ Q
  obtain ⟨hθ, hθc, hθs, hθ₁⟩ := sweep_radialDensity_spec d
  have hθs' : tsupport (radialMollifier (d := d) (1 / 8)) ⊆ euclideanBall 0 1 :=
    hθs.trans (euclideanBall_mono (by norm_num) (by norm_num))
  have hInd : U.indicator H = H := by
    funext x
    by_cases h : x ∈ U
    · exact indicator_of_mem h H
    · rw [indicator_of_notMem h, hH₀ x h]
  have hSol : is_solenoidal (U.indicator H) := by rwa [hInd]
  obtain ⟨hQcont, D, _, hQ₀, hSk, hDiv⟩ :=
    roundHomotopy_sobolev_div hd hθ hθc hθs' hθ₁ c hR hH hSol
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) :=
    by exact_mod_cast (show 1 ≤ 2 * d by omega)
  let : Fact (1 ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨hp⟩
  let D₀ := fun i j => U.indicator (D i j)
  refine ⟨hQcont, hSk, ?_, D₀, ?_, ?_, fun i j x hx => indicator_of_notMem hx _⟩
  · intro x hx
    ext i j
    exact (hQ₀ i j).2.1 x hx
  · intro V hV hUV
    exact isW10pMat_zeroExtend (isOpen_euclideanBall c R) hV hUV hQ₀
  · change colDiv (fun i j => U.indicator (D i j)) =ᵐ[volume] H
    rw [colDiv_indicator]
    have hAE := (ae_restrict_iff' (measurableSet_euclideanBall c R)).mp hDiv
    filter_upwards [hAE] with x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
      exact hx hxU
    · rw [indicator_of_notMem hxU, hH₀ x hxU]

end IsotropicDrift.Foundations.SweepCore
