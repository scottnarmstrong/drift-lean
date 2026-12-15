/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.PotentialAssembly

/-!
# The closed solve-ball support condition

The round homotopy of Section 4 of an earlier version allows the zero-extended current to
touch the wall of the solve ball. The open averaging region stays
strictly inside, and an enclosing larger ball supplies the estimates.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Supported inversion for a current whose support is contained in the
closed round solve ball, with the averaging density strictly inside. -/
theorem supported_closedBall_skewHomotopy_sobolev_bound_of_density {d : ℕ} (hd : 2 ≤ d)
    {c : Vec d} {R : ℝ} (hR : 0 < R) {p : ℝ} (hp : 2 ≤ p)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c (R / 4)) (hθone : ∫ y, θ y = 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {J : Vec d → Vec d}, Measurable J →
        tsupport J ⊆ euclideanClosedBall c R → is_solenoidal J →
        MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume →
        ∃ H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
          sobolevMatrix H = skewHomotopy θ J ∧
          has_column_divergence (sobolevMatrix H) J ∧
          tsupport (sobolevMatrix H) ⊆ euclideanClosedBall c R ∧
          (∀ x i j, sobolevMatrix H x j i = -sobolevMatrix H x i j) ∧
          matrixCoordinateSobolevNorm H ≤ C * eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume := by
  have hR' : 0 < R / 4 := by positivity
  have hsmall : euclideanBall c (R / 4) ⊆ euclideanClosedBall c R := by
    intro x hx
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).2
      (((mem_euclideanBall_iff_vecEuclideanNorm_lt hR').1 hx).le.trans (by linarith))
  have hbig : euclideanClosedBall c R ⊆ euclideanBall c (R + 1) :=
    euclideanClosedBall_subset_euclideanBall hR.le (by linarith)
  obtain ⟨C, hC, h⟩ :=
    supported_skewHomotopy_sobolev_bound_of_density hd
      hsmall (fun _ hy _ hz => (convex_euclideanClosedBall c R).segment_subset (hsmall hy) hz)
      (by positivity) hbig hp hθ hθc hθs hθone
  refine ⟨C, hC, ?_⟩
  intro J hJm hJs hJdiv hJp
  have hJc : HasCompactSupport J :=
    (isCompact_euclideanClosedBall c hR.le).of_isClosed_subset isClosed_closure hJs
  obtain ⟨hdiv, _, hs, hsk, H, hH, hHb⟩ := h hJm hJc hJs hJdiv hJp
  have he : sobolevMatrix H = skewHomotopy θ J := funext fun x => Matrix.ext fun i j => hH i j x
  exact ⟨H, he, he.symm ▸ hdiv, he.symm ▸ hs, he.symm ▸ hsk, hHb⟩

/-- There is a smooth probability density in the inner quarter ball
whose homotopy inverts divergence on the closed solve ball. -/
theorem exists_supported_closedBall_skewHomotopy_sobolev_bound {d : ℕ} (hd : 2 ≤ d)
    {c : Vec d} {R : ℝ} (hR : 0 < R) {p : ℝ} (hp : 2 ≤ p) :
    ∃ θ : Vec d → ℝ, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ euclideanBall c (R / 4) ∧
        (∫ y, θ y) = 1 ∧
      ∀ {J : Vec d → Vec d}, Measurable J →
        tsupport J ⊆ euclideanClosedBall c R → is_solenoidal J →
        MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume →
        ∃ H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
          sobolevMatrix H = skewHomotopy θ J ∧
          has_column_divergence (sobolevMatrix H) J ∧
          tsupport (sobolevMatrix H) ⊆ euclideanClosedBall c R ∧
          (∀ x i j, sobolevMatrix H x j i = -sobolevMatrix H x i j) ∧
          matrixCoordinateSobolevNorm H ≤ C * eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume := by
  obtain ⟨θ, hθ, hθc, hθs, _, hθone⟩ :=
    exists_smooth_probability_density (isOpen_euclideanBall c (R / 4))
      ⟨c, center_mem_euclideanBall c (by positivity)⟩
  obtain ⟨C, hC, h⟩ := supported_closedBall_skewHomotopy_sobolev_bound_of_density hd hR hp
    hθ hθc hθs hθone
  exact ⟨θ, C, hC, hθ, hθc, hθs, hθone, h⟩

end IsotropicDrift.Foundations.DeRham
