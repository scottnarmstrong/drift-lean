/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.PaddedFlux

/-!
# The padded annulus in the trial of Section 12 of an earlier version

The datum in Section 12 of an earlier version is supported away from both artificial
walls. These radii and the clearance calculation make the exterior
extension estimate of Section 4 of an earlier version applicable to the test on the
intermediate shell once its hypothesis on the read radii is met.
-/

@[expose] public section

open MeasureTheory PDE Set

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- The literal perforated trial domain of Section 12 of an earlier version. -/
def trialAnnulus (z : Vec d) (R : ℝ) (E : Set (Vec d)) : Set (Vec d) :=
  roundAnnulus z (R * (33/20)) (R * (177/100)) ∩ E

/-- The round shell into which the local test extension is needed. -/
def trialPaddedAnnulus (z : Vec d) (R : ℝ) : Set (Vec d) :=
  roundAnnulus z (R * (331/200)) (R * (44/25))

/-- The annular derivative support of the trial cutoff of Section 12 of an earlier version. -/
def trialSourceRegion (z : Vec d) (R : ℝ) (E : Set (Vec d)) : Set (Vec d) :=
  roundAnnulus z (R * (83/50)) (R * (7/4)) ∩ E

/-- A read of radius at most (R/200) from the padded shell stays in
the round shell of the trial. -/
theorem euclideanBall_subset_trialAnnulus_roundPart
    {z x : Vec d} {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (hsR : s ≤ R / 200)
    (hx : x ∈ trialPaddedAnnulus z R) :
    euclideanBall x s ⊆ roundAnnulus z (R * (33/20)) (R * (177/100)) := by
  intro y hy
  have hxy := (mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp hy
  have h1 : vecEuclideanNorm (y - z) ≤ vecEuclideanNorm (y - x) + vecEuclideanNorm (x - z) := by
    rw [show y - z = (y-x) + (x-z) from by abel]
    exact vecEuclideanNorm_add_le _ _
  have h2 : vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (y - x) + vecEuclideanNorm (y - z) := by
    calc
      _ = vecEuclideanNorm ((x-y) + (y-z)) := by congr 1; abel
      _ ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := vecEuclideanNorm_add_le _ _
      _ = _ := by rw [show x-y = -(y-x) from by abel, vecEuclideanNorm_neg]
  change R * (331/200) < vecEuclideanNorm (x-z) ∧
    vecEuclideanNorm (x-z) < R * (44/25) at hx
  change R * (33/20) < vecEuclideanNorm (y-z) ∧
    vecEuclideanNorm (y-z) < R * (177/100)
  exact ⟨by linarith only [hx.1, h2, hxy, hsR], by linarith only [hx.2, h1, hxy, hsR, hR]⟩

/-- The exact Section 12 of an earlier version annular source admits a correcting current
with the full Neumann testing identity and the radius-linear bound,
given the padded instance of the exterior extension of Section 4 of an earlier version. -/
theorem exists_trialAnnulus_flux_of_extension
    (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (R : ℝ), 0 < R →
      ∀ (E : Set (Vec d)) (_ : MeasurableSet E),
      let U := trialAnnulus z R E
      let A := trialPaddedAnnulus z R
      let S := trialSourceRegion z R E
      ∀ (K : ℝ), 0 ≤ K →
      ∀ (extend : H1Function U → H1Function A),
      (∀ v, (extend v).toFun =ᵐ[volumeOn S] v.toFun) →
      (∀ v, Real.sqrt (∫ x in A, vecNormSq ((extend v).grad x)) ≤
        K * Real.sqrt (∫ x in U, vecNormSq (v.grad x))) →
      ∀ {f : Vec d → ℝ} (hf : MemL2On S f), MeanZeroOn S f →
      ∃ w : Vec d → Vec d, ∃ hw : GradMemLpOn U 2 w,
        hw.toHilbertVectorLp ∈ (LinearMap.range
          (h1GradientCLM (U := U)).toLinearMap).topologicalClosure ∧
        Real.sqrt (∫ x in U, vecNormSq (w x)) ≤ C * R * K * ‖hf.toLp f‖ ∧
        ∀ v : H1Function U, (∫ x in U, vecDot (w x) (v.grad x)) = ∫ x in S, f x * v x := by
  obtain ⟨C, hC, h⟩ := exists_flux_of_extension_to_scaled_roundAnnulus hd
    (by norm_num : (0 : ℝ) < 331/200) (by norm_num : (331/200 : ℝ) < 44/25)
  refine ⟨C, hC, fun z R hR E hE => ?_⟩
  let U := trialAnnulus z R E
  let S := trialSourceRegion z R E
  have hS : MeasurableSet S := (isOpen_roundAnnulus ..).measurableSet.inter hE
  have hSU : S ⊆ U := by
    rintro x ⟨⟨hx₁, hx₂⟩, hxE⟩
    exact ⟨⟨by linarith only [hx₁, hR], by linarith only [hx₂, hR]⟩, hxE⟩
  have hSA : S ⊆ trialPaddedAnnulus z R := by
    rintro x ⟨⟨hx₁, hx₂⟩, _⟩
    exact ⟨by linarith only [hx₁, hR], by linarith only [hx₂, hR]⟩
  exact h z R hR U S hS hSU hSA

/-- Whenever the clipped trial geometry has closed gradient range, the
padded current is an actual (H^1) Neumann gradient on that geometry. -/
theorem exists_trialAnnulus_weakSolution_of_extension_of_isClosed_range
    (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (R : ℝ), 0 < R →
      ∀ (E : Set (Vec d)) (_ : MeasurableSet E),
      let U := trialAnnulus z R E
      let A := trialPaddedAnnulus z R
      let S := trialSourceRegion z R E
      IsClosed ((LinearMap.range (h1GradientCLM (U := U)).toLinearMap) :
        Set (HilbertVectorLp U 2)) →
      ∀ (K : ℝ), 0 ≤ K →
      ∀ (extend : H1Function U → H1Function A),
      (∀ v, (extend v).toFun =ᵐ[volumeOn S] v.toFun) →
      (∀ v, Real.sqrt (∫ x in A, vecNormSq ((extend v).grad x)) ≤
        K * Real.sqrt (∫ x in U, vecNormSq (v.grad x))) →
      ∀ {f : Vec d → ℝ} (hf : MemL2On S f), MeanZeroOn S f →
      ∃ u : H1Function U, IsWeakSolution u (S.indicator f) 0 ∧
        Real.sqrt (∫ x in U, vecNormSq (u.grad x)) ≤ C * R * K * ‖hf.toLp f‖ := by
  obtain ⟨C, hC, h⟩ := exists_trialAnnulus_flux_of_extension (d := d) hd
  refine ⟨C, hC, ?_⟩
  intro z R hR E hE
  dsimp only
  let U := trialAnnulus z R E
  let S := trialSourceRegion z R E
  intro hRange K hK extend hEq hGrad f hf hMean
  obtain ⟨w, hw, hcl, hN, hTest⟩ := h z R hR E hE K hK extend hEq hGrad hf hMean
  obtain ⟨u, hu⟩ := exists_h1_gradient_of_isClosed_range hw hRange hcl
  have hS : MeasurableSet S := (isOpen_roundAnnulus ..).measurableSet.inter hE
  have hSU : S ⊆ U := by
    rintro x ⟨⟨hx₁, hx₂⟩, hxE⟩
    exact ⟨⟨by linarith only [hx₁, hR], by linarith only [hx₂, hR]⟩, hxE⟩
  have hN' : (∫ x in U, vecNormSq (u.grad x)) = ∫ x in U, vecNormSq (w x) :=
    integral_congr_ae (hu.mono fun _ he => congrArg vecNormSq he)
  have hf' : MemL2On U (S.indicator f) :=
    ((memLp_indicator_iff_restrict hS).mpr hf).restrict U
  refine ⟨u, ⟨hf', fun _ => MemLp.zero, fun v => ?_⟩, by rwa [hN']⟩
  have he : (∫ x in U, vecDot (u.grad x) (v.grad x)) =
      ∫ x in U, vecDot (w x) (v.grad x) :=
    integral_congr_ae (hu.mono fun x hx => congrArg (vecDot · (v.grad x)) hx)
  have hfEq : (fun x => S.indicator f x * v x) = S.indicator (fun x => f x * v x) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [he, hTest, hfEq, setIntegral_indicator hS, inter_eq_right.mpr hSU]
  simp [vecDot]
  rfl

end IsotropicDrift.Foundations.Neumann
