/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineLp
public import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2

/-!
# Higher-exponent gradient bounds for the displacement current

Put a bounded solve domain inside one equal-side box. Source
and centre coordinate moments then reduce the current estimate to the
scalar differentiated affine average.
-/

public section

open BoxIntegral MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A bounded set fits in an equal-side box in an enclosing round ball. -/
theorem exists_equalSideBox_of_coord_bounded {d : ℕ} {U : Set (Vec d)} {M : ℝ}
    (hM : 0 ≤ M) (hU : ∀ x ∈ U, ∀ i, |x i| ≤ M) :
    ∃ (I : Box (Fin d)) (ℓ R : ℝ), 0 < R ∧
      (∀ i, I.upper i - I.lower i = ℓ) ∧
      U ⊆ (I : Set (Vec d)) ∧ (I : Set (Vec d)) ⊆ euclideanBall (0 : Vec d) R := by
  let I : Box (Fin d) :=
    ⟨fun _ => -(M + 1), fun _ => M + 1, fun _ => by linarith⟩
  let R := (d : ℝ) * (M + 1) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨I, 2 * (M + 1), R, hR, fun i => by dsimp only [I]; ring, ?_, ?_⟩
  · intro x hx
    rw [Box.mem_coe, Box.mem_def]
    intro i
    have hh := abs_le.mp (hU x hx i)
    exact ⟨by dsimp only [I]; linarith only [hh.1], by dsimp only [I]; linarith only [hh.2]⟩
  · intro x hx
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
    rw [sub_zero]
    have h (i : Fin d) : |x i| ≤ M + 1 := by
      have hi := (Box.mem_def I).mp hx i
      have h₁ : -(M + 1) < x i := hi.1
      have h₂ : x i ≤ M + 1 := hi.2
      exact abs_le.mpr ⟨h₁.le, h₂⟩
    refine (vecEuclideanNorm_le_sum_abs x).trans_lt ?_
    calc
      _ ≤ ∑ _ : Fin d, (M + 1) :=
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
      _ < R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [R]
        linarith

/-- On a bounded domain containing the endpoint segments, every smooth
current coordinate has a uniform first-derivative bound at finite exponents different from two.
The same statement applies to the time weight of the skew homotopy. -/
theorem exists_eLpNorm_classicalGradient_weightedAffineCurrent_le {d : ℕ} (hd : 0 < d)
    {U : Set (Vec d)} (hU : MeasurableSet U) {M : ℝ} (hM : 0 ≤ M)
    (hUM : ∀ x ∈ U, ∀ i, |x i| ≤ M) {p : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ U) (i j : Fin d) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {a : ℝ → ℝ}, Measurable a →
      (∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) →
      ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ U →
      eLpNorm (fun x => classicalGradient (fun y => weightedAffineCurrent a f θ y i) x j)
        (ENNReal.ofReal p) (volumeOn U) ≤ B * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
  obtain ⟨I, ℓ, R, hR, hℓ, hsub, hI⟩ := exists_equalSideBox_of_coord_bounded hM hUM
  let V : Set (Vec d) := I
  let p' := ENNReal.ofReal p
  have hp' : (1 : ℝ≥0∞) ≤ p' := by
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ p)
  let θᵢ (x : Vec d) := θ x * x i
  have hθᵢ : ContDiff ℝ (⊤ : ℕ∞) θᵢ := hθ.mul (contDiff_apply ℝ ℝ i)
  have hθᵢs : tsupport θᵢ ⊆ U := tsupport_mul_subset_left.trans hθs
  obtain ⟨A₁, hA₁, h₁⟩ := exists_eLpNorm_classicalGradient_affineAverage_le hd I hℓ
    hR hI hp hp₂ hθᵢ hθc.mul_right (hθᵢs.trans (hsub.trans hI)) j
  obtain ⟨A₂, hA₂, h₂⟩ := exists_eLpNorm_classicalGradient_affineAverage_le hd I hℓ
    hR hI hp hp₂ hθ hθc (hθs.trans (hsub.trans hI)) j
  refine ⟨A₁ + A₂ * ENNReal.ofReal M, ENNReal.add_ne_top.mpr
    ⟨hA₁, ENNReal.mul_ne_top hA₂ ENNReal.ofReal_ne_top⟩, ?_⟩
  intro a ha ha₁ f hf hfc hfs
  let F (x : Vec d) := f x * x i
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hf.mul (contDiff_apply ℝ ℝ i)
  have hFs : tsupport F ⊆ U := tsupport_mul_subset_left.trans hfs
  let H₁ := affineAverage (Ioc 0 1) a f θᵢ
  let H₂ := affineAverage (Ioc 0 1) a F θ
  have haI := integrableOn_timeWeight measurableSet_Ioc Subset.rfl ha ha₁
  have hS₁ : ContDiff ℝ (⊤ : ℕ∞) H₁ := contDiff_affineAverage_Ioc ha haI hf hfc hθᵢ hθc.mul_right
  have hS₂ : ContDiff ℝ (⊤ : ℕ∞) H₂ := contDiff_affineAverage_Ioc ha haI hF hfc.mul_right hθ hθc
  have hEq (x : Vec d) : classicalGradient (fun y => weightedAffineCurrent a f θ y i) x j =
      classicalGradient H₁ x j - classicalGradient H₂ x j := by
    change fderiv ℝ (H₁ - H₂) x (basisVec j) = _
    rw [fderiv_sub (hS₁.differentiable (by simp) x) (hS₂.differentiable (by simp) x)]
    rfl
  have hL₁ := h₁ ha ha₁ hf hfc (hfs.trans hsub)
  have hL₂ := h₂ ha ha₁ hF hfc.mul_right (hFs.trans hsub)
  have hNorm₁ : eLpNorm f p' (volumeOn V) = eLpNorm f p' (volumeOn U) := by
    rw [← eLpNorm_eq_restrict_of_tsupport_subset I.measurableSet_coe (hfs.trans hsub),
      eLpNorm_eq_restrict_of_tsupport_subset hU hfs]
  have hNorm₂ : eLpNorm F p' (volumeOn V) ≤ ENNReal.ofReal M * eLpNorm f p' (volumeOn U) := by
    rw [← eLpNorm_eq_restrict_of_tsupport_subset I.measurableSet_coe (hFs.trans hsub),
      ← eLpNorm_eq_restrict_of_tsupport_subset hU hfs]
    exact eLpNorm_mul_coord_le hM hUM hf.continuous hfs p' i
  let μ := volumeOn U
  have hμ : μ ≤ volumeOn V := Measure.restrict_mono hsub le_rfl
  simp_rw [hEq]
  calc
    _ ≤ eLpNorm (fun x => classicalGradient H₁ x j) p' μ +
          eLpNorm (fun x => classicalGradient H₂ x j) p' μ := eLpNorm_sub_le hp'
    _ ≤ A₁ * eLpNorm f p' (volumeOn V) + A₂ * eLpNorm F p' (volumeOn V) :=
      add_le_add ((eLpNorm_mono_measure _ hμ).trans hL₁) ((eLpNorm_mono_measure _ hμ).trans hL₂)
    _ ≤ _ := by
      rw [hNorm₁, add_mul, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_right hNorm₂ _)

end IsotropicDrift.Foundations.Bogovskii
