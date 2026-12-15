/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundLpInverse
public import IsotropicDrift.Foundations.Bogovskii.DivergenceNorms
public import IsotropicDrift.Foundations.Bogovskii.SupportedDivergence
import IsotropicDrift.Foundations.Bogovskii.BallL2Inverse

/-!
# Bogovskiĭ inversion on round domains at every finite exponent above one

The unit templates give the same constants under affine
changes of variables. The (L^2) estimate uses the Hilbert proof;
all other exponents use the differentiated affine kernel estimates.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem hasLpDivergenceEstimate_two_of_h10 {d : ℕ} (hd : 0 < d)
    {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : HasEuclideanDiameterLE V D)
    {C : ℝ} (hC : 0 ≤ C)
    (hsolve : ∀ {f : Vec d → ℝ}, MemLp f 2 (volumeOn U) → (∫ x in U, f x) = 0 →
      ∃ w : Fin d → H10Function U,
        (∀ᵐ x ∂volumeOn U, ∑ i, (w i).grad x i = f x) ∧
        ∀ i j, (eLpNorm (fun x => (w i).grad x j) 2 (volumeOn U)).toReal ≤
          C * (eLpNorm f 2 (volumeOn U)).toReal) :
    hasLpDivergenceEstimate U 2 2 := by
  let A := ENNReal.ofReal C
  let K := ENNReal.ofReal (((2 : ℝ) ^ d + 1) * D)
  refine ⟨A, K * ((d : ℝ≥0∞) * A), ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d)
      ENNReal.ofReal_ne_top), ?_⟩
  intro f hf hm
  obtain ⟨w, hdiv, h⟩ := hsolve hf hm
  let v (i : Fin d) := (w i).toH1Function.toW1pFunction
  have hv (i : Fin d) : (v i).HasSupportedSmoothApproximation := ⟨(w i).supportedSmoothApproximation⟩
  have hgrad (i j : Fin d) :
      eLpNorm (fun x => (v i).grad x j) 2 (volumeOn U) ≤ A * eLpNorm f 2 (volumeOn U) := by
    apply (ENNReal.toReal_le_toReal ((v i).gradMemLp j).eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
    exact h i j
  refine ⟨v, hv, hdiv, hgrad, ?_⟩
  intro i
  have hP := @eLpNorm_le_diameter_mul_sum_gradient_of_supported d hd U V hU hV hUV D 2 hD hdiam (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hP
  have hsum : (∑ j : Fin d, eLpNorm (fun x => (v i).grad x j) 2 (volumeOn U)) ≤
      (d : ℝ≥0∞) * (A * eLpNorm f 2 (volumeOn U)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j _ => hgrad i j : (∑ j : Fin d, _) ≤ ∑ _j : Fin d, _)
  rw [mul_assoc, mul_assoc]
  exact (hP (hv i)).trans (mul_le_mul_right hsum K)

private theorem hasLpDivergenceEstimate_unitBall {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 1 < q) :
    hasLpDivergenceEstimate (euclideanBall (0 : Vec d) 1) (ENNReal.ofReal q) (ENNReal.ofReal q) := by
  let U := euclideanBall (0 : Vec d) 1
  have hU := isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos
  have hUn := euclideanBall_nonempty (0 : Vec d) one_pos
  have hdiam := hasEuclideanDiameterLE_euclideanBall (0 : Vec d) one_pos
  by_cases hq₂ : q = 2
  · subst q
    rw [ENNReal.ofReal_ofNat]
    obtain ⟨C, hC, h⟩ := exists_ball_bogovskii_L2 hd
    refine hasLpDivergenceEstimate_two_of_h10 hd hU.isOpen hU Subset.rfl (by positivity) hdiam hC ?_
    intro f hf hm
    obtain ⟨w, hw, hG, _⟩ := h (0 : Vec d) one_pos hf hm
    exact ⟨w, hw, hG⟩
  · let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    exact hasLpDivergenceEstimate_starShaped_finite hd hq hq₂ le_rfl (Or.inr rfl)
      hU.isOpen hU (show U ⊆ U from Subset.rfl) hUn hdiam (by positivity) hU.isOpen hUn
      Subset.rfl (fun _ hy _ hz => hU.convex.segment_subset hy hz)

private theorem hasLpDivergenceEstimate_unitAnnulus {d : ℕ} (hd : 1 < d) {q : ℝ} (hq : 1 < q)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    hasLpDivergenceEstimate (roundAnnulus (0 : Vec d) a 1) (ENNReal.ofReal q) (ENNReal.ofReal q) := by
  have hB := isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos
  by_cases hq₂ : q = 2
  · subst q
    rw [ENNReal.ofReal_ofNat]
    obtain ⟨C, hC, h⟩ := exists_annular_bogovskii_L2 hd ha₀ ha₁
    refine hasLpDivergenceEstimate_two_of_h10 (by omega) (isOpen_roundAnnulus 0 a 1) hB
      (fun _ hx => (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).mpr hx.2)
      (by positivity) (hasEuclideanDiameterLE_euclideanBall (0 : Vec d) one_pos)
      (C := C.toReal) ENNReal.toReal_nonneg ?_
    intro f hf hm
    have h' := @h (0 : Vec d) 1 one_pos
    rw [one_mul] at h'
    obtain ⟨w, hw, hG⟩ := h' hf hm
    refine ⟨w, hw, fun i j => ?_⟩
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hf.eLpNorm_ne_top) (hG i j)
  · let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    exact hasLpDivergenceEstimate_roundAnnulus_finite hd hq hq₂ le_rfl (Or.inr rfl) 0 ha₀ ha₁

/-- Inversion on arbitrary round balls at every (1<q<infty),
with Euclidean gradient and value bounds and ambient divergence. -/
theorem exists_ball_bogovskii {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 1 < q) :
    let p := ENNReal.ofReal q
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      let U := euclideanBall c R
      ∀ {f : Vec d → ℝ}, MemLp f p (volumeOn U) → (∫ x in U, f x) = 0 →
        ∃ w : Fin d → W1pFunction U p,
          (∀ i, (w i).HasSupportedSmoothApproximation) ∧
          (∀ᵐ x ∂volumeOn U, ∑ i, (w i).grad x i = f x) ∧
          (eLpNorm (fun x => vecEuclideanNorm (fun i => vecEuclideanNorm ((w i).grad x))) p (volumeOn U) ≤
            C * eLpNorm f p (volumeOn U)) ∧
          (eLpNorm (fun x => vecEuclideanNorm (fun i => w i x)) p (volumeOn U) ≤
            (ENNReal.ofReal R * C) * eLpNorm f p (volumeOn U)) ∧
          ∀ {φ : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            (∫ x, vecDot (U.indicator (fun y i => w i y) x) (classicalGradient φ x)) =
              -(∫ x in U, f x * φ x) := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  let U₀ := euclideanBall (0 : Vec d) 1
  obtain ⟨A, B, hA, hB, h⟩ := hasLpDivergenceEstimate_affine (hasLpDivergenceEstimate_unitBall hd hq)
  let C := (d : ℝ≥0∞) * ((d : ℝ≥0∞) * A + B)
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.natCast_ne_top d)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hA, hB⟩), ?_⟩
  intro c R hR U f hf hm
  have h' := @h c R hR
  change (∀ {f : Vec d → ℝ}, MemLp f _ (volumeOn (translateSet c (R • U₀))) → _) at h'
  dsimp only [U₀] at h'
  rw [DGNM.translateSet_smul_euclideanBall c hR, mul_one] at h'
  obtain ⟨w, hw, hdv, hg, hval⟩ := h' hf hm
  have hU := isOpenBoundedConvexDomain_euclideanBall c hR
  refine ⟨w, hw, hdv, ?_, ?_,
    fun hφ hφc => integral_vecDot_indicator_classicalGradient_of_supported_divergence hU.isOpen w hw hdv hφ hφc⟩
  · have hgrad := (divergenceLift_euclidean_estimates hd hU.isOpen hU Subset.rfl
      (by positivity) (hasEuclideanDiameterLE_euclideanBall c hR) hq hw hg).1
    rw [← mul_assoc] at hgrad
    refine hgrad.trans (mul_le_mul_left ?_ _)
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_right (le_self_add : (d : ℝ≥0∞) * A ≤ (d : ℝ≥0∞) * A + B) _
  · refine (eLpNorm_vecEuclideanNorm_le_sum Fact.out (fun i => (w i).memLp.aestronglyMeasurable)).trans ?_
    calc
      _ ≤ ∑ _i : Fin d, (ENNReal.ofReal R * B) * eLpNorm f p (volumeOn U) :=
        Finset.sum_le_sum fun i _ => hval i
      _ = (ENNReal.ofReal R * ((d : ℝ≥0∞) * B)) * eLpNorm f p (volumeOn U) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ac_rfl
      _ ≤ _ := by
        have hB' : (d : ℝ≥0∞) * B ≤ C :=
          mul_le_mul_right (le_add_self : B ≤ (d : ℝ≥0∞) * A + B) _
        exact mul_le_mul_left (mul_le_mul_right hB' _) _

/-- Inversion on arbitrary fixed-ratio round annuli at every (1<q<infty),
with Euclidean gradient and value bounds and ambient divergence. -/
theorem exists_annular_bogovskii {d : ℕ} (hd : 1 < d) {q : ℝ} (hq : 1 < q)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    let p := ENNReal.ofReal q
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      let U := roundAnnulus c (R * a) R
      ∀ {f : Vec d → ℝ}, MemLp f p (volumeOn U) → (∫ x in U, f x) = 0 →
        ∃ w : Fin d → W1pFunction U p,
          (∀ i, (w i).HasSupportedSmoothApproximation) ∧
          (∀ᵐ x ∂volumeOn U, ∑ i, (w i).grad x i = f x) ∧
          (eLpNorm (fun x => vecEuclideanNorm (fun i => vecEuclideanNorm ((w i).grad x))) p (volumeOn U) ≤
            C * eLpNorm f p (volumeOn U)) ∧
          (eLpNorm (fun x => vecEuclideanNorm (fun i => w i x)) p (volumeOn U) ≤
            (ENNReal.ofReal R * C) * eLpNorm f p (volumeOn U)) ∧
          ∀ {φ : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            (∫ x, vecDot (U.indicator (fun y i => w i y) x) (classicalGradient φ x)) =
              -(∫ x in U, f x * φ x) := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨A, B, hA, hB, h⟩ := hasLpDivergenceEstimate_affine (hasLpDivergenceEstimate_unitAnnulus hd hq ha₀ ha₁)
  let C := (d : ℝ≥0∞) * ((d : ℝ≥0∞) * A + B)
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.natCast_ne_top d)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hA, hB⟩), ?_⟩
  intro c R hR U f hf hm
  have h' := @h c R hR
  rw [affineImage_roundAnnulus c hR a] at h'
  obtain ⟨w, hw, hdv, hg, hval⟩ := h' hf hm
  have hU := isOpen_roundAnnulus c (R * a) R
  have hV := isOpenBoundedConvexDomain_euclideanBall c hR
  have hUV : U ⊆ euclideanBall c R := fun _ hx => (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr hx.2
  refine ⟨w, hw, hdv, ?_, ?_,
    fun hφ hφc => integral_vecDot_indicator_classicalGradient_of_supported_divergence hU w hw hdv hφ hφc⟩
  · have hgrad := (divergenceLift_euclidean_estimates (by omega) hU hV hUV
      (by positivity) (hasEuclideanDiameterLE_euclideanBall c hR) hq hw hg).1
    rw [← mul_assoc] at hgrad
    refine hgrad.trans (mul_le_mul_left ?_ _)
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_right (le_self_add : (d : ℝ≥0∞) * A ≤ (d : ℝ≥0∞) * A + B) _
  · refine (eLpNorm_vecEuclideanNorm_le_sum Fact.out (fun i => (w i).memLp.aestronglyMeasurable)).trans ?_
    calc
      _ ≤ ∑ _i : Fin d, (ENNReal.ofReal R * B) * eLpNorm f p (volumeOn U) :=
        Finset.sum_le_sum fun i _ => hval i
      _ = (ENNReal.ofReal R * ((d : ℝ≥0∞) * B)) * eLpNorm f p (volumeOn U) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ac_rfl
      _ ≤ _ := by
        have hB' : (d : ℝ≥0∞) * B ≤ C :=
          mul_le_mul_right (le_add_self : B ≤ (d : ℝ≥0∞) * A + B) _
        exact mul_le_mul_left (mul_le_mul_right hB' _) _

end IsotropicDrift.Foundations.Bogovskii
