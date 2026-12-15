/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.SupportedValues
public import IsotropicDrift.Foundations.DeRham.RayWeakDerivative
public import PDEFoundation.Sobolev.W1p.Basic
import PDEFoundation.Sobolev.WeakDerivative.Algebra
import PDEFoundation.Sobolev.WeakDerivative.Congruence
import IsotropicDrift.Foundations.DeRham.RayPairing

/-!
# Supported Sobolev skew potentials on star-shaped patches

The local construction gives the entire weak gradient of every entry,
with an equivalent coordinate-sum Sobolev norm.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Sum of the value and weak-derivative norms of all matrix coordinates. -/
@[expose] noncomputable def matrixCoordinateSobolevNorm {d : ℕ} {p : ℝ≥0∞}
    (H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) p) : ℝ≥0∞ :=
  ∑ i, ∑ j, (eLpNorm (H i j).toFun p volume +
    ∑ k, eLpNorm (fun x => (H i j).grad x k) p volume)

private theorem integrable_rayComponent_mul_section {d : ℕ} (hd : 2 ≤ d)
    {θ f : Vec d → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hf : Integrable f) (hfm : Measurable f) (hfc : HasCompactSupport f) (i : Fin d) :
    (∀ᵐ x : Vec d, Integrable (fun z => rayKernel θ x z i * f z)) ∧
      Integrable (rayComponent θ f i) := by
  have h := integrable_rayKernel_pair_and_integral_eq hd
    (hθ.integrable_of_hasCompactSupport hθc) hf hθ.measurable hfm measurable_const hθc hfc
    zero_le_one (fun _ => by simp : ∀ x : Vec d, ‖(1 : ℝ)‖ ≤ 1) i
  refine ⟨by simpa only [mul_one] using h.1, ?_⟩
  change Integrable (fun x => ∫ z, rayKernel θ x z i * f z)
  simpa only [mul_one] using h.2.1

/-- The supported skew operator for any fixed normalized smooth density
has a global (W^{1,p}) bound on the star-shaped patch. -/
theorem supported_skewHomotopy_sobolev_bound_of_density {d : ℕ} (hd : 2 ≤ d)
    {B U : Set (Vec d)} (hBU : B ⊆ U)
    (hseg : ∀ y ∈ B, ∀ z ∈ U, segment ℝ y z ⊆ U)
    {c : Vec d} {R : ℝ} (hR : 0 < R) (hUB : U ⊆ euclideanBall c R)
    {p : ℝ} (hp : 2 ≤ p) {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθB : tsupport θ ⊆ B) (hθone : ∫ y, θ y = 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {J : Vec d → Vec d}, Measurable J →
        HasCompactSupport J → tsupport J ⊆ U → is_solenoidal J →
        MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume →
        has_column_divergence (skewHomotopy θ J) J ∧
        HasCompactSupport (skewHomotopy θ J) ∧ tsupport (skewHomotopy θ J) ⊆ U ∧
        (∀ x i j, skewHomotopy θ J x j i = -skewHomotopy θ J x i j) ∧
        ∃ H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
          (∀ i j x, (H i j).toFun x = skewHomotopy θ J x i j) ∧
          matrixCoordinateSobolevNorm H ≤ C * eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume := by
  classical
  obtain ⟨A, hA, hvalue⟩ :=
    supported_skewHomotopy_value_bound_of_density hd hBU hseg hR hUB hθ.continuous hθc hθB hθone
  have hθR := hθB.trans (hBU.trans hUB)
  have hder (i k : Fin d) := exists_weakDerivative_rayComponent hd hθ hθc hR hθR hp i k
  choose D hD hder using hder
  let C := ∑ i : Fin d, ∑ j : Fin d, (A + ∑ k : Fin d, (D i k + D j k))
  have hC : C < ⊤ := by
    unfold C
    apply ENNReal.sum_lt_top.mpr
    intro i _
    apply ENNReal.sum_lt_top.mpr
    intro j _
    apply ENNReal.add_lt_top.2
    refine ⟨hA, ENNReal.sum_lt_top.mpr ?_⟩
    intro k _
    exact ENNReal.add_lt_top.2 ⟨hD i k, hD j k⟩
  refine ⟨C, hC, ?_⟩
  intro J hJm hJc hJU hdiv hJ
  have hp₁ : 1 ≤ p := by linarith
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁
  obtain ⟨hinv, hHc, hHU, hH⟩ := hvalue hp₁ hJm hJc hJU hdiv hJ
  refine ⟨hinv, hHc, hHU, skewHomotopy_apply_swap θ J, ?_⟩
  let Jc (j : Fin d) (z : Vec d) := J z j
  have hJcm (j : Fin d) : Measurable (Jc j) := (measurable_pi_apply j).comp hJm
  have hJcs (j : Fin d) : tsupport (Jc j) ⊆ tsupport J :=
    closure_mono (fun _ h hz => h (congrFun hz j))
  have hJcc (j : Fin d) : HasCompactSupport (Jc j) :=
    hJc.isCompact.of_isClosed_subset isClosed_closure (hJcs j)
  have hJci (j : Fin d) : Integrable (Jc j) := integrable_coordinate_of_memLp_compact hp₁ hJm hJc hJ j
  have hJcb (j : Fin d) : eLpNorm (Jc j) q volume ≤
      eLpNorm (fun z => vecEuclideanNorm (J z)) q volume := by
    apply eLpNorm_mono_ae (hJcm j).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact abs_apply_le_vecEuclideanNorm _ _
  have hJcp (j : Fin d) : MemLp (Jc j) q volume := (hJcb j).trans_lt hJ.eLpNorm_lt_top
  let T (i j : Fin d) := rayComponent θ (Jc j) i
  have hG (i j k : Fin d) := hder i k (hJcm j) (hJci j) (hJcp j) (hJcc j)
    ((hJcs j).trans (hJU.trans hUB))
  choose G hGp hGb hGw using hG
  have hTi (i j : Fin d) := integrable_rayComponent_mul_section hd hθ.continuous hθc (hJci j)
    (hJcm j) (hJcc j) i
  have hEq (i j : Fin d) : T i j - T j i =ᵐ[volume] fun x => skewHomotopy θ J x i j := by
    filter_upwards [(hTi i j).1, (hTi j i).1] with x hx hy
    exact (integral_sub hx hy).symm
  have hW (i j k : Fin d) : HasWeakPartialDerivOn univ k (T i j) (G i j k) := by
    intro φ hφ hφc _
    simpa only [setIntegral_univ] using hGw i j k φ hφ hφc
  have hW' (i j k : Fin d) : HasWeakPartialDerivOn univ k (fun x => skewHomotopy θ J x i j)
      (G i j k - G j i k) := by
    have hL (a b : Fin d) : LocallyIntegrable (T a b) (volumeOn univ) := by
      simpa only [volumeOn, Measure.restrict_univ] using (hTi a b).2.locallyIntegrable
    have hGL (a b : Fin d) : LocallyIntegrable (G a b k) (volumeOn univ) := by
      simpa only [volumeOn, Measure.restrict_univ] using (hGp a b k).locallyIntegrable hq
    have hh := (hW i j k).sub (hW j i k) (hL i j) (hL j i) (hGL i j) (hGL j i)
    refine hh.congr_value_ae MeasurableSet.univ ?_ ?_ ?_ ?_
    · simpa only [locallyIntegrableOn_univ] using ((hTi i j).2.sub (hTi j i).2).locallyIntegrable
    · simpa only [locallyIntegrableOn_univ] using (hH i j).1.locallyIntegrable hq
    · simpa only [locallyIntegrableOn_univ] using
        ((hGp i j k).sub (hGp j i k)).locallyIntegrable hq
    · simpa only [volumeOn, Measure.restrict_univ] using hEq i j
  let H (i j : Fin d) : W1pFunction (univ : Set (Vec d)) q :=
    { toFun := fun x => skewHomotopy θ J x i j
      grad := fun x k => G i j k x - G j i k x
      memLp := by simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using (hH i j).1
      gradMemLp := fun k => by
        rw [MemLpOn, volumeOn, Measure.restrict_univ]
        change MemLp (G i j k - G j i k) q volume
        exact (hGp i j k).sub (hGp j i k)
      hasWeakGradient := fun k => hW' i j k }
  refine ⟨H, fun _ _ _ => rfl, ?_⟩
  let N := eLpNorm (fun z => vecEuclideanNorm (J z)) q volume
  have hsum (i j k : Fin d) :
      eLpNorm (fun x => (H i j).grad x k) q volume ≤ (D i k + D j k) * N := by
    change eLpNorm (G i j k - G j i k) q volume ≤ _
    rw [add_mul]
    exact (eLpNorm_sub_le hq).trans (add_le_add ((hGb i j k).trans (mul_le_mul_right (hJcb j) _))
      ((hGb j i k).trans (mul_le_mul_right (hJcb i) _)))
  change (∑ i, ∑ j, (eLpNorm (H i j).toFun q volume + ∑ k, eLpNorm (fun x => (H i j).grad x k) q volume)) ≤ C * N
  unfold C
  simp only [Finset.sum_mul, add_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    add_le_add (hH i j).2 (Finset.sum_le_sum fun k _ => by simpa only [add_mul] using hsum i j k)

/-- Supported skew inversion with a global (W^{1,p}) bound on a bounded
patch star-shaped about a nonempty open averaging set. -/
theorem exists_supported_skewHomotopy_sobolev_bound {d : ℕ} (hd : 2 ≤ d)
    {B U : Set (Vec d)} (hB : IsOpen B) (hne : B.Nonempty) (hBU : B ⊆ U)
    (hseg : ∀ y ∈ B, ∀ z ∈ U, segment ℝ y z ⊆ U)
    {c : Vec d} {R : ℝ} (hR : 0 < R) (hUB : U ⊆ euclideanBall c R)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ θ : Vec d → ℝ, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ B ∧ (∫ y, θ y) = 1 ∧
      ∀ {J : Vec d → Vec d}, Measurable J →
        HasCompactSupport J → tsupport J ⊆ U → is_solenoidal J →
        MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume →
        has_column_divergence (skewHomotopy θ J) J ∧
        HasCompactSupport (skewHomotopy θ J) ∧ tsupport (skewHomotopy θ J) ⊆ U ∧
        (∀ x i j, skewHomotopy θ J x j i = -skewHomotopy θ J x i j) ∧
        ∃ H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
          (∀ i j x, (H i j).toFun x = skewHomotopy θ J x i j) ∧
          matrixCoordinateSobolevNorm H ≤ C * eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume := by
  obtain ⟨θ, hθ, hθc, hθB, _, hθone⟩ := exists_smooth_probability_density hB hne
  obtain ⟨C, hC, h⟩ := supported_skewHomotopy_sobolev_bound_of_density hd hBU hseg hR hUB hp
    hθ hθc hθB hθone
  exact ⟨θ, C, hC, hθ, hθc, hθB, hθone, h⟩

/-- The round-ball case uses the ball itself as the averaging set. -/
theorem exists_supported_ball_skewHomotopy_sobolev_bound {d : ℕ} (hd : 2 ≤ d)
    {c : Vec d} {R : ℝ} (hR : 0 < R) {p : ℝ} (hp : 2 ≤ p) :
    ∃ θ : Vec d → ℝ, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ euclideanBall c R ∧
        (∫ y, θ y) = 1 ∧
      ∀ {J : Vec d → Vec d}, Measurable J → HasCompactSupport J →
        tsupport J ⊆ euclideanBall c R → is_solenoidal J →
        MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume →
        has_column_divergence (skewHomotopy θ J) J ∧
        HasCompactSupport (skewHomotopy θ J) ∧ tsupport (skewHomotopy θ J) ⊆ euclideanBall c R ∧
        (∀ x i j, skewHomotopy θ J x j i = -skewHomotopy θ J x i j) ∧
        ∃ H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
          (∀ i j x, (H i j).toFun x = skewHomotopy θ J x i j) ∧
          matrixCoordinateSobolevNorm H ≤ C * eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume :=
  exists_supported_skewHomotopy_sobolev_bound hd (isOpen_euclideanBall c R)
    ⟨c, center_mem_euclideanBall c hR⟩ subset_rfl
    (fun _ hy _ hz => (convex_euclideanBall c R).segment_subset hy hz)
    hR subset_rfl hp

end IsotropicDrift.Foundations.DeRham
