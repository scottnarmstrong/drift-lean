/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.ZeroBoundaryPoincare
public import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Divergence on the zero-boundary Sobolev graph

For passing the compact smooth right inverse to completion.
The graph map sums the diagonal weak derivatives and uses the existing
scalar (L^p) and zero-boundary graph carriers.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Divergence as the continuous linear sum of the diagonal gradient coordinates. -/
@[expose] noncomputable def w10pDivergenceCLM {d : ℕ} {U : Set (Vec d)}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hU : IsOpen U) :
    (Fin d → W10pGraph (p := p) hU) →L[ℝ] ScalarLp U p :=
  ∑ i : Fin d, (hilbertVectorLpCoord U p i).comp
    ((w10pGradientCLM p hU).comp (ContinuousLinearMap.proj i))

/-- The divergence of a graph point is represented by the diagonal
trace of its Euclidean gradient classes. -/
theorem coeFn_w10pDivergenceCLM {d : ℕ} {U : Set (Vec d)}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hU : IsOpen U) (w : Fin d → W10pGraph (p := p) hU) :
    ⇑(w10pDivergenceCLM p hU w) =ᵐ[volumeOn U]
      fun x => ∑ i : Fin d, (w i).1.1.2 x i := by
  let F (i : Fin d) := w10pGradientCLM p hU (w i)
  have hsum := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin d))
    (fun i => hilbertVectorLpCoord U p i (F i))
  have hdiag : ∀ᵐ x ∂volumeOn U, ∀ i : Fin d,
      hilbertVectorLpCoord U p i (F i) x = (w i).1.1.2 x i := by
    rw [ae_all_iff]
    intro i
    exact coeFn_hilbertVectorLpCoord U p i (F i)
  filter_upwards [hsum, hdiag] with x hx hg
  have hpoint : w10pDivergenceCLM p hU w =
      ∑ i : Fin d, hilbertVectorLpCoord U p i (F i) := by
    simp only [w10pDivergenceCLM, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, F]
  rw [hpoint, hx, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hg i)

/-- For representative-level zero-boundary fields, the graph divergence
has exactly the expected almost-everywhere representative. -/
theorem coeFn_w10pDivergenceCLM_h10 {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (w : Fin d → H10Function U) :
    ⇑(w10pDivergenceCLM 2 hU (fun i => (w i).toH10Graph hU)) =ᵐ[volumeOn U]
      fun x => ∑ i : Fin d, (w i).toH1Function.grad x i := by
  let F (i : Fin d) := w10pGradientCLM 2 hU ((w i).toH10Graph hU)
  have hsum := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin d))
    (fun i => hilbertVectorLpCoord U 2 i (F i))
  have hdiag : ∀ᵐ x ∂volumeOn U, ∀ i : Fin d,
      hilbertVectorLpCoord U 2 i (F i) x = (w i).toH1Function.grad x i := by
    rw [ae_all_iff]
    intro i
    have hF : F i = (w i).toH1Function.toW1pFunction.toW1pGraph.1.2 := rfl
    have hGrad : (fun x => F i x i) =ᵐ[volumeOn U]
        fun x => (w i).toH1Function.grad x i := by
      rw [hF]
      exact (w i).toH1Function.toW1pFunction.gradMemLp.coeFn_toHilbertVectorLp_apply i
    filter_upwards [coeFn_hilbertVectorLpCoord U 2 i (F i), hGrad] with x hx hxx
    exact hx.trans hxx
  filter_upwards [hsum, hdiag] with x hx hg
  have hpoint : w10pDivergenceCLM 2 hU (fun i => (w i).toH10Graph hU) =
      ∑ i : Fin d, hilbertVectorLpCoord U 2 i (F i) := by
    simp only [w10pDivergenceCLM, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, F]
  rw [hpoint, hx, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hg i)

/-- The graph divergence is the ambient weak divergence of the zero extension. -/
theorem integral_vecDot_indicator_classicalGradient_eq_neg_integral_divergence
    {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U) (w : Fin d → H10Function U)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x, vecDot (U.indicator (fun y i => w i y) x) (classicalGradient φ x)) =
      -(∫ x in U, w10pDivergenceCLM 2 hU (fun i => (w i).toH10Graph hU) x * φ x) := by
  let W (i : Fin d) := (w i).zeroExtendToH1 isOpen_univ hU (subset_univ U)
  have hval (i : Fin d) (x : Vec d) :
      (U.indicator (fun y i => w i y) x) i = W i x := by
    by_cases hx : x ∈ U <;> simp [W, H10Function.zeroExtendToH1, hx]
  have hintL (i : Fin d) : Integrable (fun x => W i x * classicalGradient φ x i) volume := by
    have hmem : MemLp (fun x => classicalGradient φ x i) 2 volume :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) (basisVec i))
    exact (by simpa only [MemL2On, MemLpOn, volumeOn, Measure.restrict_univ] using (W i).memL2 : MemLp (W i) 2 volume).integrable_mul hmem
  have hφU : MemLp φ 2 (volume.restrict U) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict U
  have hintR (i : Fin d) : Integrable (fun x => (w i).toH1Function.grad x i * φ x)
      (volume.restrict U) := ((w i).toH1Function.gradMemL2 i).integrable_mul hφU
  have htest (i : Fin d) :
      (∫ x, W i x * classicalGradient φ x i) =
        -(∫ x in U, (w i).toH1Function.grad x i * φ x) := by
    have h := (W i).hasWeakGradient i φ hφ hφc (subset_univ _)
    have he : (fun x => (W i).grad x i * φ x) =
        U.indicator (fun x => (w i).toH1Function.grad x i * φ x) := by
      funext x
      by_cases hx : x ∈ U <;> simp [W, H10Function.zeroExtendToH1, hx]
    simpa only [classicalGradient_apply, Measure.restrict_univ, he, integral_indicator hU.measurableSet] using h
  have hrep : (∫ x in U, w10pDivergenceCLM 2 hU (fun i => (w i).toH10Graph hU) x * φ x) =
      ∫ x in U, ∑ i : Fin d, (w i).toH1Function.grad x i * φ x := by
    apply integral_congr_ae
    filter_upwards [coeFn_w10pDivergenceCLM_h10 hU w] with x hx
    rw [hx, Finset.sum_mul]
  simp_rw [vecDot, hval]
  rw [integral_finsetSum _ (fun i _ => hintL i), hrep,
    integral_finsetSum _ (fun i _ => hintR i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => htest i)

end IsotropicDrift.Foundations.Bogovskii
