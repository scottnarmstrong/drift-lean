/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.StarShapedLpInverse
public import IsotropicDrift.Foundations.Bogovskii.LpPatchJoin
public import IsotropicDrift.Foundations.Bogovskii.ZeroBoundaryRepresentative

/-!
# Native representatives for local (L^p) divergence inversion

Read the continuous operator in the zero-boundary graph as
a field with the original weak derivatives and a supported smooth
approximation in the same exponent.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Every coordinate of the weak gradient is bounded by the Sobolev graph norm. -/
theorem gradCoord_eLpNorm_toReal_le_graph {d : ℕ} {U : Set (Vec d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1pFunction U p) (j : Fin d) :
    (eLpNorm (fun x => u.grad x j) p (volumeOn U)).toReal ≤ ‖u.toW1pGraph‖ := by
  let W := u.toW1pGraph.1.2
  have hW : (fun x => W x j) =ᵐ[volumeOn U] fun x => u.grad x j :=
    u.coeFn_toW1pGraph_snd_apply j
  have hm : AEStronglyMeasurable (fun x => W x j) (volumeOn U) :=
    (u.gradMemLp j).aestronglyMeasurable.congr hW.symm
  rw [← eLpNorm_congr_ae hW]
  have hle : eLpNorm (fun x => W x j) p (volumeOn U) ≤ eLpNorm W p (volumeOn U) := by
    apply eLpNorm_mono hm
    intro x
    rw [Real.norm_eq_abs, HilbertVec.norm_eq_vecEuclideanNorm]
    exact abs_apply_le_vecEuclideanNorm _ _
  refine (ENNReal.toReal_mono (Lp.memLp W).eLpNorm_ne_top hle).trans ?_
  rw [← Lp.norm_def]
  exact norm_snd_le _

/-- A bounded star-shaped patch has the mean-zero divergence inverse
in representative-level (W^{1,p}_0) at finite exponents different
from two, with a separate value norm at the selected exponent. -/
theorem hasLpDivergenceEstimate_starShaped_finite {d : ℕ} (hd : 0 < d)
    {U V B : Set (Vec d)} {D q : ℝ} (hq : 1 < q) (hq₂ : q ≠ 2)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrp : r ≤ ENNReal.ofReal q) (hr : r = 2 ∨ r = ENNReal.ofReal q)
    (hU : IsOpen U) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V) (hVn : V.Nonempty)
    (hdiam : HasEuclideanDiameterLE V D) (hD : 0 ≤ D)
    (hB : IsOpen B) (hBn : B.Nonempty) (hBU : B ⊆ U)
    (hseg : ∀ y ∈ B, ∀ z ∈ U, segment ℝ y z ⊆ U) :
    hasLpDivergenceEstimate U (ENNReal.ofReal q) r := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  obtain ⟨θ, _, C, C₂, T, hC, _, hT⟩ :=
    exists_bogovskiiCLM_starShaped_finite hd hq hq₂ hrp hr hU hV hUV hVn hdiam hD hB hBn hBU hseg
  refine ⟨ENNReal.ofReal C, C₂.toNNReal, ENNReal.ofReal_ne_top, ENNReal.coe_ne_top, ?_⟩
  intro f hf hm
  let F := hf.toLp f
  have hFm : (∫ x in U, F x) = 0 := (integral_congr_ae hf.coeFn_toLp).trans hm
  have hdiv : w10pDivergenceCLM p hU (T F) = F := by
    rw [(hT F).1, hFm, zero_smul, sub_zero]
  choose w hwA hw using fun i => exists_w10pGraphRepresentative hU (T F i)
  refine ⟨w, hwA, ?_, ?_, ?_⟩
  · have he := coeFn_w10pDivergenceCLM p hU (T F)
    rw [hdiv] at he
    have hg (i : Fin d) : (fun x => (T F i).1.1.2 x i) =ᵐ[volumeOn U] fun x => (w i).grad x i := by
      rw [← hw i]
      exact (w i).coeFn_toW1pGraph_snd_apply i
    filter_upwards [he, hf.coeFn_toLp, ae_all_iff.mpr hg] with x hx hfx hgrad
    rw [← hfx, hx]
    exact Finset.sum_congr rfl (fun i _ => (hgrad i).symm)
  · intro i j
    have hf' : ‖F‖ = (eLpNorm f p (volumeOn U)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
    have H₁ := gradCoord_eLpNorm_toReal_le_graph (w i) j
    rw [hw i] at H₁
    have H := H₁.trans ((norm_le_pi_norm (T F) i).trans (hT F).2.1)
    rw [hf'] at H
    have hfinite := ((w i).gradMemLp j).eLpNorm_ne_top
    apply (ENNReal.toReal_le_toReal hfinite (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)).mp
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using H

  · intro i
    have hvalue : (⇑(w10pValueCLM hU p (T F i)) : Vec d → ℝ) =ᵐ[volumeOn U] w i := by
      rw [w10pValueCLM_apply]
      change (⇑((T F i).1.1.1) : Vec d → ℝ) =ᵐ[volumeOn U] w i
      rw [← hw i]
      exact (w i).coeFn_toW1pGraph_fst
    rw [← eLpNorm_congr_ae hvalue, ← eLpNorm_congr_ae hf.coeFn_toLp]
    exact (hT F).2.2 i

end IsotropicDrift.Foundations.Bogovskii
