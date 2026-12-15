/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.AdditiveEnergy
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.Truncation.ScalarEnergy

/-!
# The weighted energy of a logarithmic test

For the two signed tests in part (ii), the factors h and h⁻¹ cancel in
the weak equation. The resulting identity has the same energy estimate
as the additive truncation.
-/

public section

open PDE MeasureTheory Set Filter Matrix
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

variable {d : ℕ} {U Z Ext G S : Set (Vec d)} {a : Vec d → Mat d} {D : Vec d → Vec d}
  {c B s : ℝ} {h : H1Function U}

private theorem vecDot_zero_right (v : Vec d) : vecDot v 0 = 0 := by
  simp [vecDot]

private theorem cancel_signed_test {a : Mat d} (D v : Vec d) {r s : ℝ}
    (hr : r ≠ 0) (hs : s = 1 ∨ s = -1) :
    vecDot (s • v) (matVecMul (symmPart a) (s • v)) =
        vecDot (matVecMul a (r • v)) (r⁻¹ • v) ∧
      -s * vecDot D (s • v) = -vecDot (r • D) (r⁻¹ • v) ∧
      |s| = 1 := by
  rw [vecDot_matVecMul_symmPart]
  have hr' : r⁻¹ * r = 1 := inv_mul_cancel₀ hr
  have hs' : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · change (s • v) ⬝ᵥ (a *ᵥ (s • v)) = (a *ᵥ (r • v)) ⬝ᵥ (r⁻¹ • v)
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, hs', hr', one_mul, one_mul, dotProduct_comm]
  · change -s * (D ⬝ᵥ (s • v)) = -((r • D) ⬝ᵥ (r⁻¹ • v))
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, hr', one_mul, neg_mul,
      hs']
  · rcases hs with rfl | rfl <;> norm_num

/-- Testing the multiplicative equation bounds the energy of the associated
logarithmic truncation by the weighted drift on its active superlevel set. -/
theorem logarithmic_energy_le (hd : 3 ≤ d) (hfin : volume U ≠ ∞)
    (hZ : MeasurableSet Z) (hExt : MeasurableSet Ext) (hExtU : Ext ⊆ U) (hZU : Z ⊆ U)
    (hGE : G ⊆ Ext) (hGS : G ⊆ S) (hc : 0 < c) (hB : 0 ≤ B)
    (ha : AEMeasurable a (volume.restrict U))
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ v,
      c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (hbound : ∀ᵐ x ∂volume.restrict U, ∀ v,
      vecEuclideanNorm (matVecMul (a x) v) ≤ B * vecEuclideanNorm v)
    (hD : MemLp (fun x => fluxMagnitude (a x) (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
      (volume.restrict Z))
    (hDzero : ∀ᵐ x ∂volume.restrict (Ext \ Z), D x = 0)
    (hpos : ∀ᵐ x ∂volume.restrict U, 0 < h x)
    (hsol : IsWeakDivergenceFormH10SolutionOn a U h 0 (fun x => h x • D x))
    (hs : s = 1 ∨ s = -1) (w p : H10Function U)
    (hwgrad : ∀ᵐ x ∂volume.restrict U, w.grad x =
      G.indicator (fun y => s • ((h y)⁻¹ • h.grad y)) x)
    (hpgrad : ∀ᵐ x ∂volume.restrict U, p.grad x =
      G.indicator (fun y => (h y)⁻¹ • ((h y)⁻¹ • h.grad y)) x) :
    (eLpNorm (fun x => formMagnitude (symmPart (a x)) (w.grad x)) 2 (volume.restrict U)).toReal ≤
      (eLpNorm (fun x => fluxMagnitude (a x) (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict Z)).toReal *
      ((volume.restrict Z) S).toReal ^ (((d : ℝ) - 1) / (2 * d)) := by
  let μ := volume.restrict U
  let ν := volume.restrict Z
  let W := fun x => formMagnitude (symmPart (a x)) (w.grad x)
  let J := fun x => -s * vecDot (D x) (w.grad x)
  have hν : ν ≤ μ := Measure.restrict_mono_set _ hZU
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  have hsub : ν.restrict S ≤ μ := Measure.restrict_le_self.trans hν
  have hgLp := w.toH1Function.gradMemL2
  have hgmeas : AEStronglyMeasurable w.grad μ :=
    (aemeasurable_pi_iff.2 fun i => (hgLp i).aemeasurable).aestronglyMeasurable
  have hW : MemLp W 2 μ := memLp_formMagnitude hB ha hgmeas hgLp.memLp_vecEuclideanNorm
    (hbound.mono fun x hx => hx (w.grad x))
  have htest := hsol p
  have hident : ∀ᵐ x ∂μ,
      W x ^ 2 = vecDot (matVecMul (a x) (h.grad x)) (p.grad x) ∧
      J x = -vecDot (h x • D x) (p.grad x) := by
    filter_upwards [hell, hwgrad, hpgrad, hpos] with x hx hw hp hposx
    have hwq : W x ^ 2 = vecDot (w.grad x) (matVecMul (symmPart (a x)) (w.grad x)) := by
      exact Real.sq_sqrt ((mul_nonneg hc.le (vecNormSq_nonneg _)).trans (hx _))
    by_cases hxG : x ∈ G
    · rw [indicator_of_mem hxG] at hw hp
      let v := (h x)⁻¹ • h.grad x
      have hv : (h x) • v = h.grad x := by
        rw [smul_smul, mul_inv_cancel₀ hposx.ne', one_smul]
      obtain ⟨h₁, h₂, -⟩ := cancel_signed_test (a := a x) (D x) v hposx.ne' hs
      rw [hv] at h₁
      dsimp only [J]
      rw [hwq, hw, hp]
      exact ⟨h₁, h₂⟩
    · rw [indicator_of_notMem hxG] at hw hp
      dsimp only [J]
      rw [hwq, hw, hp]
      refine ⟨?_, ?_⟩
      · rw [vecDot_comm, vecDot_zero_right, vecDot_zero_right]
      · simp only [vecDot_zero_right, mul_zero, neg_zero]
  have hJ : Integrable J μ :=
    htest.1.forcing_integrable.neg.congr (hident.mono fun _ hx => hx.2.symm)
  have hdom : ∀ᵐ x ∂ν.restrict S, J x ≤ fluxMagnitude (a x) (D x) * W x := by
    filter_upwards [ae_mono hsub hell] with x hx
    have hsabs : |-s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    calc
      J x ≤ |J x| := le_abs_self _
      _ = |vecDot (D x) (w.grad x)| := by simp only [J, abs_mul, hsabs, one_mul]
      _ ≤ _ := abs_vecDot_le_formMagnitude (symmPart_posDef hc hx) _ _
  have hJeq : (∫ x, W x ^ 2 ∂μ) = ∫ x, J x ∂μ := by
    calc
      _ = ∫ x in U, vecDot (matVecMul (a x) (h.grad x)) (p.grad x) :=
        integral_congr_ae (hident.mono fun _ hx => hx.1)
      _ = -(∫ x in U, vecDot (h x • D x) (p.grad x)) := by
        simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] using htest.2
      _ = _ := by
        rw [← integral_neg]
        exact integral_congr_ae (hident.mono fun _ hx => hx.2.symm)
  have hJS : ∫ x, J x ∂μ = ∫ x in S, J x ∂ν := by
    have hDzero' : ∀ᵐ x ∂μ, x ∈ Ext \ Z → D x = 0 := by
      apply (ae_restrict_iff' (hExt.diff hZ)).1
      rwa [show μ = volume.restrict U from rfl,
        Measure.restrict_restrict_of_subset (sdiff_subset.trans hExtU)]
    have h1 : ∫ x in Z, J x ∂μ = ∫ x, J x ∂μ := by
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [hDzero', hwgrad] with x hx hw hxZ
      by_cases hxG : x ∈ G
      · have h0 := hx ⟨hGE hxG, hxZ⟩
        dsimp only [J]
        rw [h0, vecDot_comm, vecDot_zero_right, mul_zero]
      · dsimp only [J]
        rw [hw, indicator_of_notMem hxG, vecDot_zero_right, mul_zero]
    have h2 : ∫ x in S, J x ∂ν = ∫ x, J x ∂ν := by
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [ae_mono hν hwgrad] with x hx hxS
      dsimp only [J]
      rw [hx, indicator_of_notMem (fun hg => hxS (hGS hg)), vecDot_zero_right, mul_zero]
    rw [h2]
    change _ = ∫ x, J x ∂volume.restrict Z
    rw [← Measure.restrict_restrict_of_subset hZU, h1]
  exact energy_seminorm_le hd hsub hW hD (hJ.mono_measure hsub)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hdom (hJeq.trans hJS)

end IsotropicDrift.Foundations.Truncation
