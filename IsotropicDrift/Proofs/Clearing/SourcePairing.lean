/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
public import PDEFoundation.Sobolev.Trace.Defs
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import PDEFoundation.Sobolev.Trace.Smooth.PullbackBound
import PDEFoundation.Sobolev.Trace.Density.Pieces
public import PDEFoundation.Measure.LpPairingNorm

/-!
# Hölder wall pairing with the value norm restricted to the source region

Used in the annular lift at Section 8 of an earlier version. Sobolev and source-norm
approximation pass the ambient divergence identity to the test.
-/

public section

open MeasureTheory Set PDE Filter IsotropicDrift.Foundations
open scoped ENNReal Topology BigOperators

namespace IsotropicDrift.Construction

variable {d : ℕ} {V : Set (Vec d)}

private theorem tendsto_setIntegral_mul_of_conjugate_eLpNorm
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f u : Vec d → ℝ} {v : ℕ → Vec d → ℝ}
    (hf : MemLpOn V p f) (hu : MemLpOn V q u) (hv : ∀ k, MemLpOn V q (v k))
    (h : Tendsto (fun k => eLpNorm (v k - u) q (volumeOn V)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in V, f x * v k x) atTop (𝓝 (∫ x in V, f x * u x)) := by
  let μ := volumeOn V
  let F := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hf.toLp f)
  have hT : Tendsto (fun k => (hv k).toLp (v k)) atTop (𝓝 (hu.toLp u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv u hu).mpr h
  have hEq {w : Vec d → ℝ} (hw : MemLpOn V q w) :
      F (hw.toLp w) = ∫ x in V, f x * w x := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hw.coeFn_toLp] with x hx hy
    simp only [ContinuousLinearMap.mul_apply', hx, hy]
  have hConv := (F.continuous.tendsto (hu.toLp u)).comp hT
  change Tendsto (fun k => F ((hv k).toLp (v k))) atTop (𝓝 (F (hu.toLp u))) at hConv
  simpa only [hEq] using hConv

/-- Smooth approximation in the Sobolev norm and in the dual source norm
suffices for the ambient divergence identity on a bounded exterior patch. -/
theorem integral_vecDot_grad_eq_of_ambient_negDiv_of_source_approx
    {U B : Set (Vec d)} {h s a b : ℝ}
    (hh : h.HolderConjugate s) (hab : a.HolderConjugate b)
    {J : Vec d → Vec d} {g : Vec d → ℝ}
    (hJ : GradMemLpOn U (ENNReal.ofReal h) J) (hg : MemLpOn B (ENNReal.ofReal a) g)
    (hJzero : ∀ᵐ x ∂volume, x ∉ U → J x = 0)
    (hgzero : ∀ᵐ x ∂volume, x ∉ B → g x = 0)
    (hdiv : DeRham.has_divergence J (-g))
    (u : W1pFunction U (ENNReal.ofReal s)) (hu : MemLpOn B (ENNReal.ofReal b) u.toFun)
    {φ : ℕ → Vec d → ℝ} (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k))
    (hφc : ∀ k, HasCompactSupport (φ k))
    (hnorm : Tendsto (fun k => w1pPairNorm U s (φ k - u.toFun)
      (classicalGradient (φ k) - u.grad)) atTop (𝓝 0))
    (hφT : Tendsto (fun k => eLpNorm (φ k - u.toFun) (ENNReal.ofReal b)
      (volumeOn B)) atTop (𝓝 0)) :
    (∫ x in U, vecDot (J x) (u.grad x)) = ∫ x in B, g x * u x := by
  classical
  let P := ENNReal.ofReal h
  let Q := ENNReal.ofReal s
  let : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.mpr hh.lt.le⟩
  let : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.mpr hh.symm.lt.le⟩
  let : ENNReal.HolderConjugate P Q := hh.ennrealOfReal
  let : Fact (1 ≤ ENNReal.ofReal a) := ⟨ENNReal.one_le_ofReal.mpr hab.lt.le⟩
  let : Fact (1 ≤ ENNReal.ofReal b) := ⟨ENNReal.one_le_ofReal.mpr hab.symm.lt.le⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal a) (ENNReal.ofReal b) := hab.ennrealOfReal
  have hφLp (k : ℕ) : MemLpOn B (ENNReal.ofReal b) (φ k) :=
    ((hφ k).continuous.memLp_of_hasCompactSupport (μ := volume) (hφc k)).restrict B
  have hgrad (k : ℕ) (i : Fin d) :
      MemLpOn U Q (fun x => classicalGradient (φ k) x i) :=
    ((TraceLane.continuous_classicalGradient_apply (hφ k) i).memLp_of_hasCompactSupport
      (μ := volume) ((hφc k).fderiv_apply ℝ (basisVec i))).restrict U
  have hgradT (i : Fin d) : Tendsto
      (fun k => eLpNorm ((fun x => classicalGradient (φ k) x i) - fun x => u.grad x i)
        Q (volumeOn U)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm (fun _ => bot_le) ?_
    intro k
    apply le_trans _ le_add_self
    apply eLpNorm_mono_ae ((hgrad k i).sub (u.gradMemLp i)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact abs_apply_le_vecEuclideanNorm (classicalGradient (φ k) x - u.grad x) i
  have hRight := tendsto_setIntegral_mul_of_conjugate_eLpNorm hg hu hφLp hφT
  have hcoord (i : Fin d) := tendsto_setIntegral_mul_of_conjugate_eLpNorm
    (hJ i) (u.gradMemLp i) (fun k => hgrad k i) (hgradT i)
  have hInt {a b : Vec d → ℝ} (ha : MemLpOn U P a) (hb₀ : MemLpOn U Q b) :
      Integrable (fun x => a x * b x) (volumeOn U) :=
    memLp_one_iff_integrable.mp (ha.fun_mul (r := 1) hb₀)
  have hLeft : Tendsto (fun k => ∫ x in U, vecDot (J x) (classicalGradient (φ k) x)) atTop
      (𝓝 (∫ x in U, vecDot (J x) (u.grad x))) := by
    have hφsum (k : ℕ) : (∫ x in U, vecDot (J x) (classicalGradient (φ k) x)) =
        ∑ i, ∫ x in U, J x i * classicalGradient (φ k) x i := by
      exact integral_finsetSum _ (fun i _ => hInt (hJ i) (hgrad k i))
    have hUsum : (∫ x in U, vecDot (J x) (u.grad x)) =
        ∑ i, ∫ x in U, J x i * u.grad x i :=
      integral_finsetSum _ (fun i _ => hInt (hJ i) (u.gradMemLp i))
    rw [hUsum]
    exact (tendsto_finsetSum _ (fun i _ => hcoord i)).congr (fun k => (hφsum k).symm)
  have hEq (k : ℕ) : (∫ x in U, vecDot (J x) (classicalGradient (φ k) x)) = ∫ x in B, g x * φ k x := by
    let test : WeakTestFunction (univ : Set (Vec d)) := ⟨φ k, hφ k, hφc k, subset_univ _⟩
    have H := hdiv test
    change (∫ x, vecDot (J x) (classicalGradient (φ k) x)) = -(∫ x, (-g) x * φ k x) at H
    simp only [Pi.neg_apply, neg_mul, integral_neg, neg_neg] at H
    have h₁ : ∀ᵐ x ∂volume, x ∉ U → vecDot (J x) (classicalGradient (φ k) x) = 0 := by
      filter_upwards [hJzero] with x hx hu
      rw [hx hu]
      simp [vecDot]
    have h₂ : ∀ᵐ x ∂volume, x ∉ B → g x * φ k x = 0 := by
      filter_upwards [hgzero] with x hx hu
      rw [hx hu, zero_mul]
    exact (setIntegral_eq_integral_of_ae_compl_eq_zero h₁).trans
      (H.trans (setIntegral_eq_integral_of_ae_compl_eq_zero h₂).symm)
  exact tendsto_nhds_unique hLeft (hRight.congr (fun k => (hEq k).symm))

end IsotropicDrift.Construction
