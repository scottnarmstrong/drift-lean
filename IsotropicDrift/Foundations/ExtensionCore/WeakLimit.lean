/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.WeakGradientDual
import IsotropicDrift.Foundations.NewtonGreen.GreenPotential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Identifying a weak gradient by bounded distribution pairings

An almost-everywhere limit of regularized averages with uniform
(L^p) derivative bounds has a weak gradient on every ball.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE Set MeasureTheory Filter NeumannForms
open scoped ENNReal Topology

/-- A dominated limit of Sobolev functions with bounded derivative norms
has a Sobolev representative on each ball. The proof passes the bounds
on derivative test pairings to the limit and uses (L^p) duality. -/
theorem exists_w1p_on_ball_of_dominated_limit {d : ℕ} {p : ℝ} (hp : 1 < p)
    {u b : Vec d → ℝ} {w : ℕ → W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p)}
    (hu : MemLp u (ENNReal.ofReal p) volume) (hb : MemLp b (ENNReal.ofReal p) volume)
    {M : ℝ≥0∞} (hM : M < ⊤)
    (hgrad : ∀ n i, eLpNorm (fun x => (w n).grad x i) (ENNReal.ofReal p) volume ≤ M)
    (hdom : ∀ n, ∀ᵐ x ∂volume, ‖w n x‖ ≤ ‖b x‖)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (u x)))
    (z : Vec d) {r : ℝ} (hr : 0 < r) :
    ∃ v : W1pFunction (euclideanBall z r) (ENNReal.ofReal p), v.toFun = u := by
  let B := euclideanBall z r
  let μ := volumeOn B
  let q := p / (p - 1)
  let m := M.toReal
  have hB : IsOpen B := isOpen_euclideanBall z r
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_euclideanBall_ne_top z hr.le)
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hdual : ∀ φ ∈ testSpace z r, ∀ i : Fin d,
      |∫ x in B, u x * pd i φ x| ≤ m * (eLpNorm φ (ENNReal.ofReal q) μ).toReal := by
    intro φ hφ i
    have hφm : MemLp φ (ENNReal.ofReal q) μ := memLp_of_mem_testSpace hφ _ μ
    have hpd : MemLp (pd i φ) (ENNReal.ofReal q) μ :=
      ((hφ.1.pd i).smooth.continuous).memLp_of_hasCompactSupport (hφ.1.pd i).compact
    have hbd : Integrable (fun x => ‖b x‖ * ‖pd i φ x‖) μ :=
      ((hb.mono_measure Measure.restrict_le_self).norm.integrable_mul hpd.norm)
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => w n x * pd i φ x) μ :=
      ((w n).restrict hB (subset_univ B)).memLp.aestronglyMeasurable.mul hpd.aestronglyMeasurable
    have hdc : Tendsto (fun n => ∫ x in B, w n x * pd i φ x) atTop
        (𝓝 (∫ x in B, u x * pd i φ x)) := by
      apply tendsto_integral_of_dominated_convergence (fun x => ‖b x‖ * ‖pd i φ x‖) hmeas hbd
      · intro n
        filter_upwards [ae_restrict_of_ae (hdom n)] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      · exact (ae_restrict_of_ae hlim).mono fun x hx => hx.mul tendsto_const_nhds
    have hbound (n : ℕ) : |∫ x in B, w n x * pd i φ x| ≤
        m * (eLpNorm φ (ENNReal.ofReal q) μ).toReal := by
      have hwn := ((w n).hasWeakGradient.restrict hB (subset_univ B)) i
      have hi := hwn φ hφ.1.smooth hφ.1.compact hφ.2
      change (∫ x in B, w n x * pd i φ x) = -∫ x in B, (w n).grad x i * φ x at hi
      rw [hi, abs_neg]
      have hn : eLpNorm (fun x => (w n).grad x i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal m := by
        rw [ENNReal.ofReal_toReal hM.ne]
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hgrad n i)
      exact NewtonGreen.abs_integral_mul_le_of_eLpNorm hpq.symm hφm hn hm
    exact le_of_tendsto hdc.abs (Eventually.of_forall hbound)
  obtain ⟨v, hv, _⟩ := exists_w1p_of_dual_bound hr hp hm
    (hu.mono_measure (Measure.restrict_le_self (s := B))) hdual
  exact ⟨v, hv⟩

end IsotropicDrift.Foundations.ExtensionCore

end
