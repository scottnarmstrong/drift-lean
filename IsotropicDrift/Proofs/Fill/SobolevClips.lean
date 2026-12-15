/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.ChainRule
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded Sobolev clips

Bounded interval clips preserve the weak-gradient bound and eventually
agree with each point value. These facts transfer a Poincaré estimate
from higher-integrability functions to a function with only its weak
gradient known to have the higher integrability.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

private def fillClip (n : ℕ) (t : ℝ) : ℝ :=
  min (max t (-(n : ℝ))) n

private theorem fillClip_lip (n : ℕ) : LipschitzWith 1 (fillClip n) :=
  (LipschitzWith.id.max_const (-(n : ℝ))).min_const n

/-- Clip a square-integrable Sobolev function to `[-n,n]`. -/
noncomputable def fillClipH1 (hU : IsOpen U) (hfin : volume U ≠ ∞)
    (u : H1Function U) (n : ℕ) : H1Function U :=
  Foundations.SobolevAdapt.compLipschitz hU u (fillClip_lip n) (Or.inr hfin)

/-- The clipped values are bounded by the truncation level and by the
absolute value of the corresponding original representative. -/
theorem fillClipH1_abs_le (hU : IsOpen U) (hfin : volume U ≠ ∞)
    (u : H1Function U) (n : ℕ) (x : Vec d) :
    |fillClipH1 hU hfin u n x| ≤ n ∧ |fillClipH1 hU hfin u n x| ≤ |u x| := by
  change |min (max (u x) (-(n : ℝ))) n| ≤ n ∧ |min (max (u x) (-(n : ℝ))) n| ≤ |u x|
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩, ?_⟩
  apply abs_le.mpr
  exact ⟨le_min ((neg_abs_le _).trans (le_max_left _ _)) ((neg_nonpos.mpr (abs_nonneg _)).trans hn),
    (min_le_left _ _).trans (max_le (le_abs_self _) ((neg_nonpos.mpr hn).trans (abs_nonneg _)))⟩

/-- The Euclidean weak gradient of the clip is pointwise bounded by the
Euclidean weak gradient of the original function. -/
theorem fillClipH1_grad_le (hU : IsOpen U) (hfin : volume U ≠ ∞) (u : H1Function U)
    (n : ℕ) (x : Vec d) :
    vecEuclideanNorm ((fillClipH1 hU hfin u n).grad x) ≤ vecEuclideanNorm (u.grad x) := by
  change vecEuclideanNorm (deriv (fillClip n) (u x) • u.grad x) ≤ _
  rw [vecEuclideanNorm_smul]
  have h := norm_deriv_le_of_lipschitz (x₀ := u x) (fillClip_lip n)
  rw [Real.norm_eq_abs, NNReal.coe_one] at h
  exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) h

/-- Each point value eventually agrees exactly with its clip. -/
theorem fillClipH1_eventually_eq (hU : IsOpen U) (hfin : volume U ≠ ∞)
    (u : H1Function U) (x : Vec d) :
    (fun n : ℕ => fillClipH1 hU hfin u n x) =ᶠ[atTop] fun _ => u x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |u x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := hN.le.trans (Nat.cast_le.mpr hn)
  change min (max (u x) (-(n : ℝ))) n = u x
  rw [max_eq_left (abs_le.mp h).1, min_eq_left (abs_le.mp h).2]

/-- Every clip has the target Sobolev exponent if the original gradient
has it. -/
@[expose] noncomputable def fillClipW1p (hU : IsOpen U) (hfin : volume U ≠ ∞)
    (u : H1Function U) {p : ℝ≥0∞} (hG : GradMemLpOn U p u.grad) (n : ℕ) :
    W1pFunction U p := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  let v := fillClipH1 hU hfin u n
  refine ⟨v, v.grad, ?_, ?_, v.hasWeakGradient⟩
  · apply (memLp_top_of_bound v.memL2.aestronglyMeasurable (n : ℝ) ?_).mono_exponent le_top
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (fillClipH1_abs_le hU hfin u n x).1
  · intro i
    apply hG.memLp_vecEuclideanNorm.mono' (v.gradMemL2 i).aestronglyMeasurable
    exact Eventually.of_forall fun x =>
      (by simpa only [Real.norm_eq_abs] using abs_apply_le_vecEuclideanNorm (v.grad x) i :
        ‖v.grad x i‖ ≤ vecEuclideanNorm (v.grad x)).trans (fillClipH1_grad_le hU hfin u n x)

/-- A centered (L^p) Poincaré estimate upgrades the scalar integrability
of a square-integrable Sobolev function whose gradient lies in (L^p). -/
theorem fillMemLp_of_poincare (hU : IsOpen U) (hfin : volume U ≠ ∞)
    (u : H1Function U) {p : ℝ≥0∞}
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hP : ∀ n, eLpNorm (fun x => fillClipH1 hU hfin u n x -
      integralAverage U (fillClipH1 hU hfin u n)) p (volumeOn U) ≤ B) :
    MemLp u.toFun p (volumeOn U) := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  let v := fillClipH1 hU hfin u
  have hm (n : ℕ) : AEStronglyMeasurable (v n).toFun (volumeOn U) :=
    (v n).memL2.aestronglyMeasurable
  have hu := u.memL2.integrable (by norm_num)
  have hpt (x : Vec d) : Tendsto (fun n => v n x) atTop (𝓝 (u x)) :=
    tendsto_const_nhds.congr' (fillClipH1_eventually_eq hU hfin u x).symm
  have hMean : Tendsto (fun n => integralAverage U (v n)) atTop (𝓝 (integralAverage U u)) := by
    unfold integralAverage
    apply Tendsto.const_mul
    apply tendsto_integral_of_dominated_convergence (fun x => |u x|)
    · exact hm
    · exact hu.abs
    · exact fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (fillClipH1_abs_le hU hfin u n x).2
    · exact Eventually.of_forall hpt
  have hMeas (n : ℕ) :
      AEStronglyMeasurable (fun x => v n x - integralAverage U (v n)) (volumeOn U) :=
    (hm n).sub aestronglyMeasurable_const
  have hLim : ∀ᵐ x ∂volumeOn U, Tendsto (fun n => v n x - integralAverage U (v n))
      atTop (𝓝 (u x - integralAverage U u)) :=
    Eventually.of_forall fun x => (hpt x).sub hMean
  have hF : MemLp (fun x => u x - integralAverage U u) p (volumeOn U) := by
    have hMeasU : AEStronglyMeasurable (fun x => u x - integralAverage U u) (volumeOn U) :=
      u.memL2.aestronglyMeasurable.sub aestronglyMeasurable_const
    refine ((Lp.eLpNorm_lim_le_liminf_eLpNorm hMeas _ hMeasU hLim).trans_lt
      (lt_of_le_of_lt ?_ hB.lt_top))
    exact liminf_le_of_frequently_le' (Frequently.of_forall hP)
  have h := hF.add (memLp_const (integralAverage U u) (p := p) (μ := volumeOn U))
  convert h using 1
  funext x
  exact (sub_add_cancel _ _).symm

end IsotropicDrift.Construction

end
