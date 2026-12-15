/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.ClosedBall
public import IsotropicDrift.Foundations.DeRham.InteriorZeroBoundary
public import IsotropicDrift.Foundations.DeRham.DilationContinuity
import PDEFoundation.Sobolev.W1p.Affine
import PDEFoundation.Sobolev.Trace.Density.Translation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Zero boundary of a global Sobolev function supported in a closed solve ball

This is the inward dilation argument in Section 4 of an earlier version, used for the
round supported homotopy in the skew-potential construction.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

namespace IsotropicDrift.Foundations.DeRham

open PDE

private noncomputable def translateWhole {d : ℕ} {q : ℝ≥0∞}
    (u : W1pFunction (univ : Set (Vec d)) q) (z : Vec d) :
    W1pFunction (univ : Set (Vec d)) q :=
  (u.translate z).restrict isOpen_univ (fun _ _ => mem_translateSet_iff_sub_mem.mpr (mem_univ _))

private noncomputable def dilateWhole {d : ℕ} {q : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (u : W1pFunction (univ : Set (Vec d)) q) : W1pFunction (univ : Set (Vec d)) q :=
  (u.dilate ha).restrict isOpen_univ (by rw [smul_set_univ₀ ha.ne'])

private noncomputable def dilateAround {d : ℕ} {q : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (c : Vec d) (u : W1pFunction (univ : Set (Vec d)) q) :
    W1pFunction (univ : Set (Vec d)) q :=
  translateWhole (dilateWhole ha (translateWhole u (-c))) c

private theorem dilateAround_value {d : ℕ} {q : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (c : Vec d) (u : W1pFunction (univ : Set (Vec d)) q) (x : Vec d) :
    (dilateAround ha c u).toFun x = a * u.toFun (a⁻¹ • (x - c) + c) := by
  change a * u.toFun (a⁻¹ • (x - c) - (-c)) = _
  rw [sub_neg_eq_add]

private theorem dilateAround_gradient {d : ℕ} {q : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (c : Vec d) (u : W1pFunction (univ : Set (Vec d)) q) (x : Vec d) :
    (dilateAround ha c u).grad x = u.grad (a⁻¹ • (x - c) + c) := by
  change u.grad (a⁻¹ • (x - c) - (-c)) = _
  rw [sub_neg_eq_add]

private theorem tendsto_eLpNorm_comp_dilationAround_sub {d : ℕ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqt : q ≠ ⊤) {f : Vec d → ℝ} (hf : MemLp f q volume)
    (c : Vec d) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    (haL : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => f ((a n)⁻¹ • (x - c) + c) - f x) q volume)
      atTop (𝓝 0) := by
  let g : Vec d → ℝ := fun x => f (x + c)
  have hg : MemLp g q volume := hf.comp_measurePreserving (measurePreserving_add_right volume c)
  apply (tendsto_eLpNorm_comp_inv_smul_sub hq hqt hg ha ha₁ haL).congr
  intro n
  let G : Vec d → ℝ := fun x => g ((a n)⁻¹ • x) - g x
  have hG : AEStronglyMeasurable G volume :=
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((volume : Measure (Vec d)).quasiMeasurePreserving_smul (inv_ne_zero (ha n).ne'))).sub hg.aestronglyMeasurable
  have he (x : Vec d) : G (x + (-c)) = f ((a n)⁻¹ • (x - c) + c) - f x := by
    simp only [G, g, ← sub_eq_add_neg, sub_add_cancel]
  simpa only [he] using (TraceLane.eLpNorm_comp_add_right (q := q) hG (-c)).symm

private theorem tendsto_eLpNorm_amplitude_dilationAround_sub {d : ℕ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqt : q ≠ ⊤) {f : Vec d → ℝ} (hf : MemLp f q volume)
    (c : Vec d) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    (haL : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => a n * f ((a n)⁻¹ • (x - c) + c) - f x) q volume)
      atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_comp_dilationAround_sub hq hqt hf c ha ha₁ haL
  let N := eLpNorm f q volume
  have ha0 : Tendsto (fun n => ‖a n - 1‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, enorm_zero] using
      (continuous_enorm.tendsto (0 : ℝ)).comp (by simpa only [sub_self] using haL.sub_const (1 : ℝ))
  have hh := h.add (ENNReal.Tendsto.mul_const ha0 (Or.inr hf.eLpNorm_lt_top.ne))
  rw [zero_mul, add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le) ?_
  intro n
  let G : Vec d → ℝ := fun x => f ((a n)⁻¹ • (x - c) + c) - f x
  have he : (fun x => a n * f ((a n)⁻¹ • (x - c) + c) - f x) =
      a n • G + (a n - 1) • f := by
    funext x
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change eLpNorm (fun x => a n * f ((a n)⁻¹ • (x - c) + c) - f x) q volume ≤
    eLpNorm G q volume + ‖a n - 1‖ₑ * N
  rw [he]
  refine (eLpNorm_add_le hq).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul]
  exact add_le_add_left (mul_le_of_le_one_left' (by
    rw [Real.enorm_eq_ofReal (ha n).le]
    exact ENNReal.ofReal_le_one.mpr (ha₁ n))) _

/-- A whole-space Sobolev function supported in a closed round ball
restricts to the zero-boundary Sobolev graph of its open ball. -/
theorem restrict_mem_w10pGraph_of_closedBall_support {d : ℕ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqt : q ≠ ⊤) [Fact (1 ≤ q)]
    {c : Vec d} {R : ℝ} (hR : 0 < R)
    (u : W1pFunction (univ : Set (Vec d)) q) (hu : tsupport u.toFun ⊆ euclideanClosedBall c R) :
    (u.restrict (isOpen_euclideanBall c R) (subset_univ _)).toW1pGraph ∈
      (w10pGraphClosedSubmodule (p := q) (isOpen_euclideanBall c R)).toSubmodule := by
  let a (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have haux (n : ℕ) : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha (n : ℕ) : 0 < a n := sub_pos.mpr ((div_lt_one (zero_lt_one.trans (haux n))).2 (haux n))
  have ha₁ (n : ℕ) : a n < 1 := sub_lt_self _ (div_pos zero_lt_one (zero_lt_one.trans (haux n)))
  have haL : Tendsto a atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hh := (tendsto_add_atTop_iff_nat 1).2
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      convert hh using 1
      funext n
      push_cast
      ring_nf
    simpa only [a, sub_zero] using tendsto_const_nhds.sub h
  let D := euclideanBall c R
  have hD : IsOpen D := isOpen_euclideanBall c R
  let v (n : ℕ) := dilateAround (ha n) c u
  let w (n : ℕ) := (v n).restrict hD (subset_univ D)
  let uD := u.restrict hD (subset_univ D)
  have hS (n : ℕ) : tsupport (v n).toFun ⊆ euclideanClosedBall c (a n * R) := by
    have hpos : 0 ≤ a n * R := mul_nonneg (ha n).le hR.le
    apply closure_minimal _ (isClosed_euclideanClosedBall c (a n * R))
    intro x hx
    have hxu : (a n)⁻¹ • (x - c) + c ∈ Function.support u.toFun := by
      intro hz
      apply hx
      rw [dilateAround_value, hz, mul_zero]
    have hb := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).1 (hu (subset_tsupport _ hxu))
    rw [add_sub_cancel_right, vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr (ha n).le)] at hb
    apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hpos).2
    have hh := mul_le_mul_of_nonneg_left hb (ha n).le
    rwa [← mul_assoc, mul_inv_cancel₀ (ha n).ne', one_mul] at hh
  have hmem (n : ℕ) :
      (w n).toW1pGraph ∈ (w10pGraphClosedSubmodule (p := q) hD).toSubmodule := by
    have he := isCompact_euclideanClosedBall c (mul_nonneg (ha n).le hR.le)
    apply restrict_mem_w10pGraph_of_compact_support hq hqt hD (v n)
      (he.of_isClosed_subset isClosed_closure (hS n))
    exact (hS n).trans (euclideanClosedBall_subset_euclideanBall (mul_nonneg (ha n).le hR.le)
      (by nlinarith [mul_lt_mul_of_pos_right (ha₁ n) hR]))
  have huLp : MemLp u.toFun q volume := by simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using u.memLp
  have hgrad (i : Fin d) : MemLp (fun x => u.grad x i) q volume := by
    simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using u.gradMemLp i
  have hm : volumeOn D ≤ (volume : Measure (Vec d)) := Measure.restrict_le_self
  have hV : Tendsto (fun n => eLpNorm ((w n).toFun - uD.toFun) q (volumeOn D)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_amplitude_dilationAround_sub hq hqt huLp c ha (fun n => (ha₁ n).le) haL)
      (fun _ => zero_le) (fun n => ?_)
    have he : (w n).toFun - uD.toFun = fun x => a n * u.toFun ((a n)⁻¹ • (x - c) + c) - u.toFun x := by
      funext x
      change (v n).toFun x - u.toFun x = _
      rw [dilateAround_value]
    rw [he]
    exact eLpNorm_mono_measure _ hm
  have hG (i : Fin d) : Tendsto (fun n => eLpNorm (fun x => (w n).grad x i - uD.grad x i) q (volumeOn D))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_comp_dilationAround_sub hq hqt (hgrad i) c ha (fun n => (ha₁ n).le) haL)
      (fun _ => zero_le) (fun n => ?_)
    have he : (fun x => (w n).grad x i - uD.grad x i) =
        fun x => u.grad ((a n)⁻¹ • (x - c) + c) i - u.grad x i := by
      funext x
      change (v n).grad x i - u.grad x i = _
      rw [dilateAround_gradient]
    rw [he]
    exact eLpNorm_mono_measure _ hm
  exact (w10pGraphClosedSubmodule (p := q) hD).isClosed.mem_of_tendsto
    (uD.tendsto_toW1pGraph_of_tendsto_eLpNorm w hV hG) (Eventually.of_forall hmem)

end IsotropicDrift.Foundations.DeRham
