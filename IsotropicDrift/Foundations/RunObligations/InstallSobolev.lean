/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Foundations.Gluing.RelativeZeroTrace
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier

/-! # Sobolev products supported inside the installation balls (Section 13) -/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE
open Foundations

variable {d : ℕ} {U K : Set (Vec d)} {p : ℝ≥0∞}

private theorem memLp_top_of_continuousOn_compact {f : Vec d → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    MemLp f ∞ (volume.restrict K) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  exact memLp_top_of_bound (hf.aestronglyMeasurable hK.measurableSet) M
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx => hM x hx)

private theorem memLp_top_on_of_closure_compact {f : Vec d → ℝ}
    (hc : IsCompact (closure U)) (hf : ContinuousOn f (closure U)) :
    MemLp f ∞ (volume.restrict U) :=
  (memLp_top_of_continuousOn_compact hc hf).mono_measure
    (Measure.restrict_mono_set volume subset_closure)

/-- A continuous field and its weak gradient restricted to a relatively compact open set. -/
noncomputable def installSobolevOn (hc : IsCompact (closure U)) {f : Vec d → ℝ}
    {Df : Vec d → Vec d} (hf : ContinuousOn f (closure U)) (hw : HasWeakGradientOn U f Df)
    (hD : GradMemLpOn U p Df) : W1pFunction U p where
  toFun := f
  grad := Df
  memLp := by
    let : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact
        (measure_mono subset_closure).trans_lt hc.measure_lt_top⟩
    exact (memLp_top_on_of_closure_compact hc hf).mono_exponent le_top
  gradMemLp := hD
  hasWeakGradient := hw

/-- The local restriction uses the prescribed values. -/
@[simp] theorem installSobolevOn_toFun (hc : IsCompact (closure U)) {f : Vec d → ℝ}
    {Df : Vec d → Vec d} (hf : ContinuousOn f (closure U)) (hw : HasWeakGradientOn U f Df)
    (hD : GradMemLpOn U p Df) :
    (installSobolevOn hc hf hw hD).toFun = f := by
  rw [installSobolevOn]

/-- The Sobolev product rule on a relatively compact open set, for fields continuous
up to that set's closure. The two product factors are bounded on the closure. -/
noncomputable def installSobolevProduct (hU : IsOpen U) (hc : IsCompact (closure U))
    (hp : 2 ≤ p) (f g : W1pFunction U p)
    (hf : ContinuousOn f.toFun (closure U)) (hg : ContinuousOn g.toFun (closure U)) :
    W1pFunction U p where
  toFun x := f.toFun x * g.toFun x
  grad x i := f.toFun x * g.grad x i + g.toFun x * f.grad x i
  memLp := (memLp_top_on_of_closure_compact hc hf).fun_mul g.memLp
  gradMemLp i :=
    ((memLp_top_on_of_closure_compact hc hf).fun_mul (g.gradMemLp i)).add
      ((memLp_top_on_of_closure_compact hc hg).fun_mul (f.gradMemLp i))
  hasWeakGradient :=
    SobolevAdapt.hasWeakGradientOn_mul hU
      (SobolevAdapt.w1pToH1 ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne hp f)
      (SobolevAdapt.w1pToH1 ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne hp g)

/-- Pointwise values of the local Sobolev product. -/
theorem installSobolevProduct_toFun (hU : IsOpen U) (hc : IsCompact (closure U))
    (hp : 2 ≤ p) (f g : W1pFunction U p)
    (hf : ContinuousOn f.toFun (closure U)) (hg : ContinuousOn g.toFun (closure U)) :
    (installSobolevProduct hU hc hp f g hf hg).toFun = fun x => f.toFun x * g.toFun x := by
  rw [installSobolevProduct]

/-- A Sobolev product supported in the interior can be extended by zero. -/
theorem installRelativeZeroTrace {u : W1pFunction U p}
    (hu : tsupport u.toFun ⊆ U) :
    Gluing.HasRelativeZeroTrace univ u := by
  refine ⟨fun _ => u, fun _ => Set.disjoint_left.mpr (fun x hx hs => hx.2 (hu hs)), ?_, ?_⟩
  · simpa only [sub_self, eLpNorm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · intro i
    simpa only [sub_self, ← Pi.zero_def, eLpNorm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- A continuous field supported in an open set has a continuous zero extension. -/
theorem continuous_indicator_of_tsupport_subset (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : ContinuousOn f U) (hs : tsupport f ⊆ U) : Continuous (U.indicator f) := by
  rw [show U.indicator f = f from by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))]]
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hf.continuousAt (hU.mem_nhds hx)
  · apply continuousAt_const.congr
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (show x ∉ tsupport f from
      fun ht => hx (hs ht))] with y hy
    exact (image_eq_zero_of_notMem_tsupport hy).symm

end IsotropicDrift.Construction
