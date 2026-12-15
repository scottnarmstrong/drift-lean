/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gluing.Finite
import PDEFoundation.Sobolev.Ch4.Truncation
import PDEFoundation.Sobolev.W1p.Truncation
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Continuous boundary values and relative zero trace

The smooth-data fill agrees with the input at the
physical walls. A function tending to zero from its own side of the wall
has relative zero trace. The proof uses value truncations that vanish
on an open neighbourhood of every interior boundary point.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Gluing

open PDE

variable {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞}

private noncomputable def posPart [Fact (1 ≤ p)] (hp : p ≠ ∞) (hV : IsOpen V)
    (u : W1pFunction V p) (c : ℝ) (hc : 0 ≤ c) : W1pFunction V p := by
  let f : Vec d → ℝ := fun x => max (u.toFun x - c) 0
  let g : Vec d → Vec d := {x | c < u.toFun x}.indicator u.grad
  have hf : MemLpOn V p f := by
    apply u.memLp.mono
      ((u.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
        aestronglyMeasurable_const)
    exact Eventually.of_forall fun x => by
      change ‖max (u.toFun x - c) 0‖ ≤ ‖u.toFun x‖
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_le_iff, Real.norm_eq_abs]
      exact ⟨(sub_le_self _ hc).trans (le_abs_self _), abs_nonneg _⟩
  have hg (i : Fin d) : MemLpOn V p (fun x => g x i) := by
    have hset : NullMeasurableSet {x | c < u.toFun x} (volumeOn V) :=
      nullMeasurableSet_lt aemeasurable_const u.memLp.aemeasurable
    have heq : (fun x => g x i) = {x | c < u.toFun x}.indicator (fun x => u.grad x i) := by
      funext x
      by_cases hx : c < u.toFun x
      · simp [g, hx]
      · simp [g, hx]
    rw [heq]
    exact (u.gradMemLp i).mono ((u.gradMemLp i).aestronglyMeasurable.indicator₀ hset)
      (Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
  refine ⟨f, g, hf, hg, ?_⟩
  apply PDE.Ch4Infra.hasWeakGradientOn_of_local_ball hV
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable Fact.out))
    (fun i => locallyIntegrableOn_of_locallyIntegrable_restrict ((hg i).locallyIntegrable Fact.out))
  intro x hx
  obtain ⟨r, hr, hsub⟩ := PDE.Ch4Infra.exists_ball_subset hV hx
  refine ⟨r, hr, hsub, ?_⟩
  exact ((u.restrict Metric.isOpen_ball hsub).positivePartSubConst
    (PDE.Ch4Infra.isOpenBoundedConvexDomain_ball x r) Fact.out hp c).hasWeakGradient

private theorem posPart_toFun [Fact (1 ≤ p)] (hp : p ≠ ∞) (hV : IsOpen V)
    (u : W1pFunction V p) (c : ℝ) (hc : 0 ≤ c) :
    (posPart hp hV u c hc).toFun = fun x => max (u.toFun x - c) 0 := by
  rw [posPart]

private theorem posPart_grad [Fact (1 ≤ p)] (hp : p ≠ ∞) (hV : IsOpen V)
    (u : W1pFunction V p) (c : ℝ) (hc : 0 ≤ c) :
    (posPart hp hV u c hc).grad = {x | c < u.toFun x}.indicator u.grad := by
  rw [posPart]

private noncomputable def truncate [Fact (1 ≤ p)] (hp : p ≠ ∞) (hV : IsOpen V)
    (u : W1pFunction V p) (c : ℝ) (hc : 0 ≤ c) : W1pFunction V p :=
  posPart hp hV u c hc - posPart hp hV (-u) c hc

private theorem truncate_toFun [Fact (1 ≤ p)] (hp : p ≠ ∞) (hV : IsOpen V)
    (u : W1pFunction V p) (c : ℝ) (hc : 0 ≤ c) (x : Vec d) :
    (truncate hp hV u c hc).toFun x = max (u.toFun x - c) 0 - max (-u.toFun x - c) 0 := by
  simp only [truncate, W1pFunction.sub_toFun, posPart_toFun, W1pFunction.neg_toFun]

private theorem truncate_grad [Fact (1 ≤ p)] (hp : p ≠ ∞) (hV : IsOpen V)
    (u : W1pFunction V p) (c : ℝ) (hc : 0 ≤ c) (x : Vec d) :
    (truncate hp hV u c hc).grad x = if c < |u.toFun x| then u.grad x else 0 := by
  simp only [truncate, W1pFunction.sub_grad, posPart_grad,
    indicator_apply, mem_ofPred_eq, W1pFunction.neg_toFun, W1pFunction.neg_grad]
  rcases le_total 0 (u.toFun x) with h | h
  · rw [abs_of_nonneg h, ite_eq_right (show ¬ c < -u.toFun x by linarith), sub_zero]
  · rw [abs_of_nonpos h, ite_eq_right (show ¬ c < u.toFun x by linarith)]
    split <;> simp

private theorem grad_ae_zero [Fact (1 ≤ p)] (hp : p ≠ ∞) (hV : IsOpen V)
    (u : W1pFunction V p) :
    ∀ᵐ x ∂volumeOn V, u.toFun x = 0 → u.grad x = 0 := by
  let w := truncate hp hV u 0 le_rfl
  have hw : w.toFun = u.toFun := by
    funext x
    change (truncate hp hV u 0 le_rfl).toFun x = u.toFun x
    rw [truncate_toFun, sub_zero, sub_zero]
    rcases le_total 0 (u.toFun x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have hcoord (i : Fin d) :
      ∀ᵐ x ∂volumeOn V, u.grad x i = w.grad x i := by
    apply (u.hasWeakGradient i).ae_eq hV
      (locallyIntegrableOn_of_locallyIntegrable_restrict (u.locallyIntegrable_grad i))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (w.locallyIntegrable_grad i))
    rw [← hw]
    exact w.hasWeakGradient i
  filter_upwards [ae_all_iff.mpr hcoord] with x hx hzero
  have hwz : w.grad x = 0 := by
    change (truncate hp hV u 0 le_rfl).grad x = 0
    rw [truncate_grad, hzero, abs_zero, ite_eq_right (lt_irrefl 0)]
  exact (funext hx).trans hwz

private noncomputable def zeroOutside (hV : IsOpen V) (v : W1pFunction V p) :
    W1pFunction V p where
  toFun := V.indicator v.toFun
  grad := v.grad
  memLp := v.memLp.ae_eq (ae_restrict_of_forall_mem hV.measurableSet
    fun _ hx => (indicator_of_mem hx _).symm)
  gradMemLp := v.gradMemLp
  hasWeakGradient := hasWeakGradientOn_congr v.hasWeakGradient
    (ae_restrict_of_forall_mem hV.measurableSet fun _ hx => (indicator_of_mem hx _).symm)
    EventuallyEq.rfl

private theorem tendsto_eLpNorm_zero_of_dominated [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μ : Measure (Vec d)} {F : ℕ → Vec d → ℝ} {b : Vec d → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : MemLp b p μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖b x‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) p μ) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hl := tendsto_lintegral_of_dominated_convergence'
    (F := fun n x => ‖F n x‖ₑ ^ p.toReal) (f := fun _ => 0)
    (fun x => ‖b x‖ₑ ^ p.toReal)
    (fun n => (hm n).enorm.pow_const _)
    (fun n => (hle n).mono fun x hx =>
      ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr hx) hq.le)
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp hb.eLpNorm_lt_top).ne
    (ht.mono fun x hx => by
      have hn : Tendsto (fun n => ‖F n x‖ₑ) atTop (𝓝 0) := by
        simpa only [enorm_zero] using hx.enorm
      have hh := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto (0 : ℝ≥0∞)
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hq] using hh.comp hn)
  simp only [lintegral_zero] at hl
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (hm _)]
  have hh := (ENNReal.continuous_rpow_const (y := (1 / p.toReal))).tendsto (0 : ℝ≥0∞)
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)] using hh.comp hl

/-- A one-sided representative tending to zero at every artificial
boundary point has relative zero trace, for any finite exponent at least one. -/
theorem hasRelativeZeroTrace_of_tendsto [Fact (1 ≤ p)] (hp : p ≠ ∞) (hV : IsOpen V)
    (u : W1pFunction V p)
    (hzero : ∀ x ∈ U \ V, Tendsto u.toFun (𝓝[V] x) (𝓝 0)) :
    HasRelativeZeroTrace U u := by
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hcLim : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v (n : ℕ) := truncate hp hV u (c n) (hc n).le
  let w (n : ℕ) := zeroOutside hV (v n)
  have hvt (n : ℕ) (x : Vec d) : (v n).toFun x =
      max (u.toFun x - c n) 0 - max (-u.toFun x - c n) 0 :=
    truncate_toFun hp hV u (c n) (hc n).le x
  have hvg (n : ℕ) (x : Vec d) : (v n).grad x =
      if c n < |u.toFun x| then u.grad x else 0 :=
    truncate_grad hp hV u (c n) (hc n).le x
  have hval (n : ℕ) : (w n).toFun = V.indicator (v n).toFun := rfl
  have hgrad (n : ℕ) : (w n).grad = (v n).grad := rfl
  refine ⟨w, ?_, ?_, ?_⟩
  · intro n
    refine Set.disjoint_left.mpr fun x hx hxs => ?_
    have he : ∀ᶠ y in 𝓝 x, y ∈ V → |u.toFun y| < c n :=
      eventually_nhdsWithin_iff.mp <|
        (hzero x hx).abs.eventually (by rw [abs_zero]; exact Iio_mem_nhds (hc n))
    have hz : ∀ᶠ y in 𝓝 x, (w n).toFun y = 0 := he.mono fun y hy => by
      rw [hval]
      by_cases hyV : y ∈ V
      · rw [indicator_of_mem hyV, hvt]
        have h := abs_lt.mp (hy hyV)
        rw [max_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1]), sub_self]
      · rw [indicator_of_notMem hyV]
    obtain ⟨y, hy, hys⟩ := mem_closure_iff_nhds.mp hxs
      {y | (w n).toFun y = 0} hz
    exact (Function.mem_support.mp hys) hy
  · have hw (n : ℕ) : (w n).toFun =ᵐ[volumeOn V] (v n).toFun :=
      ae_restrict_of_forall_mem hV.measurableSet fun x hx => by rw [hval, indicator_of_mem hx]
    apply tendsto_eLpNorm_zero_of_dominated hp
      (fun n => ((w n).memLp.sub u.memLp).aestronglyMeasurable) u.memLp
    · intro n
      filter_upwards [hw n] with x hx
      change ‖(w n).toFun x - u.toFun x‖ ≤ ‖u.toFun x‖
      rw [hx, hvt]
      simp only [Real.norm_eq_abs]
      have hn := (hc n).le
      rcases le_total 0 (u.toFun x) with hs | hs
      · rw [max_eq_right (show -u.toFun x - c n ≤ 0 by linarith),
          sub_zero, abs_of_nonneg hs, abs_le]
        have hm : max (u.toFun x - c n) 0 ≤ u.toFun x := max_le (sub_le_self _ hn) hs
        exact ⟨by linarith [le_max_right (u.toFun x - c n) 0], by linarith⟩
      · rw [max_eq_right (show u.toFun x - c n ≤ 0 by linarith),
          zero_sub, abs_of_nonpos hs, abs_le]
        have hm : max (-u.toFun x - c n) 0 ≤ -u.toFun x :=
          max_le (sub_le_self _ hn) (neg_nonneg.mpr hs)
        exact ⟨by linarith, by linarith [le_max_right (-u.toFun x - c n) 0]⟩
    · filter_upwards [ae_all_iff.mpr hw] with x hx
      have hpos := (tendsto_const_nhds (x := u.toFun x)).sub hcLim |>.max
        (tendsto_const_nhds (x := (0 : ℝ)))
      have hneg := (tendsto_const_nhds (x := -u.toFun x)).sub hcLim |>.max
        (tendsto_const_nhds (x := (0 : ℝ)))
      have he : max (u.toFun x) 0 - max (-u.toFun x) 0 = u.toFun x := by
        rcases le_total 0 (u.toFun x) with hy | hy
        · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
        · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]
      simpa only [Pi.sub_apply, hx, hvt, sub_zero, he, sub_self] using
        (hpos.sub hneg).sub (tendsto_const_nhds (x := u.toFun x))
  · intro i
    apply tendsto_eLpNorm_zero_of_dominated hp
      (fun n => ((w n).gradMemLp i).aestronglyMeasurable.sub
        (u.gradMemLp i).aestronglyMeasurable) (u.gradMemLp i)
    · intro n
      exact Eventually.of_forall fun x => by
        change ‖(w n).grad x i - u.grad x i‖ ≤ ‖u.grad x i‖
        rw [hgrad, hvg]
        split <;> simp
    · filter_upwards [grad_ae_zero hp hV u] with x hx
      change Tendsto (fun n => (w n).grad x i - u.grad x i) atTop (𝓝 0)
      by_cases hx₀ : u.toFun x = 0
      · simpa only [hgrad, hvg, hx hx₀, ite_self, Pi.zero_apply, sub_self] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      · apply tendsto_const_nhds.congr'
        filter_upwards [hcLim.eventually (Iio_mem_nhds (abs_pos.mpr hx₀))] with n hn
        simp only [hgrad, hvg, ite_eq_left (show c n < |u.toFun x| from hn), sub_self]

/-- To verify relative zero trace by one-sided limits, it suffices to
check points on the frontier of the piece lying inside the target. -/
theorem hasRelativeZeroTrace_of_frontier_tendsto [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hV : IsOpen V) (u : W1pFunction V p)
    (hzero : ∀ x ∈ U ∩ frontier V, Tendsto u.toFun (𝓝[V] x) (𝓝 0)) :
    HasRelativeZeroTrace U u := by
  apply hasRelativeZeroTrace_of_tendsto hp hV u
  intro x hx
  by_cases hxc : x ∈ closure V
  · exact hzero x ⟨hx.1, hxc, fun hi => hx.2 (interior_subset hi)⟩
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hxc]
    exact tendsto_bot

/-- The relative trace condition can equivalently use strong approximation
by functions whose one-sided limits vanish at each point of the interior
frontier. -/
theorem hasRelativeZeroTrace_iff_approx_by_frontier_vanishing [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hV : IsOpen V) (u : W1pFunction V p) :
    HasRelativeZeroTrace U u ↔
      ∃ w : ℕ → W1pFunction V p,
        (∀ n x, x ∈ U ∩ frontier V → Tendsto (w n).toFun (𝓝[V] x) (𝓝 0)) ∧
        Tendsto (fun n => eLpNorm ((w n).toFun - u.toFun) p (volumeOn V)) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun n => eLpNorm (fun x => (w n).grad x i - u.grad x i)
          p (volumeOn V)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨w, hw, hfv, hfg⟩
    refine ⟨w, ?_, hfv, hfg⟩
    intro n x hx
    have hxV : x ∉ V := by
      have hf := hx.2
      rw [hV.frontier_eq] at hf
      exact hf.2
    have hs : x ∉ tsupport (w n).toFun :=
      fun h => Set.disjoint_left.mp (hw n) ⟨hx.1, hxV⟩ h
    have hnear : ∀ᶠ y in 𝓝 x, y ∉ tsupport (w n).toFun :=
      (isClosed_tsupport (w n).toFun).isOpen_compl.mem_nhds hs
    apply tendsto_const_nhds.congr'
    have hzero : ∀ᶠ y in 𝓝 x, (0 : ℝ) = (w n).toFun y :=
      hnear.mono fun _ hy => (image_eq_zero_of_notMem_tsupport hy).symm
    exact hzero.filter_mono nhdsWithin_le_nhds
  · rintro ⟨w, hw, hfv, hfg⟩
    exact hasRelativeZeroTrace_of_piecewise_limit u w
      (fun n => hasRelativeZeroTrace_of_frontier_tendsto hp hV (w n) (hw n)) hfv hfg

/-- Glue pieces whose one-sided boundary limits agree with a Sobolev lift
of the same interface data. This applies in particular to the continuous
wall matching in the manuscript's smooth-data extension. -/
theorem exists_w1p_glued_of_frontier_tendsto [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {ι : Type*} [Fintype ι]
    (hU : IsOpen U) (V : ι → Set (Vec d)) (hV : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (hd : Pairwise (Disjoint on V))
    (u : ∀ i, W1pFunction (V i) p) (lift : W1pFunction U p)
    (htrace : ∀ i x, x ∈ U ∩ frontier (V i) →
      Tendsto (fun y => (u i).toFun y - lift.toFun y) (𝓝[V i] x) (𝓝 0)) :
    ∃ z : W1pFunction U p, ∀ i,
      EqOn z.toFun (u i).toFun (V i) ∧ EqOn z.grad (u i).grad (V i) := by
  have ht (i : ι) : HasRelativeZeroTrace U (u i - lift.restrict (hV i) (hsub i)) := by
    apply hasRelativeZeroTrace_of_frontier_tendsto hp (hV i)
    intro x hx
    simpa only [W1pFunction.sub_toFun, W1pFunction.restrict] using htrace i x hx
  exact ⟨glue hU V hV hsub u lift ht, glue_eqOn hU V hV hsub hd u lift ht⟩

/-- Glue a piecewise strong Sobolev limit of approximating families with
matching classical boundary limits. Each family may have its own lift.
This combines the smooth-data and limiting steps of G2:309. -/
theorem exists_w1p_glued_of_piecewise_approx_of_frontier_tendsto [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {ι : Type*} [Fintype ι]
    (hU : IsOpen U) (V : ι → Set (Vec d)) (hV : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (hd : Pairwise (Disjoint on V))
    (hnull : volume (U \ ⋃ i, V i) = 0)
    (u : ∀ i, W1pFunction (V i) p) (w : ℕ → ∀ i, W1pFunction (V i) p)
    (lift : ℕ → W1pFunction U p)
    (htrace : ∀ n i x, x ∈ U ∩ frontier (V i) →
      Tendsto (fun y => (w n i).toFun y - (lift n).toFun y) (𝓝[V i] x) (𝓝 0))
    (hfv : ∀ i, Tendsto (fun n => eLpNorm (fun x => (w n i).toFun x - (u i).toFun x)
      p (volumeOn (V i))) atTop (𝓝 0))
    (hfg : ∀ i j, Tendsto (fun n => eLpNorm (fun x => (w n i).grad x j - (u i).grad x j)
      p (volumeOn (V i))) atTop (𝓝 0)) :
    ∃ z : W1pFunction U p, ∀ i,
      EqOn z.toFun (u i).toFun (V i) ∧ EqOn z.grad (u i).grad (V i) := by
  refine exists_w1p_glued_of_piecewise_approx hU V hV hsub hd hnull u w lift ?_ hfv hfg
  intro n i
  apply hasRelativeZeroTrace_of_frontier_tendsto hp (hV i)
  intro x hx
  simpa only [W1pFunction.sub_toFun, W1pFunction.restrict] using htrace n i x hx

end IsotropicDrift.Foundations.Gluing
