/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Basic
import PDEFoundation.Sobolev.W1p.Algebra
import PDEFoundation.Sobolev.W1p.Closure
import PDEFoundation.Sobolev.Ch4.Local

/-!
# Zero extension through an interior boundary

The relative zero-trace condition for the gluing lemma uses approximation
by functions that vanish in a neighbourhood of the boundary inside the
target. No condition is imposed on the portion of the boundary outside
the target.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Gluing

open PDE

variable {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞}

private theorem memLpOn_indicator (hV : MeasurableSet V) (hVU : V ⊆ U)
    {f : Vec d → ℝ} (hf : MemLpOn V p f) :
    MemLpOn U p (V.indicator f) := by
  apply (memLp_indicator_iff_restrict hV).2
  rwa [volumeOn, Measure.restrict_restrict_of_subset hVU]

private theorem indicator_grad_apply (g : Vec d → Vec d) (x : Vec d) (i : Fin d) :
    V.indicator g x i = V.indicator (fun y => g y i) x := by
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, Pi.zero_apply]

/-- Changing the value and gradient on null sets preserves the weak identities. -/
theorem hasWeakGradientOn_congr {A : Set (Vec d)}
    {u v : Vec d → ℝ} {g k : Vec d → Vec d}
    (h : HasWeakGradientOn A u g)
    (hv : u =ᵐ[volumeOn A] v) (hk : g =ᵐ[volumeOn A] k) :
    HasWeakGradientOn A v k := by
  intro i φ hφ hc hs
  unfold volumeOn at hv hk
  have hv' : (fun x => v x * (fderiv ℝ φ x) (basisVec i)) =ᵐ[volume.restrict A]
      (fun x => u x * (fderiv ℝ φ x) (basisVec i)) :=
    hv.symm.mono fun x hx => congrArg (· * (fderiv ℝ φ x) (basisVec i)) hx
  have hk' : (fun x => k x i * φ x) =ᵐ[volume.restrict A] (fun x => g x i * φ x) :=
    hk.symm.mono fun x hx => congrArg (fun z : Vec d => z i * φ x) hx
  rw [integral_congr_ae hv', integral_congr_ae hk']
  exact h i φ hφ hc hs

private theorem weakGradient_zeroExtension_of_away [Fact (1 ≤ p)]
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (w : W1pFunction V p)
    (hw : Disjoint (U \ V) (tsupport w.toFun)) :
    HasWeakGradientOn U (V.indicator w.toFun) (V.indicator w.grad) := by
  have hu := memLpOn_indicator hV.measurableSet hVU w.memLp
  have hg (i : Fin d) : MemLpOn U p (fun x => V.indicator w.grad x i) := by
    simp only [indicator_grad_apply]
    exact memLpOn_indicator hV.measurableSet hVU (w.gradMemLp i)
  apply PDE.Ch4Infra.hasWeakGradientOn_of_local hU
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable Fact.out))
    (fun i => locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hg i).locallyIntegrable Fact.out))
  intro x hx
  by_cases hxV : x ∈ V
  · refine ⟨V, hV, hxV, hVU, hasWeakGradientOn_congr w.hasWeakGradient ?_ ?_⟩
    · exact ae_restrict_of_forall_mem hV.measurableSet fun y hy => (indicator_of_mem hy _).symm
    · exact ae_restrict_of_forall_mem hV.measurableSet fun y hy => (indicator_of_mem hy _).symm
  · let A := U \ tsupport w.toFun
    have hA : IsOpen A := hU.sdiff (isClosed_tsupport w.toFun)
    have hxA : x ∈ A := ⟨hx, fun hs => Set.disjoint_left.mp hw ⟨hx, hxV⟩ hs⟩
    have hAz : EqOn w.toFun 0 A := fun y hy => image_eq_zero_of_notMem_tsupport hy.2
    have hAV : IsOpen (A ∩ V) := hA.inter hV
    have hgrad : w.grad =ᵐ[volumeOn (A ∩ V)] 0 := by
      let v := w.restrict hAV inter_subset_right
      have hv : v.toFun =ᵐ[volumeOn (A ∩ V)] 0 :=
        ae_restrict_of_forall_mem hAV.measurableSet fun y hy => hAz hy.1
      have hvweak := hasWeakGradientOn_congr v.hasWeakGradient hv EventuallyEq.rfl
      have hz := (HasWeakGradientOn.zero (U := A ∩ V))
      have hi (i : Fin d) : ∀ᵐ y ∂volumeOn (A ∩ V), w.grad y i = 0 :=
        (hvweak i).ae_eq hAV
          (locallyIntegrableOn_of_locallyIntegrable_restrict (v.locallyIntegrable_grad i))
          (locallyIntegrableOn_const 0) (hz i)
      filter_upwards [ae_all_iff.mpr hi] with y hy
      exact funext hy
    refine ⟨A, hA, hxA, sdiff_subset, hasWeakGradientOn_congr
      HasWeakGradientOn.zero ?_ ?_⟩
    · apply ae_restrict_of_forall_mem hA.measurableSet
      intro y hy
      by_cases hyV : y ∈ V
      · rw [indicator_of_mem hyV, hAz hy]
      · rw [indicator_of_notMem hyV, Pi.zero_apply]
    · rw [EventuallyEq, ae_restrict_iff' hA.measurableSet]
      have he := (ae_restrict_iff' hAV.measurableSet).1 hgrad
      filter_upwards [he] with y hy hyA
      by_cases hyV : y ∈ V
      · rw [indicator_of_mem hyV, hy ⟨hyA, hyV⟩]
      · rw [indicator_of_notMem hyV, Pi.zero_apply]

/-- Relative zero trace on the part of the boundary lying inside the target,
expressed as strong Sobolev approximation by functions vanishing locally
outside the piece. The approximants may touch the outer boundary. -/
@[expose] def HasRelativeZeroTrace (U : Set (Vec d)) (u : W1pFunction V p) : Prop :=
  ∃ w : ℕ → W1pFunction V p,
    (∀ n, Disjoint (U \ V) (tsupport (w n).toFun)) ∧
    Tendsto (fun n => eLpNorm ((w n).toFun - u.toFun) p (volumeOn V)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n => eLpNorm (fun x => (w n).grad x i - u.grad x i)
      p (volumeOn V)) atTop (𝓝 0)

/-- Relative zero trace depends only on the value and gradient classes
on the piece, so a supported approximation can certify any a.e.-equal
choice of representatives. -/
theorem hasRelativeZeroTrace_congr_ae {u v : W1pFunction V p}
    (hf : u.toFun =ᵐ[volumeOn V] v.toFun) (hg : u.grad =ᵐ[volumeOn V] v.grad) :
    HasRelativeZeroTrace U u ↔ HasRelativeZeroTrace U v := by
  have transfer {a b : W1pFunction V p}
      (hv : a.toFun =ᵐ[volumeOn V] b.toFun) (hD : a.grad =ᵐ[volumeOn V] b.grad)
      (ha : HasRelativeZeroTrace U a) : HasRelativeZeroTrace U b := by
    obtain ⟨w, hw, hfv, hfg⟩ := ha
    have hvNorm (n : ℕ) :
        eLpNorm ((w n).toFun - a.toFun) p (volumeOn V) =
          eLpNorm ((w n).toFun - b.toFun) p (volumeOn V) :=
      eLpNorm_congr_ae (EventuallyEq.rfl.sub hv)
    have hDNorm (n : ℕ) (i : Fin d) :
        eLpNorm (fun x => (w n).grad x i - a.grad x i) p (volumeOn V) =
          eLpNorm (fun x => (w n).grad x i - b.grad x i) p (volumeOn V) := by
      apply eLpNorm_congr_ae
      filter_upwards [hD] with x hx
      rw [hx]
    exact ⟨w, hw, hfv.congr fun n => hvNorm n, fun i => (hfg i).congr fun n => hDNorm n i⟩
  exact ⟨transfer hf hg, transfer hf.symm hg.symm⟩

private theorem tendsto_eLpNorm_sub_of_diagonal [Fact (1 ≤ p)]
    {f : Vec d → ℝ} {v w : ℕ → Vec d → ℝ} {ε : ℕ → ℝ≥0∞}
    (he : Tendsto ε atTop (𝓝 0))
    (hv : Tendsto (fun n => eLpNorm (v n - f) p (volumeOn V)) atTop (𝓝 0))
    (hw : ∀ n, eLpNorm (w n - v n) p (volumeOn V) ≤ ε n) :
    Tendsto (fun n => eLpNorm (w n - f) p (volumeOn V)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ε n + eLpNorm (v n - f) p (volumeOn V)) atTop (𝓝 0) := by
    simpa only [zero_add] using he.add hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hsum (fun _ => zero_le) (fun n => ?_)
  rw [← sub_add_sub_cancel (w n) (v n) f]
  exact (eLpNorm_add_le (p := p) Fact.out).trans (add_le_add (hw n) le_rfl)

/-- The relative zero-trace condition is closed under strong convergence
of the values and all coordinate weak gradients. -/
theorem hasRelativeZeroTrace_of_piecewise_limit [Fact (1 ≤ p)]
    (u : W1pFunction V p) (v : ℕ → W1pFunction V p)
    (htrace : ∀ n, HasRelativeZeroTrace U (v n))
    (hv : Tendsto (fun n => eLpNorm ((v n).toFun - u.toFun) p (volumeOn V)) atTop (𝓝 0))
    (hg : ∀ i, Tendsto (fun n => eLpNorm (fun x => (v n).grad x i - u.grad x i)
      p (volumeOn V)) atTop (𝓝 0)) :
    HasRelativeZeroTrace U u := by
  choose a ha hval hgrad using htrace
  let ε (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hpos (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.mpr (by positivity)
  have hlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have happrox (n : ℕ) : ∃ m,
      eLpNorm ((a n m).toFun - (v n).toFun) p (volumeOn V) < ε n ∧
      ∀ i, eLpNorm (fun x => (a n m).grad x i - (v n).grad x i)
        p (volumeOn V) < ε n := by
    have hf := (hval n).eventually (Iio_mem_nhds (hpos n))
    have hD := eventually_all.mpr (fun i => (hgrad n i).eventually (Iio_mem_nhds (hpos n)))
    exact (hf.and hD).exists
  choose k hk using happrox
  refine ⟨fun n => a n (k n), fun n => ha n (k n), ?_, ?_⟩
  · exact tendsto_eLpNorm_sub_of_diagonal hlim hv (fun n => (hk n).1.le)
  · intro i
    simp only [← Pi.sub_def] at hg ⊢
    exact tendsto_eLpNorm_sub_of_diagonal hlim (hg i) (fun n => by
      simpa only [Pi.sub_def] using (hk n).2 i |>.le)

/-- A function with relative zero trace extends by zero with the
zero-extended gradient. -/
noncomputable def extendByZero [Fact (1 ≤ p)] (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (u : W1pFunction V p) (hu : HasRelativeZeroTrace U u) :
    W1pFunction U p where
  toFun := V.indicator u.toFun
  grad := V.indicator u.grad
  memLp := memLpOn_indicator hV.measurableSet hVU u.memLp
  gradMemLp i := by
    simp only [indicator_grad_apply]
    exact memLpOn_indicator hV.measurableSet hVU (u.gradMemLp i)
  hasWeakGradient := by
    obtain ⟨w, hw, hv, hg⟩ := hu
    have hmem (v : W1pFunction V p) := memLpOn_indicator hV.measurableSet hVU v.memLp
    have hgrad (v : W1pFunction V p) : GradMemLpOn U p (V.indicator v.grad) := by
      intro i
      simp only [indicator_grad_apply]
      exact memLpOn_indicator hV.measurableSet hVU (v.gradMemLp i)
    have hnorm (f g : Vec d → ℝ) :
        eLpNorm (fun x => V.indicator f x - V.indicator g x) p (volumeOn U) =
          eLpNorm (fun x => f x - g x) p (volumeOn V) := by
      change eLpNorm (fun x => V.indicator f x - V.indicator g x)
        p (volume.restrict U) = eLpNorm (fun x => f x - g x) p (volume.restrict V)
      rw [← indicator_sub, eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet,
        Measure.restrict_restrict_of_subset hVU]
    apply HasWeakGradientOn.of_tendsto_eLpNorm (hmem u) (hgrad u)
      (fun n => hmem (w n)) (fun n => hgrad (w n))
      (fun n => weakGradient_zeroExtension_of_away hU hV hVU (w n) (hw n))
    · simpa only [Pi.sub_def, hnorm] using hv
    · intro i
      simpa only [indicator_grad_apply, hnorm] using hg i

/-- The value representative of relative zero extension is the indicator. -/
@[simp] theorem extendByZero_toFun [Fact (1 ≤ p)] (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (u : W1pFunction V p) (hu : HasRelativeZeroTrace U u) :
    (extendByZero hU hV hVU u hu).toFun = V.indicator u.toFun := by
  rw [extendByZero]

/-- The gradient representative of relative zero extension is the indicator. -/
@[simp] theorem extendByZero_grad [Fact (1 ≤ p)] (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (u : W1pFunction V p) (hu : HasRelativeZeroTrace U u) :
    (extendByZero hU hV hVU u hu).grad = V.indicator u.grad := by
  rw [extendByZero]

end IsotropicDrift.Foundations.Gluing
