/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.DeRham.DilationContinuity
import IsotropicDrift.Foundations.DeRham.InteriorZeroBoundary
import IsotropicDrift.Foundations.Scaling.Affine
import PDEFoundation.Sobolev.H1.ZeroBoundaryRepresentative
import PDEFoundation.Sobolev.Trace.Density.Translation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero trace on a cut component

Inward dilations move the correction into the open convex window and
keep its compact support inside the ambient component union. Closedness
of the zero-boundary Sobolev graph gives the trace assertion on the
intersection.
-/

public section

open Set Filter MeasureTheory PDE IsotropicDrift.Foundations
open scoped ENNReal Topology Pointwise

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem tendsto_eLpNorm_centered_dilate {f : Vec d → ℝ} (hf : MemLp f 2 volume)
    (c : Vec d) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => f ((a n)⁻¹ • (x - c) + c) - f x) 2 volume)
      atTop (𝓝 0) := by
  let g : Vec d → ℝ := fun x => f (x + c)
  have hg : MemLp g 2 volume := hf.comp_measurePreserving (measurePreserving_add_right volume c)
  apply (DeRham.tendsto_eLpNorm_comp_inv_smul_sub (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ENNReal.ofNat_ne_top hg ha ha₁ hlim).congr
  intro n
  let G : Vec d → ℝ := fun x => g ((a n)⁻¹ • x) - g x
  have hG : AEStronglyMeasurable G volume :=
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((volume : Measure (Vec d)).quasiMeasurePreserving_smul (inv_ne_zero (ha n).ne'))).sub
        hg.aestronglyMeasurable
  have he (x : Vec d) : G (x + (-c)) = f ((a n)⁻¹ • (x - c) + c) - f x := by
    simp only [G, g, ← sub_eq_add_neg, sub_add_cancel]
  simpa only [he] using (TraceLane.eLpNorm_comp_add_right (q := 2) hG (-c)).symm

private theorem tendsto_eLpNorm_centered_amplitude {f : Vec d → ℝ} (hf : MemLp f 2 volume)
    (c : Vec d) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => a n * f ((a n)⁻¹ • (x - c) + c) - f x) 2 volume)
      atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_centered_dilate hf c ha ha₁ hlim
  let N := eLpNorm f 2 volume
  have hzero : Tendsto (fun n => ‖a n - 1‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, enorm_zero] using
      (continuous_enorm.tendsto (0 : ℝ)).comp (by simpa only [sub_self] using hlim.sub_const (1 : ℝ))
  have hh := h.add (ENNReal.Tendsto.mul_const hzero (Or.inr hf.ne))
  rw [zero_mul, add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le) ?_
  intro n
  let G : Vec d → ℝ := fun x => f ((a n)⁻¹ • (x - c) + c) - f x
  have he : (fun x => a n * f ((a n)⁻¹ • (x - c) + c) - f x) =
      a n • G + (a n - 1) • f := by
    funext x
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change eLpNorm (fun x => a n * f ((a n)⁻¹ • (x - c) + c) - f x) 2 volume ≤
    eLpNorm G 2 volume + ‖a n - 1‖ₑ * N
  rw [he]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul]
  exact add_le_add_left (mul_le_of_le_one_left' (by
    rw [Real.enorm_eq_ofReal (ha n).le]
    exact ENNReal.ofReal_le_one.mpr (ha₁ n))) _

/-- A globally defined (H¹) correction supported in the closed window
and compactly contained in the component union has zero trace on the cut
domain. -/
theorem cutWindow_zeroTrace {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    (hconv : Convex ℝ U) {c : Vec d} (hc : c ∈ U)
    (u : H1Function (univ : Set (Vec d))) (hcomp : HasCompactSupport u.toFun)
    (hUV : tsupport u.toFun ⊆ closure U ∩ V) :
    IsW10pIn 2 (U ∩ V) u.toFun u.grad := by
  let q := (2 : ℝ≥0∞)
  let D := U ∩ V
  have hD : IsOpen D := hU.inter hV
  let : Fact (1 ≤ q) := ⟨by norm_num [q]⟩
  let a (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have haux (n : ℕ) : 1 < (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  have ha (n : ℕ) : 0 < a n := sub_pos.mpr ((div_lt_one (zero_lt_one.trans (haux n))).2 (haux n))
  have ha₁ (n : ℕ) : a n < 1 := sub_lt_self _ (div_pos zero_lt_one (zero_lt_one.trans (haux n)))
  have hlim : Tendsto a atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hh := (tendsto_add_atTop_iff_nat 1).2
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      convert hh using 1
      funext n
      push_cast
      ring_nf
    simpa only [a, sub_zero] using tendsto_const_nhds.sub h
  let u₀ := u.toW1pFunction
  let v (n : ℕ) :=
    (Scaling.affineW1p u₀ ((1 - a n) • c) (ha n)).restrict isOpen_univ
      (fun x _ => (Scaling.mem_affineDomain_iff (ha n).ne').mpr (mem_univ _))
  let w (n : ℕ) := (v n).restrict hD (subset_univ D)
  let uD := u₀.restrict hD (subset_univ D)
  have hinv (n : ℕ) (x : Vec d) :
      (a n)⁻¹ • (x - ((1 - a n) • c)) = (a n)⁻¹ • (x - c) + c := by
    rw [show x - (1 - a n) • c = (x - c) + a n • c by
      rw [sub_smul, one_smul]
      abel, smul_add, inv_smul_smul₀ (ha n).ne']
  have hVfun (n : ℕ) (x : Vec d) :
      (v n).toFun x = a n * u.toFun ((a n)⁻¹ • (x - c) + c) := by
    change (Scaling.affineW1p u₀ ((1 - a n) • c) (ha n)).toFun x = _
    rw [Scaling.affineW1p_toFun, hinv]
    rfl
  have hVgrad (n : ℕ) (x : Vec d) :
      (v n).grad x = u.grad ((a n)⁻¹ • (x - c) + c) := by
    change (Scaling.affineW1p u₀ ((1 - a n) • c) (ha n)).grad x = _
    rw [Scaling.affineW1p_grad, hinv]
    rfl
  let F := fun (b : ℝ) (x : Vec d) => (1 - b) • c + b • x
  have hF : Continuous (fun z : ℝ × Vec d => F z.1 z.2) := by
    dsimp only [F]
    fun_prop
  have hFU (n : ℕ) {x : Vec d} (hx : x ∈ tsupport u.toFun) : F (a n) x ∈ U := by
    rw [← hU.interior_eq]
    exact hconv.combo_interior_closure_mem_interior (hU.interior_eq.symm ▸ hc) (hUV hx).1
      (sub_pos.mpr (ha₁ n)) (ha n).le (sub_add_cancel _ _)
  have hFV : ∀ᶠ b : ℝ in 𝓝 1, ∀ x ∈ tsupport u.toFun, F b x ∈ V := by
    apply hcomp.eventually_forall_of_forall_eventually
    intro x hx
    apply hF.continuousAt
    apply hV.mem_nhds
    simpa only [F, sub_self, zero_smul, one_smul, zero_add] using (hUV hx).2
  have hsupp (n : ℕ) : tsupport (v n).toFun ⊆ F (a n) '' tsupport u.toFun := by
    have hcont : Continuous (F (a n)) := hF.comp (continuous_const.prodMk continuous_id)
    apply closure_minimal _ (hcomp.image hcont).isClosed
    intro x hx
    let y := (a n)⁻¹ • (x - c) + c
    have hy : y ∈ tsupport u.toFun := by
      apply subset_tsupport
      intro hy
      apply hx
      rw [hVfun, hy, mul_zero]
    refine ⟨y, hy, ?_⟩
    dsimp only [F, y]
    rw [smul_add, smul_inv_smul₀ (ha n).ne', sub_smul, one_smul]
    abel
  have hmem : ∀ᶠ n in atTop, (w n).toW1pGraph ∈ (w10pGraphClosedSubmodule (p := q) hD).toSubmodule := by
    filter_upwards [hlim.eventually hFV] with n hn
    have hcont : Continuous (F (a n)) := hF.comp (continuous_const.prodMk continuous_id)
    apply DeRham.restrict_mem_w10pGraph_of_compact_support (by norm_num) ENNReal.ofNat_ne_top hD (v n)
      ((hcomp.image hcont).of_isClosed_subset isClosed_closure (hsupp n))
    exact (hsupp n).trans (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hFU n hx, hn x hx⟩)
  have huLp : MemLp u.toFun 2 volume := by simpa only [MemL2On, MemLpOn, volumeOn, Measure.restrict_univ] using u.memL2
  have hgrad (i : Fin d) : MemLp (fun x => u.grad x i) 2 volume := by
    simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using u.gradMemL2 i
  have hDvol : volumeOn D ≤ (volume : Measure (Vec d)) := Measure.restrict_le_self
  have hv : Tendsto (fun n => eLpNorm ((w n).toFun - uD.toFun) q (volumeOn D)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_centered_amplitude huLp c ha (fun n => (ha₁ n).le) hlim)
      (fun _ => zero_le) fun n => ?_
    have he : (w n).toFun - uD.toFun =
        fun x => a n * u.toFun ((a n)⁻¹ • (x - c) + c) - u.toFun x := by
      funext x
      change (v n).toFun x - u.toFun x = _
      rw [hVfun]
    rw [he]
    exact eLpNorm_mono_measure _ hDvol
  have hg (i : Fin d) :
      Tendsto (fun n => eLpNorm (fun x => (w n).grad x i - uD.grad x i) q (volumeOn D)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_centered_dilate (hgrad i) c ha (fun n => (ha₁ n).le) hlim)
      (fun _ => zero_le) fun n => ?_
    have he : (fun x => (w n).grad x i - uD.grad x i) =
        fun x => u.grad ((a n)⁻¹ • (x - c) + c) i - u.grad x i := by
      funext x
      change (v n).grad x i - u.grad x i = _
      rw [hVgrad]
    rw [he]
    exact eLpNorm_mono_measure _ hDvol
  have hgraph := (w10pGraphClosedSubmodule (p := q) hD).isClosed.mem_of_tendsto
    (uD.tendsto_toW1pGraph_of_tendsto_eLpNorm w hv hg) hmem
  obtain ⟨v₀, hv₀⟩ := H10Graph.exists_toH10Function hD ⟨uD.toW1pGraph, hgraph⟩
  have he : v₀.toH1Function.toW1pFunction.toW1pGraph = uD.toW1pGraph :=
    congrArg Subtype.val hv₀
  refine ⟨v₀.toH1Function.toW1pFunction, v₀.hasSupportedSmoothApproximation, ?_, ?_⟩
  · have ht := v₀.toH1Function.toW1pFunction.coeFn_toW1pGraph_fst
    rw [he] at ht
    exact ht.symm.trans uD.coeFn_toW1pGraph_fst
  · have ht := v₀.toH1Function.toW1pFunction.coeFn_toW1pGraph_snd
    rw [he] at ht
    filter_upwards [ht.symm.trans uD.coeFn_toW1pGraph_snd] with x hx
    exact congrArg HilbertVec.toVec hx

end IsotropicDrift.Construction

end
