/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A compactly supported extension of a local `W^{1,q}` function

The cutoff `φ` of Section 11: of compact support in `B_{1.8}`, equal to `1` on `B_{1.7}`,
so that `∇(φ d_F) ∈ L^p` on all of `ℝ^d`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE

variable {d : ℕ}

private theorem exists_patch_smooth_cutoff (x₀ : Vec d) {R : ℝ} (hR : 0 < R) :
    ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ x ∈ eBall x₀ (1.74 * R), φ x = 1) ∧
      (∀ x, x ∉ eBall x₀ (1.75 * R) → φ x = 0) := by
  let s : Vec d → ℝ := fun x => ∑ i, (x i - x₀ i) ^ 2
  have hs : ContDiff ℝ (⊤ : ℕ∞) s :=
    ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2
  have hs' (x : Vec d) : s x = vecEuclideanNorm (x - x₀) ^ 2 := by
    rw [vecEuclideanNorm_sq]
    simp only [s, vecNormSq, vecDot, Pi.sub_apply, sq]
  let a : ℝ := (1.74 * R) ^ 2
  let b : ℝ := (1.75 * R) ^ 2
  have hab : 0 < b - a := by
    have : b - a = 0.0349 * R ^ 2 := by simp only [a, b]; ring
    rw [this]; positivity
  refine ⟨fun x => Real.smoothTransition ((b - s x) / (b - a)),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hs).div_const _), ?_, ?_⟩
  · intro x hx
    change vecEuclideanNorm (x - x₀) < 1.74 * R at hx
    refine Real.smoothTransition.one_of_one_le ((one_le_div hab).mpr ?_)
    have : s x ≤ a := by
      rw [hs']
      exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hx.le 2
    linarith only [this]
  · intro x hx
    have hx' : 1.75 * R ≤ vecEuclideanNorm (x - x₀) := not_lt.mp hx
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hab.le)
    have : b ≤ s x := by
      rw [hs']
      exact pow_le_pow_left₀ (by positivity) hx' 2
    linarith only [this]

private theorem isCompact_closedEBall (x₀ : Vec d) (r : ℝ) :
    IsCompact {x : Vec d | vecEuclideanNorm (x - x₀) ≤ r} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const) ?_
  exact (Metric.isBounded_closedBall (x := x₀) (r := r)).subset fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans hx

/-- A function in `W^{1,q}_loc(B_{1.8R})`, `q ≥ 1`, agrees on `B_{1.7R}` with a function of
`W^{1,q}(ℝ^d)`, and the gradients agree there (Section 11). -/
theorem patch_exists_global_w1p (x₀ : Vec d) {R : ℝ} (hR : 0 < R) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsW1pLocOnWithGrad (eBall x₀ (1.8 * R)) q u Du) :
    ∃ w : W1pFunction (univ : Set (Vec d)) q,
      (∀ x ∈ eBall x₀ (1.7 * R), w.toFun x = u x) ∧
      ∀ x ∈ eBall x₀ (1.7 * R), w.grad x = Du x := by
  obtain ⟨hloc, hweak, hgrad⟩ := h
  obtain ⟨φ, hφ, hφ1, hφ0⟩ := exists_patch_smooth_cutoff x₀ hR
  let S : Set (Vec d) := {x | vecEuclideanNorm (x - x₀) ≤ 1.75 * R}
  have hS : IsCompact S := isCompact_closedEBall _ _
  have hSB : S ⊆ eBall x₀ (1.8 * R) := fun x hx =>
    lt_of_le_of_lt (show vecEuclideanNorm (x - x₀) ≤ 1.75 * R from hx)
      (mul_lt_mul_of_pos_right (by norm_num) hR)
  have hSm : MeasurableSet S := hS.measurableSet
  have hts : tsupport φ ⊆ S := by
    refine closure_minimal (fun x hx => ?_) hS.isClosed
    by_contra hxS
    refine hx (hφ0 x fun hxB => hxS ?_)
    exact (show vecEuclideanNorm (x - x₀) < 1.75 * R from hxB).le
  have hφc : HasCompactSupport φ := hS.of_isClosed_subset (isClosed_tsupport _) hts
  -- the derivative of the cutoff
  let g : Fin d → Vec d → ℝ := fun i x => fderiv ℝ φ x (basisVec i)
  have hg : ∀ i, Continuous (g i) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg0 : ∀ i x, x ∉ S → g i x = 0 := by
    intro i x hx
    have : fderiv ℝ φ x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hc => hx (hts (tsupport_fderiv_subset ℝ hc))
    simp only [g, this, zero_apply]
  -- integrability of `u` on `S`
  have huS : MemLp u q (volume.restrict S) := by
    let V := eBall x₀ (1.76 * R)
    have hVc : closure V ⊆ {x : Vec d | vecEuclideanNorm (x - x₀) ≤ 1.76 * R} :=
      closure_minimal (fun x hx => (show vecEuclideanNorm (x - x₀) < 1.76 * R from hx).le)
        (isCompact_closedEBall _ _).isClosed
    have hVB : closure V ⊆ eBall x₀ (1.8 * R) := fun x hx =>
      lt_of_le_of_lt (show vecEuclideanNorm (x - x₀) ≤ 1.76 * R from hVc hx)
        (mul_lt_mul_of_pos_right (by norm_num) hR)
    obtain ⟨v, hv⟩ := hloc V (eBall_isOpen _ _)
      ((isCompact_closedEBall x₀ (1.76 * R)).of_isClosed_subset isClosed_closure hVc) hVB
    have : MemLp u q (volume.restrict V) := MemLp.ae_eq hv v.memLp
    refine this.mono_measure (Measure.restrict_mono_set _ fun x hx => ?_)
    exact lt_of_le_of_lt (show vecEuclideanNorm (x - x₀) ≤ 1.75 * R from hx)
      (mul_lt_mul_of_pos_right (by norm_num) hR)
  have hDS : ∀ i, MemLp (fun x => Du x i) q (volume.restrict S) := hgrad S hS hSB
  -- a function supported in `S` which is bounded times an `L^q(S)` function
  have hmul : ∀ (b f : Vec d → ℝ), Continuous b → (∀ x, x ∉ S → b x = 0) →
      MemLp f q (volume.restrict S) → MemLp (fun x => b x * f x) q volume := by
    intro b f hb hb0 hf
    have : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hb.continuousOn
    have hbS : MemLp b ⊤ (volume.restrict S) :=
      MemLp.of_bound hb.aestronglyMeasurable M ((ae_restrict_iff' hSm).mpr (ae_of_all _ hM))
    have h : MemLp (fun x => b x * f x) q (volume.restrict S) := hbS.fun_mul hf
    have he : S.indicator (fun x => b x * f x) = fun x => b x * f x := by
      funext x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hb0 x hx, zero_mul]
    rw [← he]
    exact (memLp_indicator_iff_restrict hSm).mpr h
  have hφS : ∀ x, x ∉ S → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hc => hx (hts hc)
  have hval : MemLp (fun x => φ x * u x) q volume := hmul φ u hφ.continuous hφS huS
  have hder : ∀ i, MemLp (fun x => φ x * Du x i + g i x * u x) q volume := fun i =>
    (hmul φ _ hφ.continuous hφS (hDS i)).add (hmul (g i) u (hg i) (hg0 i) huS)
  have hweakW : HasWeakGradientOn univ (fun x => φ x * u x)
      (fun x i => φ x * Du x i + g i x * u x) := by
    intro i ψ hψ hψc _
    let B := eBall x₀ (1.8 * R)
    have hB : MeasurableSet B := (eBall_isOpen _ _).measurableSet
    -- the test function `φ ψ` on `B`
    have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ x * ψ x) := hφ.mul hψ
    have hprodc : HasCompactSupport (fun x => φ x * ψ x) := hφc.mul_right
    have hprodt : tsupport (fun x => φ x * ψ x) ⊆ B :=
      (tsupport_mul_subset_left (f := φ) (g := ψ)).trans (hts.trans hSB)
    have hw := hweak i _ hprod hprodc hprodt
    have hd : ∀ x, fderiv ℝ (fun x => φ x * ψ x) x (basisVec i) =
        φ x * fderiv ℝ ψ x (basisVec i) + ψ x * g i x := by
      intro x
      rw [fderiv_fun_mul ((hφ.differentiable (by simp)) x) ((hψ.differentiable (by simp)) x)]
      simp only [add_apply, smul_apply, smul_eq_mul, g]
    have : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
    -- integrability of the three products
    have hI : ∀ (b c f : Vec d → ℝ), Continuous b → Continuous c → (∀ x, x ∉ S → b x = 0) →
        MemLp f q (volume.restrict S) → Integrable (fun x => b x * f x * c x) volume := by
      intro b c f hb hc hb0 hf
      have hfi : IntegrableOn f S volume := hf.integrable hq
      have hbc : ContinuousOn (fun x => b x * c x) S := (hb.mul hc).continuousOn
      have h := hfi.continuousOn_mul hbc hS
      have h' : IntegrableOn (fun x => b x * f x * c x) S volume :=
        h.congr_fun (fun x _ => by ring) hSm
      refine h'.integrable_of_forall_notMem_eq_zero fun x hx => ?_
      rw [hb0 x hx, zero_mul, zero_mul]
    have hψd : Continuous (fun x => fderiv ℝ ψ x (basisVec i)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h1 : Integrable (fun x => φ x * u x * fderiv ℝ ψ x (basisVec i)) volume :=
      hI φ _ u hφ.continuous hψd hφS huS
    have h2 : Integrable (fun x => g i x * u x * ψ x) volume :=
      hI (g i) ψ u (hg i) hψ.continuous (hg0 i) huS
    have h3 : Integrable (fun x => φ x * Du x i * ψ x) volume :=
      hI φ ψ _ hφ.continuous hψ.continuous hφS (hDS i)
    have hzero : ∀ x, x ∉ B → φ x = 0 ∧ g i x = 0 := fun x hx =>
      ⟨hφS x fun h => hx (hSB h), hg0 i x fun h => hx (hSB h)⟩
    have hL : (∫ x in B, u x * fderiv ℝ (fun x => φ x * ψ x) x (basisVec i)) =
        (∫ x, φ x * u x * fderiv ℝ ψ x (basisVec i)) + ∫ x, g i x * u x * ψ x := by
      rw [← integral_add h1 h2]
      refine (setIntegral_congr_fun (g := fun x => φ x * u x * fderiv ℝ ψ x (basisVec i) +
        g i x * u x * ψ x) hB fun x _ => ?_).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
      · dsimp only; rw [hd]; ring
      · rw [(hzero x hx).1, (hzero x hx).2]; ring
    have hRr : (∫ x in B, Du x i * (φ x * ψ x)) = ∫ x, φ x * Du x i * ψ x := by
      refine (setIntegral_congr_fun (g := fun x => φ x * Du x i * ψ x) hB
        fun x _ => ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
      · dsimp only; ring
      · rw [(hzero x hx).1]; ring
    rw [hL, hRr] at hw
    rw [Measure.restrict_univ]
    have hsum : (∫ x, (φ x * Du x i + g i x * u x) * ψ x) =
        (∫ x, φ x * Du x i * ψ x) + ∫ x, g i x * u x * ψ x := by
      rw [← integral_add h3 h2]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hsum]
    linarith only [hw]
  refine ⟨⟨fun x => φ x * u x, fun x i => φ x * Du x i + g i x * u x, ?_, ?_, hweakW⟩, ?_, ?_⟩
  · exact hval.mono_measure Measure.restrict_le_self
  · exact fun i => (hder i).mono_measure Measure.restrict_le_self
  · intro x hx
    change φ x * u x = u x
    rw [hφ1 x (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR.le) hx), one_mul]
  · intro x hx
    funext i
    have hx' : x ∈ eBall x₀ (1.74 * R) :=
      eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR.le) hx
    have hconst : φ =ᶠ[nhds x] fun _ => 1 :=
      Filter.eventuallyEq_of_mem ((eBall_isOpen _ _).mem_nhds hx') hφ1
    have : g i x = 0 := by
      simp only [g, hconst.fderiv_eq, fderiv_const_apply, zero_apply]
    change φ x * Du x i + g i x * u x = Du x i
    rw [hφ1 x hx', this, one_mul, zero_mul, add_zero]

end IsotropicDrift.Foundations.PatchBounds
