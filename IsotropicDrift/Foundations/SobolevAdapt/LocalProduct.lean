/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
public import PDEFoundation.Sobolev.W1p.Local
import IsotropicDrift.Foundations.SobolevAdapt.LocalBoundedness
import PDEFoundation.Sobolev.W1p.Product
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.H1.ZeroExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Local Sobolev multiplication on compactly contained domains

The product used in Section 2 of an earlier version and
Section 9 of an earlier version is an `H¹) product on every open set
compactly contained in the region where the coefficient is locally
`W^{1,2d}`.
-/

public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open PDE MeasureTheory Filter Set
open scoped ENNReal

private theorem exists_ball_compactly_contained {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) {x : Vec d} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ euclideanClosedBall x R ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨r / 2, half_pos hr, (euclideanClosedBall_subset_supClosedBall (half_pos hr).le).trans
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub)⟩

/-- A locally `W^{1,2d}` coefficient is essentially bounded on each
compactly contained open set. -/
theorem memLp_top_of_w1pLoc {d : ℕ} (hd : 0 < d) {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U)
    {a : Vec d → ℝ} (ha : W1pLoc U (ENNReal.ofReal (2 * d)) a) :
    MemLpOn V ∞ a := by
  classical
  obtain ⟨w, hw⟩ := ha.exists_w1pFunction hV hVc hVU
  choose r hr hsub using fun x : U => exists_ball_compactly_contained hU x.property
  let B (x : U) := euclideanBall (x : Vec d) (r x)
  have hm (x : U) : MemLpOn (B x) ∞ a := by
    obtain ⟨v, hv⟩ := ha.exists_euclideanBall (hr x) (hsub x)
    exact (memLp_congr_ae hv).mp (memLp_top_of_w1p_twoMul hd (2 * r x)
      (isOpenBoundedConvexDomain_euclideanBall (x : Vec d) (hr x))
      (hasEuclideanDiameterLE_euclideanBall (x : Vec d) (hr x))
      (volume_euclideanBall_pos (x : Vec d) (hr x)) v)
  have hcover : closure V ⊆ ⋃ x : U, B x := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hVU hx⟩, ?_⟩
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (hr ⟨x, hVU hx⟩)).mpr
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr ⟨x, hVU hx⟩
  obtain ⟨t, ht⟩ := hVc.elim_finite_subcover B (fun x => isOpen_euclideanBall _ _) hcover
  let C (x : U) := eLpNormEssSup a (volumeOn (B x))
  have hC (x : U) : C x < ⊤ := by
    exact eLpNormEssSup_le_eLpNorm_top.trans_lt (MemLp.eLpNorm_lt_top (hm x))
  let M : ℝ≥0∞ := ∑ x ∈ t, C x
  have hM : M < ⊤ := ENNReal.sum_lt_top.mpr fun x _ => hC x
  have hbound : ∀ᵐ y ∂volumeOn V, ‖a y‖ₑ ≤ M := by
    refine ae_mono (Measure.restrict_mono (subset_closure.trans ht) le_rfl) ?_
    apply (ae_restrict_biUnion_finset_iff (μ := volume) B t (fun y => ‖a y‖ₑ ≤ M)).mpr
    intro x hx
    have hsum : C x ≤ M := Finset.single_le_sum (f := C) (fun _ _ => bot_le) hx
    exact (ae_le_eLpNormEssSup (f := a) (μ := volumeOn (B x))).mono
      fun _ hy => hy.trans hsum
  refine memLp_top_of_bound (MemLp.aestronglyMeasurable ((memLp_congr_ae hw).mp w.memLp)) M.toReal ?_
  filter_upwards [hbound] with x hx
  have hreal := ENNReal.toReal_mono hM.ne hx
  simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
    using hreal

/-- An `H¹` function has the critical Sobolev integrability on each
compactly contained set. -/
theorem memLp_sobolevConjugate_two_on_compactSubset {d : ℕ} (hd : 3 ≤ d)
    {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) (u : H1Function U) :
    MemLpOn V (ENNReal.ofReal (sobolevConjugate d 2)) u.toFun := by
  obtain ⟨K, hK, hKcl, hVK, hKU⟩ := exists_compact_closed_between hVc hU hVU
  obtain ⟨χ, hχ, -, hs, hplateau⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_interior isClosed_closure hVK
  have hsK : tsupport χ ⊆ K := by
    unfold tsupport
    rw [hs]
    exact closure_minimal interior_subset hKcl
  have hχc : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport _) hsK
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let v := (u.toW1pFunction.mulContDiffHasCompactSupport hχ hχc).toH1Function
  have hv : v.toFun = fun x => χ x * u.toFun x :=
    W1pFunction.mulContDiffHasCompactSupport_toFun u.toW1pFunction hχ hχc
  let w := Ch4Infra.toH10OfCompact hU v (hsK.trans hKU) hχc
    (fun x _ hx => by
      rw [hv]
      change χ x * u.toFun x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  have heq : w.toH1Function.toFun =ᵐ[volumeOn V] u.toFun := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    change v.toFun x = u.toFun x
    rw [hv]
    change χ x * u.toFun x = u.toFun x
    rw [(hplateau x).mp (subset_closure hx), one_mul]
  exact (memLp_congr_ae heq).mp (memLpOn_mono (subset_closure.trans hVU)
    (memLp_sobolevConjugate_two_of_h10 hd w))

/-- The local product rule on every open `V ⋐ U`. The local witness for
the coefficient supplies its weak gradient on `V`, and its value agrees
a.e. with the prescribed coefficient. -/
theorem exists_h1_mul_of_w1pLoc {d : ℕ} (hd : 3 ≤ d) {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U)
    {a : Vec d → ℝ} (ha : W1pLoc U (ENNReal.ofReal (2 * d)) a) (u : H1Function U) :
    ∃ (aV : W1pFunction V (ENNReal.ofReal (2 * d))) (w : H1Function V),
      aV.toFun =ᵐ[volumeOn V] a ∧
      w.toFun =ᵐ[volumeOn V] (fun x => a x * u.toFun x) ∧
      w.grad = fun x i => aV.toFun x * u.grad x i + u.toFun x * aV.grad x i := by
  obtain ⟨aV, haV⟩ := ha.exists_w1pFunction hV hVc hVU
  have haTop : MemLpOn V ∞ aV.toFun :=
    (memLp_congr_ae haV).mpr (memLp_top_of_w1pLoc (by omega) hU hV hVc hVU ha)
  have hfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  let : IsFiniteMeasure (volumeOn V) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hfin.lt_top⟩
  let q := ENNReal.ofReal (2 * d / ((d : ℝ) - 1))
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * d)) q 2 := holderTriple_two_mul_dim d hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hq : q ≤ ENNReal.ofReal (sobolevConjugate d 2) := by
    apply ENNReal.ofReal_le_ofReal
    unfold sobolevConjugate
    rw [mul_comm (2 : ℝ) (d : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  let w := mulH1 hV hfin hp aV haTop (u.restrict hV (subset_closure.trans hVU))
    ((memLp_sobolevConjugate_two_on_compactSubset hd hU hV hVc hVU u).mono_exponent hq)
  exact ⟨aV, w, haV, haV.mono fun x hx => by change aV.toFun x * _ = a x * _; simp only [hx, H1Function.restrict_toFun], rfl⟩

/-- A locally `W^{1,2d}` coefficient times a smooth compactly supported
test function is a legitimate `H¹₀(U)` test. Its weak gradient on the
compactly contained test neighborhood is given by the product rule. -/
theorem exists_h10_mul_test_of_w1pLoc {d : ℕ} (hd : 0 < d) {U : Set (Vec d)}
    (hU : IsOpen U) {a : Vec d → ℝ} (ha : W1pLoc U (ENNReal.ofReal (2 * d)) a)
    (φ : WeakTestFunction U) :
    ∃ (V : Set (Vec d)) (aV : W1pFunction V (ENNReal.ofReal (2 * d))) (w : H10Function U),
      IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧ tsupport φ.toFun ⊆ V ∧
      aV.toFun =ᵐ[volumeOn V] a ∧
      w.toH1Function.toFun =ᵐ[volumeOn U] (fun x => a x * φ.toFun x) ∧
      Set.EqOn w.toH1Function.grad (fun x i =>
        φ.toFun x * aV.grad x i + aV.toFun x * φ.partialDeriv i x) V := by
  obtain ⟨K, hK, hKcl, hs, hKU⟩ := exists_compact_closed_between
    φ.hasCompactSupport hU φ.tsupport_subset
  let V := interior K
  have hV : IsOpen V := isOpen_interior
  have hVK : closure V ⊆ K := closure_minimal interior_subset hKcl
  have hVc : IsCompact (closure V) := hK.of_isClosed_subset isClosed_closure hVK
  have hVU : V ⊆ U := subset_closure.trans (hVK.trans hKU)
  obtain ⟨aV, haV⟩ := ha.exists_w1pFunction hV hVc (hVK.trans hKU)
  have hfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨L, hL, hLip⟩ := Ch4Infra.EucLip.of_contDiff_hasCompactSupport
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  obtain ⟨M, hM⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hAbs : ∀ x, |φ.toFun x| ≤ M := fun x => by simpa using hM x
  let v := Ch4Infra.mulLipH10 hV (w1pToH1 hfin hp aV) hLip hL hAbs φ.hasCompactSupport hs
  let w := v.zeroExtend hU hV hVU
  refine ⟨V, aV, w, hV, hVc, hVK.trans hKU, hs, haV, ?_, ?_⟩
  · have h := (ae_restrict_iff' hV.measurableSet).mp haV
    filter_upwards [ae_restrict_of_ae (s := U) h] with x hx
    rw [H10Function.zeroExtend_toFun]
    by_cases hxV : x ∈ V
    · rw [Set.indicator_of_mem hxV]
      change φ.toFun x * aV.toFun x = a x * φ.toFun x
      rw [hx hxV, mul_comm]
    · rw [Set.indicator_of_notMem hxV, image_eq_zero_of_notMem_tsupport (fun hx => hxV (hs hx)),
        mul_zero]
  · intro x hx
    rw [H10Function.zeroExtend_grad, Set.indicator_of_mem hx]
    rfl

end IsotropicDrift.Foundations.SobolevAdapt
