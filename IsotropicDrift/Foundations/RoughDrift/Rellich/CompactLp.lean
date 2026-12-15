/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Rellich.Subcritical
public import IsotropicDrift.Foundations.RoughDrift.Rellich.Adjoint
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import PDEFoundation.Sobolev.H1.ZeroBoundaryRepresentative

/-!
# Compact Sobolev operators at subcritical exponents

Graph-level inclusion `H¹₀(U) → L^q(U)`, `q < 2*`, and its dual.
-/

public section

open Filter Set MeasureTheory PDE
open scoped ENNReal Topology Uniformity

namespace IsotropicDrift.Foundations.RoughDrift.Rellich

noncomputable section

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} {W : Set (Vec d)}

private theorem memLp_graph_value (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} (hq : q ≤ sobolevTwoStar d)
    (z : H10Graph hW) : MemLp (h10ToL2 hW z : Vec d → ℝ) q (volumeOn W) := by
  let _ : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWB.measure_lt_top.ne
  obtain ⟨u, rfl⟩ := H10Graph.exists_toH10Function hW z
  have hu : MemLp u.toFun (sobolevTwoStar d) (volumeOn W) :=
    memLp_iff.mpr ((eLpNorm_twoStar_le_graph_norm hd hW u).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top))
  rw [h10ToL2_toH10Graph]
  exact (memLp_congr_ae u.memL2.coeFn_toLp).mpr (hu.mono_exponent hq)

private def h10ToLpLinear (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} (hq : q ≤ sobolevTwoStar d) :
    H10Graph hW →ₗ[ℝ] ScalarLp W q where
  toFun z := (memLp_graph_value hd hW hWB hq z).toLp (h10ToL2 hW z)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(memLp_graph_value hd hW hWB hq (x + y)).coeFn_toLp,
      (memLp_graph_value hd hW hWB hq x).coeFn_toLp,
      (memLp_graph_value hd hW hWB hq y).coeFn_toLp,
      Lp.coeFn_add ((memLp_graph_value hd hW hWB hq x).toLp (h10ToL2 hW x))
        ((memLp_graph_value hd hW hWB hq y).toLp (h10ToL2 hW y)),
      Lp.coeFn_add (h10ToL2 hW x) (h10ToL2 hW y)] with t hxy hx hy hsum hsum2
    rw [hxy, hsum, Pi.add_apply, hx, hy, map_add, hsum2, Pi.add_apply]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(memLp_graph_value hd hW hWB hq (c • x)).coeFn_toLp,
      (memLp_graph_value hd hW hWB hq x).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_graph_value hd hW hWB hq x).toLp (h10ToL2 hW x)),
      Lp.coeFn_smul c (h10ToL2 hW x)] with t hcx hx hsmul hsmul2
    simp only [RingHom.id_apply]
    rw [hcx, hsmul, Pi.smul_apply, hx, map_smul, hsmul2, Pi.smul_apply]

private theorem coeFn_h10ToLpLinear (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} (hq : q ≤ sobolevTwoStar d)
    (u : H10Function W) :
    ⇑(h10ToLpLinear hd hW hWB hq (u.toH10Graph hW)) =ᵐ[volumeOn W] u.toFun := by
  refine (memLp_graph_value hd hW hWB hq _).coeFn_toLp.trans ?_
  rw [h10ToL2_toH10Graph]
  exact u.memL2.coeFn_toLp

private theorem totallyBounded_of_convergent_subseq {E : Type*} [UniformSpace E]
    {S : Set E} (hS : ∀ u : ℕ → E, (∀ n, u n ∈ S) →
      ∃ v : E, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 v)) :
    TotallyBounded S := by
  -- The separated-sequence argument from Mathlib's IsSeqCompact.totallyBounded.
  intro V hV
  by_contra! h
  obtain ⟨u, hu, hsep⟩ : ∃ u : ℕ → E, (∀ n, u n ∈ S) ∧
      ∀ n m, m < n → u m ∉ UniformSpace.ball (u n) V := by
    simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at h
    simpa only [forall_and, forall_mem_image, not_and] using! seq_of_forall_finite_exists h
  obtain ⟨v, k, hk, hkv⟩ := hS u hu
  obtain ⟨N, hN⟩ := hkv.cauchySeq.mem_entourage hV
  exact hsep (k (N + 1)) (k N) (hk (Nat.lt_add_one N)) (hN (N + 1) N N.le_succ le_rfl)

private theorem isCompactOperator_h10ToLpLinear (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d) :
    IsCompactOperator (h10ToLpLinear hd hW hWB hq.le) := by
  classical
  let f := h10ToLpLinear hd hW hWB hq.le
  let S := Set.image f (Metric.closedBall 0 1)
  let _ : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWB.measure_lt_top.ne
  have hS : TotallyBounded S := totallyBounded_of_convergent_subseq fun u hu => by
    choose z hz hzu using hu
    choose w hw using fun n => H10Graph.exists_toH10Function hW (z n)
    have hwbound : ∃ C : ℝ, ∀ n, ‖(w n).toH10Graph hW‖ ≤ C := ⟨1, fun n => by
      rw [hw]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz n⟩
    obtain ⟨v, k, hk, hv, hconv⟩ :=
      exists_subseq_tendsto_subcritical hd hW hWB w hwbound
    have hvq := hv.mono_exponent hq.le
    refine ⟨hvq.toLp v, k, hk, Lp.tendsto_Lp_of_tendsto_eLpNorm v hvq ?_⟩
    refine (hconv q Fact.out hq).congr' (Eventually.of_forall fun n => ?_)
    apply eLpNorm_congr_ae
    have hrep : ⇑(u (k n)) =ᵐ[volumeOn W] (w (k n)).toFun := by
      rw [← hzu, ← hw]
      exact coeFn_h10ToLpLinear hd hW hWB hq.le (w (k n))
    exact hrep.symm.sub EventuallyEq.rfl
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall f zero_lt_one).mpr
    (hS.closure.isCompact_of_isClosed isClosed_closure)

/-- The canonical continuous inclusion of the zero-trace graph into a
subcritical `L^q(W)`. -/
def h10ToLp (hd : 3 ≤ d) (hW : IsOpen W) (hWB : Bornology.IsBounded W)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d) :
    H10Graph hW →L[ℝ] ScalarLp W q :=
  ContinuousLinearMap.mkOfIsCompactOperator (isCompactOperator_h10ToLpLinear hd hW hWB hq)

/-- The subcritical inclusion returns the value of the original representative
almost everywhere. -/
theorem coeFn_h10ToLp_toH10Graph (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d)
    (u : H10Function W) :
    ⇑(h10ToLp hd hW hWB hq (u.toH10Graph hW)) =ᵐ[volumeOn W] u.toFun :=
  coeFn_h10ToLpLinear hd hW hWB hq.le u

/-- The zero-trace inclusion into `L^q(W)` is compact for every subcritical
exponent `q ≥ 1`. -/
theorem isCompactOperator_h10ToLp (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d) :
    IsCompactOperator (h10ToLp hd hW hWB hq) :=
  isCompactOperator_h10ToLpLinear hd hW hWB hq

/-- The continuous dual of the subcritical inclusion is compact. This is the
operator used after the `L^{q'}` Hölder pairing in the drift argument. -/
theorem isCompactOperator_precomp_h10ToLp (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d) :
    IsCompactOperator (ContinuousLinearMap.precomp ℝ (h10ToLp hd hW hWB hq) :
      (ScalarLp W q →L[ℝ] ℝ) →L[ℝ] (H10Graph hW →L[ℝ] ℝ)) :=
  isCompactOperator_precomp_dual (isCompactOperator_h10ToLp hd hW hWB hq)

/-- The exponent used for the drift pairing is in the subcritical range. -/
theorem drift_exponent_bounds (hd : 3 ≤ d) :
    1 ≤ ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 1)) ∧
      ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 1)) < sobolevTwoStar d := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h₁ : 0 < (d : ℝ) - 1 := by linarith
  have h₂ : 0 < (d : ℝ) - 2 := by linarith
  have hn : 0 < 2 * (d : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ h₁).mpr (by linarith))
  · rw [sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd, sobolevConjugate, mul_comm (d : ℝ)]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hn h₂)).mpr
      (div_lt_div_of_pos_left hn h₂ (by linarith))

/-- The Hölder pairing with zero-trace tests is a compact map from
`L^{q'}(W)` to the continuous dual of the zero-trace graph. -/
theorem isCompactOperator_dualPairing_h10ToLp (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d) :
    IsCompactOperator
      ((ContinuousLinearMap.precomp (E := H10Graph hW) (F := ScalarLp W q)
        (σ := RingHom.id ℝ) (τ := RingHom.id ℝ) (ρ := RingHom.id ℝ) ℝ
        (h10ToLp hd hW hWB hq)).comp
        (scalarLpDualPairing W q).flip) :=
  (isCompactOperator_precomp_h10ToLp hd hW hWB hq).comp_clm (scalarLpDualPairing W q).flip

end

end IsotropicDrift.Foundations.RoughDrift.Rellich
