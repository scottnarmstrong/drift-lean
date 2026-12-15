/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import IsotropicDrift.Foundations.MeasTools.LinearSolve
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Measurable dependence of solutions of coercive variational problems

The solution of `B a (u a) v = F a v` (all `v`), with `B a` bounded and coercive, depends
measurably on the parameter `a` as soon as the entries `B a (e i) (e j)` and the loads `F a (e i)`
are measurable for a sequence `e` with dense span. The proof is the Galerkin method: the
approximate solutions in the spans of `e 0, …, e (N-1)` solve linear systems with measurable
coefficients and converge by Céa's lemma (Section 10; Section 11).
Neither symmetry of `B a` nor uniformity of the coercivity and continuity constants in `a` is
needed. For a minimiser over an affine space `P + V`, apply this on `V` with the shifted load.
-/

public section

open MeasureTheory Filter Topology Submodule Set

namespace IsotropicDrift.Foundations

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Measurability of the entries extends from a family `e` to its linear span. -/
private theorem measurable_bilin_of_mem_span (e : ℕ → H) (B : α → H →L[ℝ] H →L[ℝ] ℝ)
    (hB : ∀ i j, Measurable fun a => B a (e i) (e j)) {v w : H} (hv : v ∈ span ℝ (range e))
    (hw : w ∈ span ℝ (range e)) : Measurable fun a => B a v w := by
  have h1 : ∀ i, Measurable fun a => B a (e i) w := by
    intro i
    induction hw using span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hB i j
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add]
      exact Measurable.fun_add hx hy
    | smul c x _ hx => simpa only [map_smul, smul_eq_mul] using hx.const_mul c
  induction hv using span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h1 i
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, add_apply]
    exact Measurable.fun_add hx hy
  | smul c x _ hx =>
    simpa only [map_smul, smul_apply, smul_eq_mul] using hx.const_mul c

/-- Measurability of the loads extends from a family `e` to its linear span. -/
private theorem measurable_load_of_mem_span (e : ℕ → H) (F : α → H →L[ℝ] ℝ)
    (hF : ∀ i, Measurable fun a => F a (e i)) {v : H} (hv : v ∈ span ℝ (range e)) :
    Measurable fun a => F a v := by
  induction hv using span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hF i
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact Measurable.fun_add hx hy
  | smul c x _ hx => simpa only [map_smul, smul_eq_mul] using hx.const_mul c

/-- The Galerkin solutions in a finite-dimensional subspace of the span of `e` form a measurable
map. -/
private theorem exists_measurable_galerkin [MeasurableSpace H] [BorelSpace H] (e : ℕ → H)
    (B : α → H →L[ℝ] H →L[ℝ] ℝ) (F : α → H →L[ℝ] ℝ)
    (hco : ∀ a, ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ B a v v)
    (hB : ∀ i j, Measurable fun a => B a (e i) (e j)) (hF : ∀ i, Measurable fun a => F a (e i))
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] (hV : V ≤ span ℝ (range e)) :
    ∃ g : α → H, Measurable g ∧ (∀ a, g a ∈ V) ∧ ∀ a, ∀ v ∈ V, B a (g a) v = F a v := by
  classical
  let b := Module.finBasis ℝ V
  let M : α → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    fun a => Matrix.of fun i j => B a (b j : H) (b i : H)
  let f : α → Fin (Module.finrank ℝ V) → ℝ := fun a i => F a (b i : H)
  have hM : Measurable M := Measurable.of_eval_matrix _ fun i j =>
    measurable_bilin_of_mem_span e B hB (hV (b j).2) (hV (b i).2)
  have hf : Measurable f := Measurable.of_eval fun i =>
    measurable_load_of_mem_span e F hF (hV (b i).2)
  let w : (Fin (Module.finrank ℝ V) → ℝ) → H := fun c => ∑ j, c j • (b j : H)
  have hMw : ∀ a c i, (M a).mulVec c i = B a (w c) (b i : H) := by
    intro a c i
    simp only [M, w, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul, mul_comm]
  have hdet : ∀ a, (M a).det ≠ 0 := by
    intro a hzero
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hzero
    apply hc0
    have hself : B a (w c) (w c) = 0 := by
      have hsum : B a (w c) (w c) = ∑ i, c i * B a (w c) (b i : H) := by
        conv_lhs => arg 2; unfold w
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [hsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← hMw, hc, Pi.zero_apply, mul_zero]
    obtain ⟨κ, hκ, hκco⟩ := hco a
    have hw0 : w c = 0 := by
      have h := hκco (w c)
      rw [hself] at h
      have h2 : ‖w c‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h hκ
      exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero (le_antisymm h2 (sq_nonneg _)))
    have hsub : ∑ j, c j • b j = 0 := by
      apply Subtype.ext
      simpa [w] using hw0
    funext j
    exact Fintype.linearIndependent_iff.1 b.linearIndependent c hsub j
  let c : α → Fin (Module.finrank ℝ V) → ℝ := fun a => (M a)⁻¹.mulVec (f a)
  have hMc : ∀ a, (M a).mulVec (c a) = f a := by
    intro a
    simp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit (hdet a)), Matrix.one_mulVec]
  have hc : Measurable c := measurable_linear_solve hM hf hdet hMc
  have hwc : Continuous w := by
    unfold w
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  have hmem : ∀ a, w (c a) ∈ V := fun a =>
    sum_mem fun j _ => V.smul_mem _ (b j).2
  refine ⟨fun a => w (c a), hwc.measurable.comp hc, hmem, fun a v hv => ?_⟩
  have hlin : (B a (w (c a))).toLinearMap ∘ₗ V.subtype = (F a).toLinearMap ∘ₗ V.subtype := by
    refine b.ext fun i => ?_
    change B a (w (c a)) (b i : H) = F a (b i : H)
    rw [← hMw, hMc]
  exact LinearMap.congr_fun hlin ⟨v, hv⟩

/-- **Measurability of solution maps.** Let `e` have dense span in a normed space `H`, let the
bounded bilinear forms `B a` be coercive, and let `B a (e i) (e j)` and `F a (e i)` be measurable
in `a`. Then any solution `u` of `∀ v, B a (u a) v = F a v` is measurable. -/
theorem measurable_coercive_solution [MeasurableSpace H] [BorelSpace H] (e : ℕ → H)
    (he : Dense (span ℝ (range e) : Set H)) (B : α → H →L[ℝ] H →L[ℝ] ℝ) (F : α → H →L[ℝ] ℝ)
    (hco : ∀ a, ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ B a v v)
    (hB : ∀ i j, Measurable fun a => B a (e i) (e j)) (hF : ∀ i, Measurable fun a => F a (e i))
    (u : α → H) (hu : ∀ a v, B a (u a) v = F a v) : Measurable u := by
  let V : ℕ → Submodule ℝ H := fun N => span ℝ (e '' Iio N)
  have hfin : ∀ N, FiniteDimensional ℝ (V N) := fun N =>
    FiniteDimensional.span_of_finite ℝ ((finite_Iio N).image e)
  have hex : ∀ N, ∃ g : α → H, Measurable g ∧ (∀ a, g a ∈ V N) ∧
      ∀ a, ∀ v ∈ V N, B a (g a) v = F a v := fun N =>
    have := hfin N
    exists_measurable_galerkin e B F hco hB hF (V N) (span_mono (image_subset_range _ _))
  choose g hgm hgV hgeq using hex
  refine measurable_limit_of_galerkin hgm fun a => ?_
  obtain ⟨c, hc, hcco⟩ := hco a
  -- Céa's lemma
  have hcea : ∀ N, ∀ v ∈ V N, c * ‖u a - g N a‖ ≤ ‖B a‖ * ‖u a - v‖ := by
    intro N v hv
    set z := u a - g N a with hz
    have horth : B a z (v - g N a) = 0 := by
      have hmem : v - g N a ∈ V N := sub_mem hv (hgV N a)
      rw [hz, map_sub (B a), sub_apply, hu, hgeq N a _ hmem, sub_self]
    have hsplit : B a z z = B a z (u a - v) := by
      have : z = (u a - v) + (v - g N a) := by rw [hz]; abel
      conv_lhs => arg 2; rw [this]
      rw [map_add, horth, add_zero]
    have hbound : c * ‖z‖ ^ 2 ≤ ‖B a‖ * ‖z‖ * ‖u a - v‖ :=
      calc c * ‖z‖ ^ 2 ≤ B a z z := hcco z
        _ = B a z (u a - v) := hsplit
        _ ≤ ‖B a z (u a - v)‖ := Real.le_norm_self _
        _ ≤ ‖B a‖ * ‖z‖ * ‖u a - v‖ := (B a).le_opNorm₂ _ _
    rcases (norm_nonneg z).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      positivity
    · refine le_of_mul_le_mul_right ?_ hpos
      calc c * ‖z‖ * ‖z‖ = c * ‖z‖ ^ 2 := by ring
        _ ≤ ‖B a‖ * ‖z‖ * ‖u a - v‖ := hbound
        _ = ‖B a‖ * ‖u a - v‖ * ‖z‖ := by ring
  have hmono : Monotone V := fun N N' h => span_mono (image_mono (Iio_subset_Iio h))
  have hunion : ∀ v ∈ span ℝ (range e), ∃ N, v ∈ V N := by
    intro v hv
    have hle : span ℝ (range e) ≤ ⨆ N, V N := by
      refine span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact mem_iSup_of_mem (i + 1) (subset_span ⟨i, Nat.lt_succ_self i, rfl⟩)
    exact (mem_iSup_of_directed V hmono.directed_le).1 (hle hv)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : 0 < ‖B a‖ + 1 := by positivity
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.1 (he (u a)) (c * ε / (‖B a‖ + 1))
    (by positivity)
  obtain ⟨N, hN⟩ := hunion v hv
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at hdist
  have h1 : c * ‖u a - g n a‖ < c * ε :=
    calc c * ‖u a - g n a‖ ≤ ‖B a‖ * ‖u a - v‖ := hcea n v (hmono hn hN)
      _ ≤ (‖B a‖ + 1) * ‖u a - v‖ := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖B a‖ + 1) * (c * ε / (‖B a‖ + 1)) := mul_lt_mul_of_pos_left hdist hK
      _ = c * ε := mul_div_cancel₀ _ hK.ne'
  exact lt_of_mul_lt_mul_left h1 hc.le

end IsotropicDrift.Foundations
