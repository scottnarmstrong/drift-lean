/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Encodable

/-!
# Coercive problems on a measurably varying subspace

Let `V` be a separable normed space and `e i : Ω → V` countably many measurable maps.  For each
parameter let `W ω` be the closed span of the `e i ω`.  The solution `u ω ∈ W ω` of
`B ω (u ω) v = F ω v` for all `v ∈ W ω`, with `B ω` bounded and coercive (constants depending on
`ω` arbitrarily), is measurable as soon as `ω ↦ B ω v w` and `ω ↦ F ω w` are measurable for all
fixed `v`, `w`.

The proof chooses, for each `ω`, the first rational combination of the `e i ω` whose residual on
`W ω` is small; neither symmetry nor Gram matrices are needed.  This covers weak problems on random
domains (Section 11, Section 13).
-/

public section

open MeasureTheory Filter Topology Set TopologicalSpace

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rational combination of the frame with coefficients `q`. -/
private def ratComb (e : ℕ → Ω → V) (q : ℕ →₀ ℚ) (ω : Ω) : V :=
  ∑ i ∈ q.support, (q i : ℝ) • e i ω

omit [MeasurableSpace Ω] in
/-- The real span of a family lies in the closure of its rational combinations. -/
private theorem span_subset_closure_ratComb (e : ℕ → Ω → V) (ω : Ω) :
    (Submodule.span ℝ (range fun i => e i ω) : Set V) ⊆
      closure (range fun q => ratComb e q ω) := by
  classical
  have hsum : ∀ q : ℕ →₀ ℚ, ratComb e q ω = q.sum fun i c => (c : ℝ) • e i ω := fun _ => rfl
  have hadd : ∀ q q' : ℕ →₀ ℚ, ratComb e (q + q') ω = ratComb e q ω + ratComb e q' ω := by
    intro q q'
    rw [hsum, hsum, hsum, Finsupp.sum_add_index']
    · intro i
      simp only [Rat.cast_zero, zero_smul]
    · intro i a b
      simp only [Rat.cast_add, add_smul]
  have hsmul : ∀ (r : ℚ) (q : ℕ →₀ ℚ), ratComb e (r • q) ω = (r : ℝ) • ratComb e q ω := by
    intro r q
    rw [hsum, hsum, Finsupp.sum_smul_index', Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun i _ => ?_
      simp only [smul_eq_mul, Rat.cast_mul, mul_smul]
    · intro i
      simp only [Rat.cast_zero, zero_smul]
  set C := closure (range fun q => ratComb e q ω) with hC
  have haddC : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C := by
    intro x hx y hy
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
    exact ⟨q + q', hadd q q'⟩
  have hratC : ∀ (r : ℚ), ∀ x ∈ C, (r : ℝ) • x ∈ C := by
    intro r x hx
    refine map_mem_closure (continuous_const_smul (r : ℝ)) hx ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨r • q, hsmul r q⟩
  have hrealC : ∀ (t : ℝ), ∀ x ∈ C, t • x ∈ C := by
    intro t x hx
    have hclosed : IsClosed {s : ℝ | s • x ∈ C} :=
      isClosed_closure.preimage (continuous_id.smul continuous_const)
    have hsub : range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | s • x ∈ C} := by
      rintro _ ⟨r, rfl⟩
      exact hratC r x hx
    exact closure_minimal hsub hclosed (Rat.denseRange_cast t)
  intro v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine subset_closure ⟨Finsupp.single i 1, ?_⟩
    change ratComb e (Finsupp.single i 1) ω = e i ω
    rw [hsum, Finsupp.sum_single_index]
    · rw [Rat.cast_one, one_smul]
    · rw [Rat.cast_zero, zero_smul]
  | zero =>
    refine subset_closure ⟨0, ?_⟩
    change ratComb e 0 ω = 0
    rw [hsum, Finsupp.sum_zero_index]
  | add y z _ _ hy hz => exact haddC y hy z hz
  | smul t y _ hy => exact hrealC t y hy

/-- **Measurable solutions on a measurably varying closed subspace.** -/
theorem measurable_coercive_solution_frame [SeparableSpace V] [MeasurableSpace V] [BorelSpace V]
    (e : ℕ → Ω → V) (he : ∀ i, Measurable (e i))
    (B : Ω → V →L[ℝ] V →L[ℝ] ℝ) (F : Ω → V →L[ℝ] ℝ)
    (hB : ∀ v w, Measurable fun ω => B ω v w) (hF : ∀ w, Measurable fun ω => F ω w)
    (hco : ∀ ω, ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ B ω v v)
    (u : Ω → V)
    (humem : ∀ ω, u ω ∈ closure (Submodule.span ℝ (range fun i => e i ω) : Set V))
    (hu : ∀ ω i, B ω (u ω) (e i ω) = F ω (e i ω)) : Measurable u := by
  classical
  have : SecondCountableTopology V := UniformSpace.secondCountable_of_separable V
  obtain ⟨c, hc⟩ := exists_surjective_nat (ℕ →₀ ℚ)
  set a : ℕ → Ω → V := fun k ω => ratComb e (c k) ω with ha
  have hadef : ∀ k, a k = fun ω => ∑ i ∈ (c k).support, ((c k) i : ℝ) • e i ω := fun k => rfl
  have ham : ∀ k, Measurable (a k) := fun k => by
    rw [hadef]
    exact Finset.measurable_sum _ fun i _ => (he i).const_smul _
  -- the closed span at the parameter
  set W : Ω → Submodule ℝ V := fun ω => Submodule.span ℝ (range fun i => e i ω) with hW
  have hamem : ∀ k ω, a k ω ∈ W ω := fun k ω =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdense : ∀ ω, ∀ v ∈ closure (W ω : Set V), v ∈ closure (range fun k => a k ω) := by
    intro ω v hv
    have h1 : closure (W ω : Set V) ⊆ closure (range fun q => ratComb e q ω) :=
      closure_minimal (span_subset_closure_ratComb e ω) isClosed_closure
    have h2 : (range fun q => ratComb e q ω) = range fun k => a k ω :=
      (hc.range_comp fun q => ratComb e q ω).symm
    rw [← h2]
    exact h1 hv
  -- the equation holds on the closed span
  have heq : ∀ ω, ∀ v ∈ closure (W ω : Set V), B ω (u ω) v = F ω v := by
    intro ω v hv
    have hspan : Set.EqOn (fun v => B ω (u ω) v) (fun v => F ω v) (W ω : Set V) := by
      intro w hw
      have : W ω ≤ LinearMap.eqLocus (B ω (u ω)).toLinearMap (F ω).toLinearMap := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        exact hu ω i
      exact this hw
    exact hspan.closure (B ω (u ω)).continuous (F ω).continuous hv
  -- residuals
  set res : ℕ → Ω → ℝ := fun k ω =>
    ⨆ j, |B ω (a k ω) (a j ω) - F ω (a j ω)| / ‖a j ω‖ with hres
  have hpair : ∀ v w : Ω → V, Measurable v → Measurable w →
      Measurable fun ω => B ω (v ω) (w ω) := by
    intro v w hv hw
    have h2 : Measurable fun q : (V × V) × Ω => B q.2 q.1.1 q.1.2 :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (x : V × V) ω => B ω x.1 x.2)
        (fun ω => ((B ω).continuous.comp continuous_fst).clm_apply continuous_snd)
        fun x => hB x.1 x.2
    exact h2.comp ((hv.prodMk hw).prodMk measurable_id)
  have hload : ∀ w : Ω → V, Measurable w → Measurable fun ω => F ω (w ω) := by
    intro w hw
    have h2 : Measurable fun q : V × Ω => F q.2 q.1 :=
      measurable_uncurry_of_continuous_of_measurable (u := fun (x : V) ω => F ω x)
        (fun ω => (F ω).continuous) hF
    exact h2.comp (hw.prodMk measurable_id)
  have hresm : ∀ k, Measurable (res k) := fun k =>
    Measurable.iSup fun j =>
      (continuous_abs.measurable.comp
        ((hpair _ _ (ham k) (ham j)).sub (hload _ (ham j)))).div (ham j).norm
  have hbound : ∀ k ω j, |B ω (a k ω) (a j ω) - F ω (a j ω)| / ‖a j ω‖ ≤
      ‖B ω‖ * ‖a k ω - u ω‖ := by
    intro k ω j
    have hFj : F ω (a j ω) = B ω (u ω) (a j ω) :=
      (heq ω _ (subset_closure (hamem j ω))).symm
    rw [hFj, ← sub_apply, ← map_sub (B ω)]
    refine div_le_of_le_mul₀ (norm_nonneg _)
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (B ω)) (norm_nonneg _)) ?_
    rw [← Real.norm_eq_abs]
    exact (B ω).le_opNorm₂ _ _
  have hle : ∀ k ω, res k ω ≤ ‖B ω‖ * ‖a k ω - u ω‖ := fun k ω => ciSup_le (hbound k ω)
  have hlow : ∀ k ω, ∀ κ : ℝ, (∀ v, κ * ‖v‖ ^ 2 ≤ B ω v v) → κ * ‖a k ω - u ω‖ ≤ res k ω := by
    intro k ω κ hκ
    have hbdd : BddAbove (range fun j => |B ω (a k ω) (a j ω) - F ω (a j ω)| / ‖a j ω‖) :=
      ⟨‖B ω‖ * ‖a k ω - u ω‖, by
        rintro _ ⟨j, rfl⟩
        exact hbound k ω j⟩
    have hres0 : 0 ≤ res k ω :=
      le_trans (div_nonneg (abs_nonneg _) (norm_nonneg _)) (le_ciSup hbdd 0)
    have hall : ∀ v ∈ closure (W ω : Set V),
        |B ω (a k ω) v - F ω v| ≤ res k ω * ‖v‖ := by
      intro v hv
      have hcl : IsClosed {v : V | |B ω (a k ω) v - F ω v| ≤ res k ω * ‖v‖} :=
        isClosed_le (((B ω (a k ω)).continuous.sub (F ω).continuous).abs)
          (continuous_const.mul continuous_norm)
      refine closure_minimal ?_ hcl (hdense ω v hv)
      rintro _ ⟨j, rfl⟩
      rcases (norm_nonneg (a j ω)).eq_or_lt with h0 | hpos
      · have : a j ω = 0 := norm_eq_zero.1 h0.symm
        simp only [mem_ofPred_eq, this, map_zero, sub_self, abs_zero, norm_zero, mul_zero,
          le_refl]
      · exact (div_le_iff₀ hpos).1 (le_ciSup hbdd j)
    have hmem : a k ω - u ω ∈ closure (W ω : Set V) := by
      have h : a k ω - u ω ∈ (W ω).topologicalClosure :=
        Submodule.sub_mem _ (subset_closure (hamem k ω)) (humem ω)
      exact h
    rcases (norm_nonneg (a k ω - u ω)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact hres0
    refine le_of_mul_le_mul_right ?_ hpos
    calc κ * ‖a k ω - u ω‖ * ‖a k ω - u ω‖ = κ * ‖a k ω - u ω‖ ^ 2 := by ring
      _ ≤ B ω (a k ω - u ω) (a k ω - u ω) := hκ _
      _ = B ω (a k ω) (a k ω - u ω) - F ω (a k ω - u ω) := by
        rw [map_sub (B ω), sub_apply, heq ω _ hmem]
      _ ≤ |B ω (a k ω) (a k ω - u ω) - F ω (a k ω - u ω)| := le_abs_self _
      _ ≤ res k ω * ‖a k ω - u ω‖ := hall _ hmem
  -- choose approximate solutions
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hr
  have hrpos : ∀ n, 0 < r n := fun n => by positivity
  have hex : ∀ n ω, ∃ k, res k ω < r n := by
    intro n ω
    have hK : 0 < ‖B ω‖ + 1 := by positivity
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.1 (hdense ω _ (humem ω))
      (r n / (‖B ω‖ + 1)) (div_pos (hrpos n) hK)
    rw [dist_comm, dist_eq_norm] at hk
    refine ⟨k, lt_of_le_of_lt (hle k ω) ?_⟩
    calc ‖B ω‖ * ‖a k ω - u ω‖ ≤ (‖B ω‖ + 1) * ‖a k ω - u ω‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖B ω‖ + 1) * (r n / (‖B ω‖ + 1)) := mul_lt_mul_of_pos_left hk hK
      _ = r n := mul_div_cancel₀ _ hK.ne'
  have hsel : ∀ n, Measurable fun ω => a (Nat.find (hex n ω)) ω := fun n =>
    Measurable.find (p := fun k ω => res k ω < r n) (f := a) ham
      (fun k => measurableSet_lt (hresm k) measurable_const) (hex n)
  refine measurable_of_tendsto_metrizable (f := fun n ω => a (Nat.find (hex n ω)) ω) hsel
    (tendsto_pi_nhds.2 fun ω => ?_)
  obtain ⟨κ, hκ, hκco⟩ := hco ω
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hlim : Tendsto (fun n => r n / κ) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const κ
    rwa [zero_div] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [le_div_iff₀ hκ, mul_comm]
  exact (hlow _ ω κ hκco).trans (Nat.find_spec (hex n ω)).le

end IsotropicDrift.Foundations.MeasFields
