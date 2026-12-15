/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# The locally uniform positive limit of a sequence of fields (Section 15)

For a sequence `g n` of continuous positive functions, `IvGood g` says that `g n` converges
locally uniformly to a continuous positive function; `ivLim g` is that limit, and `1` otherwise
(the paper puts `ρ̃ = 1` off the convergence event). Both commute with translations, and for a
sequence of jointly measurable random fields the convergence event is measurable and the limit is
jointly measurable.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

namespace IsotropicDrift.Construction.StructureIV

variable {d : ℕ}

/-- `g n` converges locally uniformly to a continuous positive function. -/
@[expose] def IvGood (g : ℕ → PDE.Vec d → ℝ) : Prop :=
  ∃ h : PDE.Vec d → ℝ, Continuous h ∧ (∀ x, 0 < h x) ∧ TendstoLocallyUniformly g h atTop

open Classical in
/-- The limit of `g n` on the convergence event, and `1` off it. -/
@[expose] noncomputable def ivLim (g : ℕ → PDE.Vec d → ℝ) : PDE.Vec d → ℝ :=
  fun x => if IvGood g then limUnder atTop (fun n => g n x) else 1

/-- On the convergence event, `ivLim g` is the limit. -/
theorem ivLim_eq_of_tendsto {g : ℕ → PDE.Vec d → ℝ} (hg : IvGood g) {h : PDE.Vec d → ℝ}
    (hh : TendstoLocallyUniformly g h atTop) : ivLim g = h := by
  funext x
  simp only [ivLim, hg, ite_true]
  exact (hh.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)).limUnder_eq

/-- On the convergence event, `g n` converges locally uniformly to `ivLim g`. -/
theorem tendstoLocallyUniformly_ivLim {g : ℕ → PDE.Vec d → ℝ} (hg : IvGood g) :
    TendstoLocallyUniformly g (ivLim g) atTop := by
  obtain ⟨h, -, -, hh⟩ := id hg
  rwa [ivLim_eq_of_tendsto hg hh]

/-- The limit is continuous. -/
theorem continuous_ivLim (g : ℕ → PDE.Vec d → ℝ) : Continuous (ivLim g) := by
  by_cases hg : IvGood g
  · obtain ⟨h, hc, -, hh⟩ := id hg
    rwa [ivLim_eq_of_tendsto hg hh]
  · have : ivLim g = fun _ => 1 := by
      funext x
      simp only [ivLim, hg, ite_false]
    rw [this]
    exact continuous_const

/-- The limit is positive. -/
theorem ivLim_pos (g : ℕ → PDE.Vec d → ℝ) (x : PDE.Vec d) : 0 < ivLim g x := by
  by_cases hg : IvGood g
  · obtain ⟨h, -, hp, hh⟩ := id hg
    rw [ivLim_eq_of_tendsto hg hh]
    exact hp x
  · simp only [ivLim, hg, ite_false, zero_lt_one]

private theorem ivGood_translate {g : ℕ → PDE.Vec d → ℝ} (hg : IvGood g) (v : PDE.Vec d) :
    IvGood (fun n x => g n (x + v)) := by
  obtain ⟨h, hc, hp, hh⟩ := hg
  have ht : Continuous fun x : PDE.Vec d => x + v := continuous_id.add continuous_const
  exact ⟨fun x => h (x + v), hc.comp ht, fun x => hp _, hh.comp _ ht⟩

/-- The convergence event is invariant under translations. -/
theorem ivGood_translate_iff (g : ℕ → PDE.Vec d → ℝ) (v : PDE.Vec d) :
    IvGood (fun n x => g n (x + v)) ↔ IvGood g := by
  refine ⟨fun h => ?_, fun h => ivGood_translate h v⟩
  have h' := ivGood_translate h (-v)
  simpa only [neg_add_cancel_right] using h'

/-- The limit commutes with translations. -/
theorem ivLim_translate (g : ℕ → PDE.Vec d → ℝ) (v x : PDE.Vec d) :
    ivLim (fun n y => g n (y + v)) x = ivLim g (x + v) := by
  by_cases hg : IvGood g
  · have hg' := (ivGood_translate_iff g v).mpr hg
    simp only [ivLim, hg, hg', ite_true]
  · have hg' := mt (ivGood_translate_iff g v).mp hg
    simp only [ivLim, hg, hg', ite_false]

/-- A countable test for convergence to a positive limit: uniform Cauchy and uniform positive
lower bounds on the points of a dense sequence in every ball. -/
private def IvCountable (g : ℕ → PDE.Vec d → ℝ) : Prop :=
  (∀ N k : ℕ, ∃ M : ℕ, ∀ m, M ≤ m → ∀ n, M ≤ n → ∀ i : ℕ,
      ‖denseSeq (PDE.Vec d) i‖ < N →
        |g m (denseSeq (PDE.Vec d) i) - g n (denseSeq (PDE.Vec d) i)| ≤ 1 / ((k : ℝ) + 1)) ∧
    ∀ N : ℕ, ∃ k M : ℕ, ∀ n, M ≤ n → ∀ i : ℕ,
      ‖denseSeq (PDE.Vec d) i‖ < N → 1 / ((k : ℝ) + 1) ≤ g n (denseSeq (PDE.Vec d) i)

private theorem forall_ball_of_dense {N : ℕ} {F : PDE.Vec d → ℝ} {c : ℝ} (hF : Continuous F)
    (h : ∀ i : ℕ, ‖denseSeq (PDE.Vec d) i‖ < N → c ≤ F (denseSeq (PDE.Vec d) i))
    {x : PDE.Vec d} (hx : ‖x‖ < N) : c ≤ F x := by
  have hx' : x ∈ Metric.ball (0 : PDE.Vec d) N := mem_ball_zero_iff.mpr hx
  have hsub : Metric.ball (0 : PDE.Vec d) N ∩ range (denseSeq (PDE.Vec d)) ⊆ {y | c ≤ F y} := by
    rintro y ⟨hy, i, rfl⟩
    exact h i (mem_ball_zero_iff.mp hy)
  exact closure_minimal hsub (isClosed_le continuous_const hF)
    ((denseRange_denseSeq (PDE.Vec d)).open_subset_closure_inter Metric.isOpen_ball hx')

private theorem ivGood_of_countable {g : ℕ → PDE.Vec d → ℝ} (hc : ∀ n, Continuous (g n))
    (h : IvCountable g) : IvGood g := by
  have hcauchy (N : ℕ) : UniformCauchySeqOn g atTop (Metric.ball (0 : PDE.Vec d) N) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := h.1 N k
    refine ⟨M, fun m hm n hn x hx => ?_⟩
    have hF : Continuous fun y => -|g m y - g n y| := ((hc m).sub (hc n)).abs.neg
    have := forall_ball_of_dense (c := -(1 / ((k : ℝ) + 1))) hF
      (fun i hi => neg_le_neg (hM m hm n hn i hi)) (mem_ball_zero_iff.mp hx)
    rw [Real.dist_eq]
    exact (neg_le_neg_iff.mp this).trans_lt hk
  have hmem (x : PDE.Vec d) : ∃ N : ℕ, x ∈ Metric.ball (0 : PDE.Vec d) N := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    exact ⟨N, mem_ball_zero_iff.mpr hN⟩
  have hpt (x : PDE.Vec d) : ∃ l, Tendsto (fun n => g n x) atTop (𝓝 l) := by
    obtain ⟨N, hN⟩ := hmem x
    exact cauchySeq_tendsto_of_complete ((hcauchy N).cauchySeq hN)
  choose f hf using hpt
  have hlu : TendstoLocallyUniformly g f atTop := by
    rw [← tendstoLocallyUniformlyOn_univ]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x _ => ?_
    obtain ⟨N, hN⟩ := hmem x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hN),
      (hcauchy N).tendstoUniformlyOn_of_tendsto fun y _ => hf y⟩
  refine ⟨f, hlu.continuous (Frequently.of_forall hc), fun x => ?_, hlu⟩
  obtain ⟨N, hN⟩ := hmem x
  obtain ⟨k, M, hM⟩ := h.2 N
  have hlow : 1 / ((k : ℝ) + 1) ≤ f x :=
    ge_of_tendsto (hf x) <| by
      filter_upwards [eventually_ge_atTop M] with n hn
      exact forall_ball_of_dense (hc n) (hM n hn) (mem_ball_zero_iff.mp hN)
  exact lt_of_lt_of_le Nat.one_div_pos_of_nat hlow

private theorem countable_of_ivGood {g : ℕ → PDE.Vec d → ℝ} (h : IvGood g) : IvCountable g := by
  obtain ⟨f, hfc, hfp, hf⟩ := h
  have hu (N : ℕ) : TendstoUniformlyOn g f atTop (Metric.closedBall (0 : PDE.Vec d) N) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall _ _)).mp hf.tendstoLocallyUniformlyOn
  have hin {N i : ℕ} (hi : ‖denseSeq (PDE.Vec d) i‖ < N) :
      denseSeq (PDE.Vec d) i ∈ Metric.closedBall (0 : PDE.Vec d) N :=
    mem_closedBall_zero_iff.mpr hi.le
  refine ⟨fun N k => ?_, fun N => ?_⟩
  · have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hu N) _ (half_pos hε))
    refine ⟨M, fun m hm n hn i hi => ?_⟩
    have h1 := hM m hm _ (hin hi)
    have h2 := hM n hn _ (hin hi)
    rw [← Real.dist_eq]
    refine (dist_triangle_left _ _ (f (denseSeq (PDE.Vec d) i))).trans ?_
    linarith only [h1, h2]
  · obtain ⟨x₀, -, hmin⟩ := (isCompact_closedBall (0 : PDE.Vec d) N).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg N)⟩ hfc.continuousOn
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos (hfp x₀))
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hu N) _ hε)
    refine ⟨k, M, fun n hn i hi => ?_⟩
    have h1 := hM n hn _ (hin hi)
    have h2 : f x₀ ≤ f (denseSeq (PDE.Vec d) i) := isMinOn_iff.mp hmin _ (hin hi)
    rw [Real.dist_eq] at h1
    have h3 := (abs_lt.mp h1).2
    linarith only [h2, h3, hk]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The convergence event of a sequence of continuous random fields is measurable. -/
theorem measurableSet_ivGood {f : ℕ → Ω → PDE.Vec d → ℝ} (hc : ∀ n ω, Continuous (f n ω))
    (hm : ∀ n x, Measurable fun ω => f n ω x) : MeasurableSet {ω | IvGood fun n => f n ω} := by
  have he : {ω | IvGood fun n => f n ω} = {ω | IvCountable fun n => f n ω} := by
    ext ω
    exact ⟨countable_of_ivGood, ivGood_of_countable fun n => hc n ω⟩
  rw [he]
  unfold IvCountable
  simp only [ofPred_and, ofPred_forall, ofPred_exists]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun M => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (((hm m _).sub (hm n _)).norm) measurable_const
  · refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun M => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le measurable_const (hm n _)

/-- The limit of a sequence of continuous random fields is measurable at every point. -/
theorem measurable_ivLim_apply {f : ℕ → Ω → PDE.Vec d → ℝ} (hc : ∀ n ω, Continuous (f n ω))
    (hm : ∀ n x, Measurable fun ω => f n ω x) (x : PDE.Vec d) :
    Measurable fun ω => ivLim (fun n => f n ω) x := by
  classical
  have hG := measurableSet_ivGood hc hm
  refine measurable_of_tendsto_metrizable
    (f := fun n ω => if IvGood (fun k => f k ω) then f n ω x else 1)
    (fun n => Measurable.ite hG (hm n x) measurable_const) ?_
  refine tendsto_pi_nhds.2 fun ω => ?_
  by_cases hg : IvGood fun k => f k ω
  · simp only [hg, ite_true]
    exact (tendstoLocallyUniformly_ivLim hg).tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  · simp only [hg, ite_false, ivLim]
    exact tendsto_const_nhds

/-- The limit of a sequence of continuous random fields is jointly measurable. -/
theorem measurable_uncurry_ivLim {f : ℕ → Ω → PDE.Vec d → ℝ} (hc : ∀ n ω, Continuous (f n ω))
    (hm : ∀ n x, Measurable fun ω => f n ω x) :
    Measurable (Function.uncurry fun ω => ivLim fun n => f n ω) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (x : PDE.Vec d) ω => ivLim (fun n => f n ω) x)
    (fun ω => continuous_ivLim _) (measurable_ivLim_apply hc hm)
  exact h.comp measurable_swap

end IsotropicDrift.Construction.StructureIV

end
