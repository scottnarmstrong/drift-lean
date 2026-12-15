/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Integrals
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Random fields and Borel maps into `L^p`

For `1 ≤ p < ∞` and a separable measure, a family `ω ↦ F ω ∈ L^p(μ)` is Borel into `L^p(μ)` if
and only if `F` has a jointly measurable version.  Consequently the class of random fields with a
measurable version is closed under `L^p` limits (for instance Galerkin or Picard iterates and the
partial sums of the series of a nonlinear solve, Section 11), the limit being taken
separately for each parameter, with no uniformity.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure α} {p : ℝ≥0∞}

namespace HasMeasVersion

variable {F : Ω → α → E} [SFinite μ] [IsSeparable μ] [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- A field with a measurable version and realizations in `L^p` is Borel into `L^p`. -/
theorem measurable_toLp [MeasurableSpace (Lp E p μ)] [BorelSpace (Lp E p μ)]
    (hF : HasMeasVersion μ F) (hp : ∀ ω, MemLp (F ω) p μ) :
    Measurable fun ω => (hp ω).toLp (F ω) := by
  classical
  let e := denseSeq (Lp E p μ)
  have he := denseRange_denseSeq (Lp E p μ)
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hr
  have hrpos : ∀ n, 0 < r n := fun n => by positivity
  have hex : ∀ n ω, ∃ k, dist ((hp ω).toLp (F ω)) (e k) < r n := fun n ω =>
    Metric.denseRange_iff.1 he _ (r n) (hrpos n)
  have hdist : ∀ k, Measurable fun ω => dist ((hp ω).toLp (F ω)) (e k) := by
    intro k
    have heq : (fun ω => dist ((hp ω).toLp (F ω)) (e k)) =
        fun ω => (eLpNorm (fun x => F ω x - e k x) p μ).toReal := by
      funext ω
      have hx := Lp.edist_toLp_toLp (F ω) (e k) (hp ω) (Lp.memLp (e k))
      rw [Lp.toLp_coeFn] at hx
      rw [Lp.dist_edist, hx]
      rfl
    rw [heq]
    exact ((hF.sub (of_deterministic
      (Lp.aestronglyMeasurable (e k)).aemeasurable)).measurable_eLpNorm p).ennreal_toReal
  have hk : ∀ n, Measurable fun ω => Nat.find (hex n ω) := fun n =>
    measurable_find (hex n) fun k => measurableSet_lt (hdist k) measurable_const
  refine measurable_of_tendsto_metrizable
    (f := fun n ω => e (Nat.find (hex n ω)))
    (fun n => (measurable_from_nat (f := e)).comp (hk n))
    (tendsto_pi_nhds.2 fun ω => ?_)
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [dist_comm]
  exact (Nat.find_spec (hex n ω)).le

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [SFinite μ]
  [IsSeparable μ] [Fact (p ≠ ∞)] in
/-- Classes which converge geometrically fast in `L^p` converge almost everywhere. -/
private theorem ae_tendsto_of_dist_lt_geometric [CompleteSpace E] {a : ℕ → Lp E p μ}
    {s : Lp E p μ} (hd : ∀ n, dist s (a n) < (1 / 2 : ℝ) ^ n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (a n : α → E) x) atTop (𝓝 ((s : α → E) x)) := by
  have h1p : 1 ≤ p := Fact.out
  set r : ℕ → ℝ := fun n => (1 / 2) ^ n with hr
  have hrpos : ∀ n, 0 < r n := fun n => by positivity
  have hmono : Antitone r := pow_right_anti₀ (by norm_num) (by norm_num)
  have hsum : (∑' n, ENNReal.ofReal (2 * r n)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by norm_num) (hrpos n).le)
      ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left 2)]
    exact ENNReal.ofReal_ne_top
  have hpoint := Lp.ae_tendsto_of_cauchy_eLpNorm (μ := μ) (p := p)
    (f := fun n => (a n : α → E))
    (fun n => Lp.aestronglyMeasurable (a n)) h1p hsum
    (fun N n m hn hm => by
      rw [← Lp.edist_def, edist_lt_ofReal]
      have htri := dist_triangle (a n) s (a m)
      rw [dist_comm (a n) s] at htri
      have h1 : dist s (a n) < r n := hd n
      have h2 : dist s (a m) < r m := hd m
      linarith only [htri, h1, h2, hmono hn, hmono hm])
  have ht : Tendsto a atTop (𝓝 s) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have hzero : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero
    rw [dist_comm]
    exact (hd n).le
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hpoint, hsub] with x h₁ h₂
  obtain ⟨l, hl⟩ := h₁
  have heq : l = (s : α → E) x := tendsto_nhds_unique (hl.comp hns.tendsto_atTop) h₂
  rwa [heq] at hl

omit [SFinite μ] in
/-- A Borel map into `L^p` has a jointly measurable version. -/
theorem of_measurable_Lp [MeasurableSpace (Lp E p μ)] [BorelSpace (Lp E p μ)] [CompleteSpace E]
    {s : Ω → Lp E p μ} (hs : Measurable s) :
    HasMeasVersion μ (fun ω => (s ω : α → E)) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ → Lp E p μ, DenseRange e :=
    ⟨denseSeq (Lp E p μ), denseRange_denseSeq (Lp E p μ)⟩
  have hex : ∀ n ω, ∃ k, dist (s ω) (e k) < (1 / 2 : ℝ) ^ n := fun n ω =>
    Metric.denseRange_iff.1 he (s ω) _ (by positivity)
  have hfm : ∀ n, Measurable fun z : Ω × α => (e (Nat.find (hex n z.1)) : α → E) z.2 := by
    intro n
    have hg : ∀ k, Measurable fun z : Ω × α => (e k : α → E) z.2 := fun k =>
      (Lp.stronglyMeasurable (e k)).measurable.comp measurable_snd
    have hset : ∀ k, MeasurableSet {z : Ω × α | dist (s z.1) (e k) < (1 / 2 : ℝ) ^ n} :=
      fun k => measurableSet_lt ((hs.comp measurable_fst).dist measurable_const)
        measurable_const
    exact Measurable.find hg hset fun z => hex n z.1
  have : Nonempty E := ⟨0⟩
  exact of_tendsto_ae (f := fun n ω => (e (Nat.find (hex n ω)) : α → E))
    (g := fun ω => (s ω : α → E)) (fun n => of_measurable (hfm n))
    fun ω => ae_tendsto_of_dist_lt_geometric fun n => Nat.find_spec (hex n ω)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [SFinite μ] [IsSeparable μ]
  [Fact (p ≠ ∞)] in
/-- `L^p` convergence gives convergence in `L^p` of the classes. -/
private theorem tendsto_toLp {f : ℕ → α → E} {g : α → E} (hf : ∀ n, MemLp (f n) p μ)
    (hg : MemLp g p μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h

/-- **Closure under `L^p` limits.** If each `u ω` is the `L^p(μ)` limit of `v n ω`, where the
`v n` have measurable versions, then `u` has one. -/
theorem of_tendsto_eLpNorm [CompleteSpace E] {v : ℕ → Ω → α → E} {u : Ω → α → E}
    (hv : ∀ n, HasMeasVersion μ (v n)) (hvp : ∀ n ω, MemLp (v n ω) p μ)
    (hup : ∀ ω, MemLp (u ω) p μ)
    (hlim : ∀ ω, Tendsto (fun n => eLpNorm (fun x => v n ω x - u ω x) p μ) atTop (𝓝 0)) :
    HasMeasVersion μ u := by
  borelize ↥(Lp E p μ)
  have hm : Measurable fun ω => (hup ω).toLp (u ω) :=
    measurable_of_tendsto_metrizable
      (f := fun n ω => (hvp n ω).toLp (v n ω))
      (fun n => (hv n).measurable_toLp (hvp n))
      (tendsto_pi_nhds.2 fun ω => tendsto_toLp (fun n => hvp n ω) (hup ω) (hlim ω))
  exact (of_measurable_Lp hm).congr fun ω => (hup ω).coeFn_toLp

/-- The series form: `u ω` is the `L^p(μ)` limit of the partial sums of `∑ w n ω`. -/
theorem of_tendsto_eLpNorm_sum [CompleteSpace E] {w : ℕ → Ω → α → E} {u : Ω → α → E}
    (hw : ∀ n, HasMeasVersion μ (w n)) (hwp : ∀ n ω, MemLp (w n ω) p μ)
    (hup : ∀ ω, MemLp (u ω) p μ)
    (hlim : ∀ ω, Tendsto (fun N => eLpNorm
      (fun x => (∑ n ∈ Finset.range N, w n ω x) - u ω x) p μ) atTop (𝓝 0)) :
    HasMeasVersion μ u :=
  of_tendsto_eLpNorm (v := fun N ω x => ∑ n ∈ Finset.range N, w n ω x)
    (fun N => finsetSum (Finset.range N) fun n _ => hw n)
    (fun N ω => memLp_finsetSum (Finset.range N) fun n _ => hwp n ω) hup hlim

end HasMeasVersion

end IsotropicDrift.Foundations.MeasFields
