/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import IsotropicDrift.Proofs.FixedObstacle.BorelStages
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Jointly measurable representatives of parameterized energy classes -/

public section

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

private theorem measurableSet_cauchy_sequences {X H : Type*} [MeasurableSpace X]
    [MetricSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {F : ℕ → X → H} (hF : ∀ i, Measurable (F i)) :
    MeasurableSet {x | CauchySeq fun i => F i x} := by
  let ε (i : ℕ) := 1 / ((i : ℝ) + 1)
  have he : {x | CauchySeq fun i => F i x} = ⋂ i : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
      {x | N ≤ m → N ≤ n → dist (F m x) (F n x) < ε i} := by
    ext x
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, Metric.cauchySeq_iff]
    constructor
    · intro h i
      obtain ⟨N, hN⟩ := h (ε i) (by dsimp [ε]; positivity)
      exact ⟨N, fun m n hm hn => hN m hm n hn⟩
    · intro h a ha
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt ha
      obtain ⟨N, hN⟩ := h i
      exact ⟨N, fun m hm n hn => (hN m n hm hn).trans hi⟩
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => ?_
  by_cases hm : N ≤ m <;> by_cases hn : N ≤ n <;> simp only [hm, hn, true_implies, false_implies,
    ofPred_true, MeasurableSet.univ]
  exact measurableSet_lt ((hF m).dist (hF n)) measurable_const

private theorem exists_clearing_measurable_sequence_limit {X Y H : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (μ : Measure Y) {f : ℕ → X × Y → H}
    (hf : ∀ n, Measurable (f n)) :
    ∃ lim : X × Y → H, Measurable lim ∧ ∀ x,
      (∀ᵐ y ∂μ, ∃ l : H, Tendsto (fun n => f n (x, y)) atTop (𝓝 l)) →
      ∀ᵐ y ∂μ, Tendsto (fun n => f n (x, y)) atTop (𝓝 (lim (x, y))) := by
  classical
  let A : Set (X × Y) := {z | CauchySeq fun n => f n z}
  have hA : MeasurableSet A := measurableSet_cauchy_sequences hf
  let lim (z : X × Y) : H :=
    if hz : z ∈ A then (cauchySeq_tendsto_of_complete hz).choose else 0
  have hlim (z : X × Y) : Tendsto (fun n => A.indicator (f n) z) atTop (𝓝 (lim z)) := by
    by_cases hz : z ∈ A
    · simp only [indicator_of_mem hz, lim, dite_eq_left hz]
      exact (cauchySeq_tendsto_of_complete hz).choose_spec
    · simp only [indicator_of_notMem hz, lim, dite_eq_right hz]
      exact tendsto_const_nhds
  refine ⟨lim, measurable_of_tendsto_metrizable (fun n => (hf n).indicator hA)
    (tendsto_pi_nhds.mpr hlim), fun x hAE => ?_⟩
  filter_upwards [hAE] with y hy
  obtain ⟨l, hl⟩ := hy
  have hxy : (x, y) ∈ A := hl.cauchySeq
  simpa only [indicator_of_mem hxy] using hlim (x, y)

private theorem ae_eq_of_geometric_L2_approx {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] (μ : Measure Y)
    {v : ℕ → Y → H} {S : ℕ → Lp H 2 μ} {B : ℕ → ℝ≥0∞} {f : Y → H} {G : Lp H 2 μ}
    (hvLp : ∀ n, MemLp (v n) 2 μ) (hVS : ∀ n, (hvLp n).toLp (v n) = S n)
    (hCau : ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (v n - v m) 2 μ < B N)
    (hB : ∑' n, B n ≠ ∞)
    (hvlim : ∀ᵐ y ∂μ, Tendsto (fun n => v n y) atTop (𝓝 (f y)))
    (hGlim : Tendsto S atTop (𝓝 G)) :
    f =ᵐ[μ] ⇑G := by
  have hV := Lp.cauchy_tendsto_of_tendsto (fun n => (hvLp n).aestronglyMeasurable) f hB hCau hvlim
  have hmem := Lp.memLp_of_cauchy_tendsto (by norm_num : (1 : ℝ≥0∞) ≤ 2) hvLp _ hV
  have hVSlim : Tendsto S atTop (𝓝 (hmem.toLp f)) := by
    simpa only [hVS] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hvLp f hmem).mpr hV
  have he := tendsto_nhds_unique hVSlim hGlim
  simpa only [he] using hmem.coeFn_toLp.symm

private theorem approx_classes_cauchy {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] (μ : Measure Y) {v : ℕ → Y → H} {S : ℕ → Lp H 2 μ}
    {G : Lp H 2 μ} (hvLp : ∀ n, MemLp (v n) 2 μ)
    (hVS : ∀ n, (hvLp n).toLp (v n) = S n)
    (hA : ∀ n, dist (S n) G < (2⁻¹ : ℝ) ^ (n + 1)) :
    ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (v n - v m) 2 μ < (2⁻¹ : ℝ≥0∞) ^ N := by
  intro N n m hn hm
  let ε (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ n
  have hεmono : Antitone ε := by
    intro n m hnm
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
  have he : ε (N + 1) + ε (N + 1) = ε N := by dsimp [ε]; rw [pow_succ]; ring
  have hn' := (hA n).trans_le (hεmono (Nat.succ_le_succ hn))
  have hm' := (hA m).trans_le (hεmono (Nat.succ_le_succ hm))
  have h := dist_triangle (S n) G (S m)
  rw [dist_comm G (S m)] at h
  have hd := h.trans_lt (add_lt_add hn' hm')
  rw [he, dist_eq_norm] at hd
  have hE := ENNReal.ofReal_lt_ofReal_iff (show 0 < ε N from by dsimp [ε]; positivity) |>.mpr hd
  have hBε : ENNReal.ofReal (ε N) = (2⁻¹ : ℝ≥0∞) ^ N := by
    rw [show ε N = (2⁻¹ : ℝ) ^ N from rfl, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    rw [show ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num]
  rwa [hBε, ofReal_norm, ← hVS n, ← hVS m, ← MemLp.toLp_sub, Lp.enorm_toLp] at hE

private theorem exists_joint_geometric_approximants {X Y H : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (μ : Measure Y)
    [IsSeparable μ] {G : X → Lp H 2 μ} (hG : Measurable[inferInstance, borel (Lp H 2 μ)] G) :
    ∃ (f : ℕ → X × Y → H) (S : ℕ → X → Lp H 2 μ), (∀ n, Measurable (f n)) ∧
      (∀ n x, (fun y => f n (x, y)) =ᵐ[μ] ⇑(S n x)) ∧
      (∀ n x, dist (S n x) (G x) < (2⁻¹ : ℝ) ^ (n + 1)) := by
  classical
  let L := Lp H 2 μ
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  obtain ⟨w, hw⟩ := exists_dense_seq L
  let ε (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hApprox (n : ℕ) (x : X) : ∃ i, dist (w i) (G x) < ε (n + 1) := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hw (G x)) _ (hε (n + 1))
    exact ⟨i, by rwa [dist_comm]⟩
  let idx (n : ℕ) (x : X) := Nat.find (hApprox n x)
  have hidx (n : ℕ) : Measurable (idx n) := by
    apply measurable_to_countable'
    intro i
    let P (j : ℕ) := {x : X | dist (w j) (G x) < ε (n + 1)}
    have hP (j : ℕ) : MeasurableSet (P j) :=
      measurableSet_lt (measurable_const.dist hG) measurable_const
    have hQ (j : ℕ) : MeasurableSet {x : X | j < i → x ∉ P j} := by
      by_cases hj : j < i
      · simp only [hj, true_implies]
        change MeasurableSet (P j)ᶜ
        exact (hP j).compl
      · simp [hj]
    convert (hP i).inter (MeasurableSet.iInter hQ) using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, P, mem_ofPred_eq, idx,
      Nat.find_eq_iff]
  let w' (i : ℕ) : Y → H := (Lp.aestronglyMeasurable (w i)).aemeasurable.mk (w i)
  have hw'm (i : ℕ) : Measurable (w' i) := (Lp.aestronglyMeasurable (w i)).aemeasurable.measurable_mk
  have hw' (i : ℕ) : w' i =ᵐ[μ] ⇑(w i) := (Lp.aestronglyMeasurable (w i)).aemeasurable.ae_eq_mk.symm
  let f (n : ℕ) (z : X × Y) := w' (idx n z.1) z.2
  have hf (n : ℕ) : Measurable (f n) :=
    measurable_by_countable_cases (fun z : X × Y => idx n z.1)
      (fun i => ((hidx n).comp measurable_fst) (measurableSet_singleton i))
      (fun i => (hw'm i).comp measurable_snd)
  exact ⟨f, fun n x => w (idx n x), hf, fun n x => hw' (idx n x),
    fun n x => Nat.find_spec (hApprox n x)⟩

/-- A Borel family in the (L^2) quotient admits representatives that are
jointly measurable in the parameter and spatial point. -/
theorem exists_clearing_borel_L2_representative {X Y H : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]
    (μ : Measure Y) [IsSeparable μ] {G : X → Lp H 2 μ}
    (hG : Measurable[inferInstance, borel (Lp H 2 μ)] G) :
    ∃ F : X × Y → H, Measurable F ∧ ∀ x, (fun y => F (x, y)) =ᵐ[μ] ⇑(G x) := by
  obtain ⟨f, S, hf, he, hA⟩ := exists_joint_geometric_approximants μ hG
  obtain ⟨lim, hlim, hlimAE⟩ := exists_clearing_measurable_sequence_limit μ hf
  refine ⟨lim, hlim, fun x => ?_⟩
  let v (n : ℕ) (y : Y) := f n (x, y)
  let B (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n
  have hB : ∑' n, B n ≠ ∞ := by simp [B]
  have hvLp (n : ℕ) : MemLp (v n) 2 μ := (Lp.memLp (S n x)).ae_eq (he n x).symm
  have hVS (n : ℕ) : (hvLp n).toLp (v n) = S n x :=
    Lp.ext ((hvLp n).coeFn_toLp.trans (he n x))
  have hCau := approx_classes_cauchy μ hvLp hVS (fun n => hA n x)
  have hvlim := hlimAE x (Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (hvLp n).aestronglyMeasurable)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hB hCau)
  have hGlim : Tendsto (fun n => S n x) atTop (𝓝 (G x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => (hA n x).le)
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)).mul_const (2⁻¹ : ℝ)
  exact ae_eq_of_geometric_L2_approx μ hvLp hVS hCau hB hvlim hGlim

end IsotropicDrift.Construction
