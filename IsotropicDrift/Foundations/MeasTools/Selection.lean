/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.Convex.Hull
import IsotropicDrift.Foundations.MeasTools.DenseFamily
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Measurable selections

* `measurable_least_index`: the first index, in a countable well order, satisfying measurable
  tests (Section 8, the lexicographically first admissible tuple).
* `measurable_apply_countable_index`, `measurable_of_countable_cover`,
  `measurable_of_countable_cover_continuousOn`: assembling a map from countably many Borel cases
  (Section 8).
* `measurable_of_argmin_value`, `measurable_argmin`: a quantity determined by the minimisers of a
  Carathéodory function on a compact space is measurable.
* `measurable_leastNorm_convexHull`: the vector of least Euclidean norm in the convex hull of
  finitely many measurable vectors (Section 7).
-/

public section

open MeasureTheory Set TopologicalSpace

namespace IsotropicDrift.Foundations

variable {α β ι : Type*} [MeasurableSpace α]

/-- The least index satisfying a countable family of measurable tests, in a countable well order. -/
theorem measurable_least_index [Countable ι] [LinearOrder ι] [WellFoundedLT ι]
    [MeasurableSpace ι] (p : α → ι → Prop) (hp : ∀ i, MeasurableSet {a | p a i})
    (hex : ∀ a, ∃ i, p a i) :
    ∃ sel : α → ι, Measurable sel ∧ ∀ a, p a (sel a) ∧ ∀ j, p a j → sel a ≤ j := by
  have h : ∀ a, ∃ i, p a i ∧ ∀ j, p a j → i ≤ j := by
    intro a
    obtain ⟨i, hi, hmin⟩ := (wellFounded_lt (α := ι)).has_min {i | p a i} (hex a)
    exact ⟨i, hi, fun j hj => not_lt.1 (hmin j hj)⟩
  choose sel hsel using h
  refine ⟨sel, measurable_to_countable' fun i => ?_, hsel⟩
  have hEq : sel ⁻¹' {i} = {a | p a i} ∩ ⋂ j, ⋂ (_ : j < i), {a | p a j}ᶜ := by
    ext a
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      mem_compl_iff]
    constructor
    · rintro rfl
      exact ⟨(hsel a).1, fun j hj hpj => absurd ((hsel a).2 j hpj) (not_le.2 hj)⟩
    · rintro ⟨hpi, hlt⟩
      refine le_antisymm ((hsel a).2 i hpi) (not_lt.1 fun hc => ?_)
      exact hlt _ hc (hsel a).1
  rw [hEq]
  exact (hp i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hp j).compl)

/-- Evaluating a countable family of measurable maps at a measurable index is measurable. -/
theorem measurable_apply_countable_index [MeasurableSpace β] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {i : α → ι} (hi : Measurable i) (f : ι → α → β)
    (hf : ∀ k, Measurable (f k)) : Measurable fun a => f (i a) a := by
  have h : Measurable fun q : α × ι => f q.2 q.1 :=
    measurable_from_prod_countable_left fun k => hf k
  exact h.comp (measurable_id.prodMk hi)

/-- A map which is measurable on each member of a countable measurable cover is measurable. -/
theorem measurable_of_countable_cover [MeasurableSpace β] [Countable ι] (A : ι → Set α)
    (hA : ∀ i, MeasurableSet (A i)) (hcover : ∀ a, ∃ i, a ∈ A i) (f : α → β)
    (hf : ∀ i, Measurable ((A i).domRestrict f)) : Measurable f := by
  intro s hs
  have hEq : f ⁻¹' s = ⋃ i, Subtype.val '' ((A i).domRestrict f ⁻¹' s) := by
    ext a
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := hcover a
      exact ⟨i, ⟨a, hi⟩, ha, rfl⟩
    · rintro ⟨i, b, hb, rfl⟩
      exact hb
  rw [hEq]
  exact MeasurableSet.iUnion fun i => (hA i).subtype_image (hf i hs)

/-- A map which is continuous on each member of a countable measurable cover is measurable. -/
theorem measurable_of_countable_cover_continuousOn [TopologicalSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Countable ι] (A : ι → Set α)
    (hA : ∀ i, MeasurableSet (A i)) (hcover : ∀ a, ∃ i, a ∈ A i) (f : α → β)
    (hf : ∀ i, ContinuousOn f (A i)) : Measurable f :=
  measurable_of_countable_cover A hA hcover f fun i => (hf i).domRestrict.measurable

/-- Let `F a` be a Carathéodory function on a compact space `Y`, and let `G a y` be a Carathéodory
output. If every minimiser `y` of `F a` has output `G a y = m a`, then `m` is measurable. The
minimiser itself need not be unique. -/
theorem measurable_of_argmin_value {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [SeparableSpace Y] [Nonempty Y] [TopologicalSpace Z] [MetrizableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (F : α → Y → ℝ) (hFm : ∀ y, Measurable fun a => F a y)
    (hFc : ∀ a, Continuous (F a)) (G : α → Y → Z) (hGm : ∀ y, Measurable fun a => G a y)
    (hGc : ∀ a, Continuous (G a)) (m : α → Z)
    (hm : ∀ a y, (∀ y', F a y ≤ F a y') → G a y = m a) : Measurable m := by
  let := metrizableSpaceMetric Z
  refine measurable_of_isClosed fun C hC => ?_
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  let M : α → ℝ := fun a => ⨅ y, F a y
  have hM : Measurable M := measurable_iInf_of_continuous F hFm hFc
  let H : α → Y → ℝ := fun a y => max (F a y - M a) (Metric.infDist (G a y) C)
  have hHm : ∀ y, Measurable fun a => H a y := fun y =>
    ((hFm y).sub hM).max ((Metric.continuous_infDist_pt C).measurable.comp (hGm y))
  have hHc : ∀ a, Continuous (H a) := fun a =>
    ((hFc a).sub continuous_const).max ((Metric.continuous_infDist_pt C).comp (hGc a))
  have hEq : m ⁻¹' C = {a | ∃ y, H a y ≤ 0} := by
    ext a
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hFc a).continuousOn
    have hmin : ∀ y, F a y₀ ≤ F a y := fun y => hy₀ (mem_univ y)
    have hbdd : BddBelow (range (F a)) := ⟨F a y₀, by
      rintro _ ⟨y, rfl⟩
      exact hmin y⟩
    have hMa : M a = F a y₀ := le_antisymm (ciInf_le hbdd y₀) (le_ciInf hmin)
    constructor
    · intro ha
      refine ⟨y₀, max_le (by rw [hMa, sub_self]) ?_⟩
      rw [hm a y₀ hmin]
      exact (Metric.infDist_zero_of_mem (show m a ∈ C from ha)).le
    · rintro ⟨y, hy⟩
      have h1 : F a y - M a ≤ 0 := (le_max_left _ _).trans hy
      have h2 : Metric.infDist (G a y) C ≤ 0 := (le_max_right _ _).trans hy
      have hymin : ∀ y', F a y ≤ F a y' := fun y' => by
        have := hmin y'
        linarith only [h1, hMa, this]
      have hGC : G a y ∈ C :=
        (hC.mem_iff_infDist_zero hCne).2 (le_antisymm h2 Metric.infDist_nonneg)
      rw [mem_preimage, ← hm a y hymin]
      exact hGC
  rw [hEq]
  exact measurableSet_exists_le_of_compact H hHm hHc measurable_const

/-- The unique minimiser of a Carathéodory function on a compact metrisable space is measurable. -/
theorem measurable_argmin {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (F : α → Y → ℝ) (hFm : ∀ y, Measurable fun a => F a y)
    (hFc : ∀ a, Continuous (F a)) (m : α → Y)
    (hm : ∀ a y, (∀ y', F a y ≤ F a y') → y = m a) : Measurable m := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact measurable_of_empty m
  have : Nonempty Y := ⟨m a₀⟩
  exact measurable_of_argmin_value F hFm hFc (fun _ y => y) (fun _ => measurable_const)
    (fun _ => continuous_id) m hm

/-- Two vectors of least Euclidean norm in a convex set are equal. -/
theorem eq_of_leastNorm_convex {d : ℕ} {s : Set (PDE.Vec d)} (hs : Convex ℝ s) {x y : PDE.Vec d}
    (hx : x ∈ s) (hy : y ∈ s) (hxmin : ∀ w ∈ s, PDE.vecEuclideanNorm x ≤ PDE.vecEuclideanNorm w)
    (hymin : ∀ w ∈ s, PDE.vecEuclideanNorm y ≤ PDE.vecEuclideanNorm w) : x = y := by
  have hsq : ∀ u v : PDE.Vec d, PDE.vecEuclideanNorm u ≤ PDE.vecEuclideanNorm v →
      ∑ i, u i ^ 2 ≤ ∑ i, v i ^ 2 := by
    intro u v h
    unfold PDE.vecEuclideanNorm at h
    rw [Real.sqrt_le_sqrt_iff (PDE.vecNormSq_nonneg v), PDE.vecNormSq_eq_sum_sq,
      PDE.vecNormSq_eq_sum_sq] at h
    exact h
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ s :=
    hs hx hy (by norm_num) (by norm_num) (by norm_num)
  have h1 := hsq _ _ (hxmin _ hmid)
  have h2 := hsq _ _ (hymin _ hmid)
  have hpar : ∑ i, ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y : PDE.Vec d) i ^ 2
      = (∑ i, x i ^ 2) / 2 + (∑ i, y i ^ 2) / 2 - (∑ i, (x i - y i) ^ 2) / 4 := by
    simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h0 : ∑ i, (x i - y i) ^ 2 = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith only [h1, h2, hpar]
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i - y i)).1 h0 i
    (Finset.mem_univ i)
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero hi)

/-- The vector of least Euclidean norm in the convex hull of finitely many measurably varying
vectors is measurable. -/
theorem measurable_leastNorm_convexHull {d : ℕ} [Finite ι] [Nonempty ι]
    (v : α → ι → PDE.Vec d) (hv : ∀ i, Measurable fun a => v a i) (m : α → PDE.Vec d)
    (hmem : ∀ a, m a ∈ convexHull ℝ (range (v a)))
    (hmin : ∀ a, ∀ w ∈ convexHull ℝ (range (v a)),
      PDE.vecEuclideanNorm (m a) ≤ PDE.vecEuclideanNorm w) : Measurable m := by
  classical
  have := Fintype.ofFinite ι
  let K : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hKsingle : ∀ i, (Pi.single i 1 : ι → ℝ) ∈ K := fun i =>
    ⟨fun j => by
      rw [Pi.single_apply]
      split_ifs <;> norm_num, by simp⟩
  have hKconv : Convex ℝ K := by
    intro w hw w' hw' s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (hw.1 i)) (mul_nonneg ht (hw'.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw.2, hw'.2, mul_one, hst]
  have hKcpt : IsCompact K := by
    have hsub : K ⊆ Set.pi univ fun _ => Icc (0 : ℝ) 1 := fun w hw i _ =>
      ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
    refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    have hK : K = (⋂ i, {w : ι → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w
      simp [K]
    rw [hK]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKcpt
  have : Nonempty K := ⟨⟨_, hKsingle (Classical.arbitrary ι)⟩⟩
  let G : α → K → PDE.Vec d := fun a w => ∑ i, (w : ι → ℝ) i • v a i
  have hGm : ∀ w, Measurable fun a => G a w := fun w =>
    Finset.measurable_sum _ fun i _ => (hv i).const_smul ((w : ι → ℝ) i)
  have hGc : ∀ a, Continuous (G a) := fun a =>
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  have hnorm : Continuous fun x : PDE.Vec d => PDE.vecEuclideanNorm x := by
    unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
    fun_prop
  have hGmem : ∀ a w, G a w ∈ convexHull ℝ (range (v a)) := fun a w =>
    (convex_convexHull ℝ _).sum_mem (fun i _ => w.2.1 i) w.2.2
      fun i _ => subset_convexHull ℝ _ (mem_range_self i)
  have hGsurj : ∀ a, m a ∈ range (G a) := by
    intro a
    have hsub : convexHull ℝ (range (v a)) ⊆ range (G a) := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨i, rfl⟩
        refine ⟨⟨_, hKsingle i⟩, ?_⟩
        simp [G]
      · rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ s t hs ht hst
        refine ⟨⟨s • (w : ι → ℝ) + t • (w' : ι → ℝ),
          hKconv w.2 w'.2 hs ht hst⟩, ?_⟩
        simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          Finset.sum_add_distrib, Finset.smul_sum]
    exact hsub (hmem a)
  refine measurable_of_argmin_value (fun a w => PDE.vecEuclideanNorm (G a w))
    (fun w => hnorm.measurable.comp (hGm w)) (fun a => hnorm.comp (hGc a)) G hGm hGc m ?_
  intro a w hw
  obtain ⟨w₀, hw₀⟩ := hGsurj a
  refine eq_of_leastNorm_convex (convex_convexHull ℝ _) (hGmem a w) (hmem a) ?_ (hmin a)
  intro z hz
  have h1 : PDE.vecEuclideanNorm (G a w) ≤ PDE.vecEuclideanNorm (m a) := hw₀ ▸ hw w₀
  exact h1.trans (hmin a z hz)

end IsotropicDrift.Foundations
