/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.RemovalGeometry
public import PDEFoundation.Geometry.EuclideanBall
public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Proofs.Clearing.AnnulusRegularity
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The processed balls are a Borel function of the geometry

The countably many Borel sets of configurations on which the processed balls
are fixed (Section 8). -/

public section

open PDE Set MeasureTheory Filter TopologicalSpace
open IsotropicDrift.Foundations.Clearing
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {X : Type*} [MeasurableSpace X]

private theorem measurableSet_exists_nonpos (Φ : X → Vec d → ℝ)
    (hc : ∀ a, Continuous (Φ a)) (hm : ∀ y, Measurable fun a => Φ a y)
    (hco : ∀ a, ∃ M : ℝ, ∀ y, Φ a y ≤ 1 → ‖y‖ ≤ M) :
    MeasurableSet {a | ∃ y, Φ a y ≤ 0} := by
  have he : {a | ∃ y, Φ a y ≤ 0} = ⋂ n : ℕ, ⋃ i : ℕ,
      {a | Φ a (denseSeq (Vec d) i) < 1 / ((n : ℝ) + 1)} := by
    ext a
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩ n
      have hopen : IsOpen {z | Φ a z < 1 / ((n : ℝ) + 1)} :=
        isOpen_lt (hc a) continuous_const
      obtain ⟨i, hi⟩ := (denseRange_denseSeq (Vec d)).exists_mem_open hopen
        ⟨y, lt_of_le_of_lt hy (by positivity)⟩
      exact ⟨i, hi⟩
    · intro h
      choose i hi using h
      obtain ⟨M, hM⟩ := hco a
      have hbound (n : ℕ) : denseSeq (Vec d) (i n) ∈ Metric.closedBall (0 : Vec d) M := by
        rw [mem_closedBall_zero_iff]
        refine hM _ ((hi n).le.trans ?_)
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_left (Nat.cast_nonneg n)
      obtain ⟨y, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Vec d) M).tendsto_subseq hbound
      refine ⟨y, ?_⟩
      exact le_of_tendsto_of_tendsto' (((hc a).tendsto y).comp hlim)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
        (fun n => (hi (φ n)).le)
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt (hm _) measurable_const

private theorem norm_le_of_ball_bound {c y : Vec d} {r : ℝ}
    (h : vecEuclideanNorm (y - c) - r ≤ 1) :
    ‖y‖ ≤ vecEuclideanNorm c + (r + 1) := by
  have h₁ : ‖y‖ ≤ vecEuclideanNorm y := by
    refine (pi_norm_le_iff_of_nonneg (vecEuclideanNorm_nonneg _)).mpr fun i => ?_
    exact abs_apply_le_vecEuclideanNorm y i
  have h₂ := vecEuclideanNorm_add_le (y - c) c
  rw [sub_add_cancel] at h₂
  linarith only [h, h₁, h₂]

private theorem measurable_norm_sub {c : X → Vec d} (hc : Measurable c) (y : Vec d) :
    Measurable fun a => vecEuclideanNorm (y - c a) :=
  continuous_vecEuclideanNorm.measurable.comp (measurable_const.sub hc)

private theorem continuous_norm_sub (c : Vec d) :
    Continuous fun y : Vec d => vecEuclideanNorm (y - c) :=
  continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)

private theorem measurableSet_closedDouble_meets_annulus {c x : X → Vec d} {ρ R : X → ℝ}
    (hc : Measurable c) (hρ : Measurable ρ) (hx : Measurable x) (hR : Measurable R)
    (hρp : ∀ a, 0 < ρ a) (hRp : ∀ a, 0 < R a) :
    MeasurableSet {a | (euclideanClosedBall (c a) (2 * ρ a) ∩
      closure (clearA (x a) (R a))).Nonempty} := by
  let Φ (a : X) (y : Vec d) : ℝ := max (vecEuclideanNorm (y - c a) - 2 * ρ a)
    (max (1.10 * R a - vecEuclideanNorm (y - x a)) (vecEuclideanNorm (y - x a) - 1.60 * R a))
  have he : {a | (euclideanClosedBall (c a) (2 * ρ a) ∩
      closure (clearA (x a) (R a))).Nonempty} = {a | ∃ y, Φ a y ≤ 0} := by
    ext a
    refine exists_congr fun y => ?_
    rw [mem_inter_iff, closure_clearA (x a) (hRp a),
      mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg two_pos.le (hρp a).le)]
    simp only [Φ, mem_ofPred_eq, max_le_iff, sub_nonpos]
  rw [he]
  refine measurableSet_exists_nonpos Φ (fun a => ?_) (fun y => ?_) (fun a => ?_)
  · exact ((continuous_norm_sub (c a)).sub continuous_const).max
      ((continuous_const.sub (continuous_norm_sub (x a))).max
        ((continuous_norm_sub (x a)).sub continuous_const))
  · exact ((measurable_norm_sub hc y).sub (hρ.const_mul 2)).max
      (((hR.const_mul _).sub (measurable_norm_sub hx y)).max
        ((measurable_norm_sub hx y).sub (hR.const_mul _)))
  · exact ⟨_, fun y hy => norm_le_of_ball_bound ((le_max_left _ _).trans hy)⟩

private theorem measurableSet_closedDoubles_meet {c e : X → Vec d} {ρ σ : X → ℝ}
    (hc : Measurable c) (hρ : Measurable ρ) (he' : Measurable e) (hσ : Measurable σ)
    (hρp : ∀ a, 0 < ρ a) (hσp : ∀ a, 0 < σ a) :
    MeasurableSet {a | (euclideanClosedBall (c a) (2 * ρ a) ∩
      euclideanClosedBall (e a) (2 * σ a)).Nonempty} := by
  let Φ (a : X) (y : Vec d) : ℝ := max (vecEuclideanNorm (y - c a) - 2 * ρ a)
    (vecEuclideanNorm (y - e a) - 2 * σ a)
  have he : {a | (euclideanClosedBall (c a) (2 * ρ a) ∩
      euclideanClosedBall (e a) (2 * σ a)).Nonempty} = {a | ∃ y, Φ a y ≤ 0} := by
    ext a
    refine exists_congr fun y => ?_
    rw [mem_inter_iff,
      mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg two_pos.le (hρp a).le),
      mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg two_pos.le (hσp a).le)]
    simp only [Φ, max_le_iff, sub_nonpos]
  rw [he]
  refine measurableSet_exists_nonpos Φ (fun a => ?_) (fun y => ?_) (fun a => ?_)
  · exact ((continuous_norm_sub (c a)).sub continuous_const).max
      ((continuous_norm_sub (e a)).sub continuous_const)
  · exact ((measurable_norm_sub hc y).sub (hρ.const_mul 2)).max
      ((measurable_norm_sub he' y).sub (hσ.const_mul 2))
  · exact ⟨_, fun y hy => norm_le_of_ball_bound ((le_max_left _ _).trans hy)⟩

/-- With the generations fixed, membership of a ball in the processed family
is a Borel condition on the centres, radii and the annulus. -/
theorem measurableSet_clearing_processed {ι : Type*} [Countable ι]
    (c : X → ι → Vec d) (ρ : X → ι → ℝ) (j : ι → ℕ) (x : X → Vec d) (R : X → ℝ)
    (hc : ∀ i, Measurable fun a => c a i) (hρ : ∀ i, Measurable fun a => ρ a i)
    (hx : Measurable x) (hR : Measurable R) (hρp : ∀ a i, 0 < ρ a i)
    (hRp : ∀ a, 0 < R a) (k : ℕ) (i : ι) :
    MeasurableSet {a | i ∈ removalProcessed (c a) (ρ a) j k
      (closure (clearA (x a) (R a)))} := by
  have hmeet (n : ℕ) : ∀ i : ι, MeasurableSet {a | (euclideanClosedBall (c a i) (2 * ρ a i) ∩
      removalSupport (c a) (ρ a) j k (closure (clearA (x a) (R a))) n).Nonempty} := by
    induction n with
    | zero =>
      intro i
      exact measurableSet_closedDouble_meets_annulus (hc i) (hρ i) hx hR
        (fun a => hρp a i) hRp
    | succ n ih =>
      intro i
      have he : {a | (euclideanClosedBall (c a i) (2 * ρ a i) ∩
            removalSupport (c a) (ρ a) j k (closure (clearA (x a) (R a))) (n + 1)).Nonempty} =
          {a | (euclideanClosedBall (c a i) (2 * ρ a i) ∩
            removalSupport (c a) (ρ a) j k (closure (clearA (x a) (R a))) n).Nonempty} ∪
          ⋃ l : ι, ⋃ _ : j l = k - (n + 1),
            {a | (euclideanClosedBall (c a l) (2 * ρ a l) ∩
              removalSupport (c a) (ρ a) j k (closure (clearA (x a) (R a))) n).Nonempty} ∩
            {a | (euclideanClosedBall (c a i) (2 * ρ a i) ∩
              euclideanClosedBall (c a l) (2 * ρ a l)).Nonempty} := by
        ext a
        simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        rw [removalSupport]
        constructor
        · rintro ⟨y, hy, h | h⟩
          · exact Or.inl ⟨y, hy, h⟩
          · obtain ⟨l, hl⟩ := mem_iUnion.mp h
            exact Or.inr ⟨l.val, l.property.1, l.property.2, y, hy, hl⟩
        · rintro (⟨y, hy, h⟩ | ⟨l, hl, hm, y, hy, hyl⟩)
          · exact ⟨y, hy, Or.inl h⟩
          · exact ⟨y, hy, Or.inr (mem_iUnion.mpr ⟨⟨l, hl, hm⟩, hyl⟩)⟩
      rw [he]
      exact (ih i).union (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
        (ih l).inter (measurableSet_closedDoubles_meet (hc i) (hρ i) (hc l) (hρ l)
          (fun a => hρp a i) (fun a => hρp a l)))
  change MeasurableSet {a | 9 ≤ j i ∧ j i < k ∧ (j i = k - (k - (j i + 1) + 1) ∧
    (euclideanClosedBall (c a i) (2 * ρ a i) ∩
      removalSupport (c a) (ρ a) j k (closure (clearA (x a) (R a)))
        (k - (j i + 1))).Nonempty)}
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (hmeet _ i)))

end IsotropicDrift.Construction
