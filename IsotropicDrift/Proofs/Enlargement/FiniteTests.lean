/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Contacts
import PDEFoundation.Analysis.HilbertDictionary
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

/-!
# Borel tests on a finite list of trial balls

The existential geometric tests project closed constraints with a witness in
a compact ball and a positive slack for the strict inequality. Taking the
countable union over witness bounds and slacks gives Borel sets.
-/

public section

open Set MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The labelled family described by a finite tuple of trial coordinates.
Coordinates of radius zero can represent absent balls in the Borel tests. -/
@[expose] def finiteTrialBalls {N : ℕ} (L : Fin N → Label d) (A : Fin N → Vec d × ℝ) :
    Set (LBall d) :=
  range fun i => ⟨L i, (A i).1, (A i).2⟩

private theorem measurableSet_project_closed_strict {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Set (X × Vec d)} (hA : IsClosed A)
    {f : X × Vec d → ℝ} (hf : Continuous f) :
    MeasurableSet {x | ∃ z : Vec d, (x, z) ∈ A ∧ f (x, z) < 0} := by
  let K (n : ℕ) := Metric.closedBall (0 : Vec d) (n : ℝ)
  let P (n k : ℕ) : Set (X × K n) :=
    {q | (q.1, (q.2 : Vec d)) ∈ A ∧ f (q.1, (q.2 : Vec d)) ≤ -(1 / (k + 1 : ℝ))}
  have hP (n k : ℕ) : IsClosed (P n k) := by
    have h : Continuous fun q : X × K n => (q.1, (q.2 : Vec d)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    exact (hA.preimage h).inter (isClosed_le (hf.comp h) continuous_const)
  have hImage (n k : ℕ) : MeasurableSet (Prod.fst '' P n k) := by
    let : CompactSpace (K n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (isClosedMap_fst_of_compactSpace _ (hP n k)).measurableSet
  have he : {x | ∃ z : Vec d, (x, z) ∈ A ∧ f (x, z) < 0} =
      ⋃ n : ℕ, ⋃ k : ℕ, Prod.fst '' P n k := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨z, hz, hlt⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (dist z (0 : Vec d))
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
      exact ⟨n, k, (x, ⟨z, Metric.mem_closedBall.mpr hn.le⟩), ⟨hz, by linarith only [hk]⟩, rfl⟩
    · rintro ⟨n, k, ⟨_, z⟩, ⟨hz, hk⟩, rfl⟩
      have hpos : 0 < 1 / (k + 1 : ℝ) := by positivity
      exact ⟨z, hz, by linarith only [hk, hpos]⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => hImage n k

private theorem mem_ballsUnion_finiteTrial {N : ℕ} (L : Fin N → Label d) (A : Fin N → Vec d × ℝ)
    (z : Vec d) :
    z ∈ ballsUnion (finiteTrialBalls L A) ↔ ∃ j, vecEuclideanNorm (z - (A j).1) < (A j).2 := by
  constructor
  · intro hz
    obtain ⟨B, ⟨j, rfl⟩, hB⟩ := mem_iUnion₂.mp hz
    exact ⟨j, hB⟩
  · rintro ⟨j, hj⟩
    exact mem_iUnion₂_of_mem (show (⟨L j, (A j).1, (A j).2⟩ : LBall d) ∈ finiteTrialBalls L A
      from mem_range_self j) hj

private theorem frontier_eBall_iff {x z : Vec d} {r : ℝ} :
    z ∈ frontier (eBall x r) ↔ 0 < r ∧ vecEuclideanNorm (z - x) = r := by
  by_cases hp : 0 < r
  · let e := (PDE.Internal.toHilbert (d := d)).toHomeomorph
    have he : e ⁻¹' Metric.ball (e x) r = eBall x r := by
      ext y
      change dist (PDE.Internal.toHilbert y) (PDE.Internal.toHilbert x) < r ↔
        vecEuclideanNorm (y - x) < r
      rw [dist_eq_norm, ← map_sub, PDE.Internal.toHilbert_apply, ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
    rw [← he, ← e.preimage_frontier, frontier_ball _ hp.ne']
    change (dist (PDE.Internal.toHilbert z) (PDE.Internal.toHilbert x) = r ↔ _)
    rw [dist_eq_norm, ← map_sub, PDE.Internal.toHilbert_apply, ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
    exact ⟨fun h => ⟨hp, h⟩, And.right⟩
  · have he : eBall x r = ∅ := eq_empty_iff_forall_notMem.2 fun _ h =>
      hp ((vecEuclideanNorm_nonneg _).trans_lt h)
    simp only [he, frontier_empty, notMem_empty, hp, false_and]

private theorem mem_contact_finiteTrial_iff {N : ℕ}
    (L : Fin N → Label d) (A : Fin N → Vec d × ℝ) (q : Vec d × ℝ) (i : Fin N) :
    (⟨L i, (A i).1, (A i).2⟩ : LBall d) ∈ contactBalls (finiteTrialBalls L A) q ↔
      0 < (A i).2 ∧ ∃ z : Vec d, vecEuclideanNorm (z - (A i).1) = (A i).2 ∧
        (∀ j, (A j).2 ≤ vecEuclideanNorm (z - (A j).1)) ∧
        vecEuclideanNorm (z - q.1) < 10 * Real.sqrt d * q.2 := by
  let U := finiteTrialBalls L A
  have hU : IsOpen (ballsUnion U) := isOpen_iUnion fun B => isOpen_iUnion
    fun _ => enlargement_isOpen_eBall B.center B.radius
  constructor
  · rintro ⟨_, z, ⟨hzB, hzU⟩, hzq⟩
    obtain ⟨hp, he⟩ := frontier_eBall_iff.mp hzB
    refine ⟨hp, z, he, fun j => le_of_not_gt fun hj => ?_, hzq⟩
    exact (hU.frontier_eq ▸ hzU).2 ((mem_ballsUnion_finiteTrial L A z).mpr ⟨j, hj⟩)
  · rintro ⟨hp, z, he, hout, hzq⟩
    let B : LBall d := ⟨L i, (A i).1, (A i).2⟩
    have hzB : z ∈ frontier B.ball := frontier_eBall_iff.mpr ⟨hp, he⟩
    have hb : B ∈ U := mem_range_self i
    refine ⟨hb, z, ⟨hzB, ?_⟩, hzq⟩
    rw [hU.frontier_eq]
    refine ⟨closure_mono (subset_biUnion_of_mem (u := LBall.ball) hb) hzB.1, fun hn => ?_⟩
    obtain ⟨j, hj⟩ := (mem_ballsUnion_finiteTrial L A z).mp hn
    exact (hout j).not_gt hj

section MeasurableTests

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
  {L : Ω → Fin N → Label d} {A : Ω → Fin N → Vec d × ℝ} {q : Ω → Vec d × ℝ}

/-- Containment of the trial in the finite union is a Borel test. -/
theorem measurableSet_trial_contained (hA : Measurable A) (hq : Measurable q) :
    MeasurableSet {ω | eBall (q ω).1 (q ω).2 ⊆ ballsUnion (finiteTrialBalls (L ω) (A ω))} := by
  let X := (Fin N → Vec d × ℝ) × (Vec d × ℝ)
  let C : Set (X × Vec d) := ⋂ j : Fin N, {x | (x.1.1 j).2 ≤ vecEuclideanNorm (x.2 - (x.1.1 j).1)}
  let f (x : X × Vec d) := vecEuclideanNorm (x.2 - x.1.2.1) - x.1.2.2
  have hc (j : Fin N) : Continuous fun x : X × Vec d => x.1.1 j :=
    (continuous_apply j).comp continuous_fst.fst
  have hC : IsClosed C := by
    change IsClosed (⋂ j : Fin N, {x : X × Vec d | (x.1.1 j).2 ≤ vecEuclideanNorm (x.2 - (x.1.1 j).1)})
    exact isClosed_iInter fun j => isClosed_le (hc j).snd
      (continuous_vecEuclideanNorm.comp (continuous_snd.sub (hc j).fst))
  have hf : Continuous f :=
    (continuous_vecEuclideanNorm.comp (continuous_snd.sub continuous_fst.snd.fst)).sub
      continuous_fst.snd.snd
  have h := (measurableSet_project_closed_strict hC hf).preimage (hA.prodMk hq)
  have he : {ω | eBall (q ω).1 (q ω).2 ⊆ ballsUnion (finiteTrialBalls (L ω) (A ω))} =
      ((fun ω => (A ω, q ω)) ⁻¹' {x | ∃ z, (x, z) ∈ C ∧ f (x, z) < 0})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_exists, not_and, not_lt]
    constructor
    · intro h z hc
      have hc' := mem_iInter.mp hc
      by_contra hz
      have hz' : z ∈ eBall (q ω).1 (q ω).2 := sub_neg.mp (not_le.mp hz)
      obtain ⟨j, hj⟩ := (mem_ballsUnion_finiteTrial _ _ _).mp (h hz')
      exact (hc' j).not_gt hj
    · intro h z hz
      apply (mem_ballsUnion_finiteTrial _ _ _).mpr
      by_contra! hn
      exact (not_le_of_gt (sub_neg.mpr hz)) (h z (mem_iInter.mpr hn))
  rw [he]
  exact h.compl

/-- Membership of a tuple entry in the contact list is Borel. -/
theorem measurableSet_trial_contact (hA : Measurable A) (hq : Measurable q) (i : Fin N) :
    MeasurableSet {ω | (⟨L ω i, (A ω i).1, (A ω i).2⟩ : LBall d) ∈
      contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω)} := by
  let X := (Fin N → Vec d × ℝ) × (Vec d × ℝ)
  let C : Set (X × Vec d) :=
    {x | vecEuclideanNorm (x.2 - (x.1.1 i).1) = (x.1.1 i).2} ∩
      ⋂ j : Fin N, {x | (x.1.1 j).2 ≤ vecEuclideanNorm (x.2 - (x.1.1 j).1)}
  let f (x : X × Vec d) := vecEuclideanNorm (x.2 - x.1.2.1) - (10 * Real.sqrt d) * x.1.2.2
  have hc (j : Fin N) : Continuous fun x : X × Vec d => x.1.1 j :=
    (continuous_apply j).comp continuous_fst.fst
  have hn (j : Fin N) : Continuous fun x : X × Vec d => vecEuclideanNorm (x.2 - (x.1.1 j).1) :=
    continuous_vecEuclideanNorm.comp (continuous_snd.sub (hc j).fst)
  have hC : IsClosed C := by
    change IsClosed ({x : X × Vec d | vecEuclideanNorm (x.2 - (x.1.1 i).1) = (x.1.1 i).2} ∩
      ⋂ j : Fin N, {x : X × Vec d | (x.1.1 j).2 ≤ vecEuclideanNorm (x.2 - (x.1.1 j).1)})
    exact (isClosed_eq (hn i) (hc i).snd).inter (isClosed_iInter fun j => isClosed_le (hc j).snd (hn j))
  have hf : Continuous f :=
    (continuous_vecEuclideanNorm.comp (continuous_snd.sub continuous_fst.snd.fst)).sub
      (continuous_const.mul continuous_fst.snd.snd)
  have he : {ω | (⟨L ω i, (A ω i).1, (A ω i).2⟩ : LBall d) ∈
      contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω)} =
      {ω | 0 < (A ω i).2} ∩ ((fun ω => (A ω, q ω)) ⁻¹'
        {x | ∃ z, (x, z) ∈ C ∧ f (x, z) < 0}) := by
    ext ω
    simp only [mem_contact_finiteTrial_iff, mem_inter_iff, mem_ofPred_eq, mem_preimage, C, f,
      sub_neg, and_assoc, mem_iInter]
    rfl
  rw [he]
  exact (measurableSet_lt measurable_const ((measurable_pi_apply i).comp hA).snd).inter
    ((measurableSet_project_closed_strict hC hf).preimage (hA.prodMk hq))

/-- Membership of a tuple entry in the near-contact list is Borel. -/
theorem measurableSet_trial_near (hA : Measurable A) (hq : Measurable q) (i : Fin N) :
    MeasurableSet {ω | (⟨L ω i, (A ω i).1, (A ω i).2⟩ : LBall d) ∈
      nearBalls (finiteTrialBalls (L ω) (A ω)) (q ω)} := by
  let X := (Vec d × ℝ) × (Vec d × ℝ)
  let f (x : X × Vec d) := max (vecEuclideanNorm (x.2 - x.1.1.1) - x.1.1.2)
    (vecEuclideanNorm (x.2 - x.1.2.1) - 2.5 * x.1.2.2)
  have hf : Continuous f :=
    ((continuous_vecEuclideanNorm.comp (continuous_snd.sub continuous_fst.fst.fst)).sub
      continuous_fst.fst.snd).max
      ((continuous_vecEuclideanNorm.comp (continuous_snd.sub continuous_fst.snd.fst)).sub
        (continuous_const.mul continuous_fst.snd.snd))
  have h := measurableSet_project_closed_strict (A := (univ : Set (X × Vec d))) isClosed_univ hf
  have he : {ω | (⟨L ω i, (A ω i).1, (A ω i).2⟩ : LBall d) ∈
      nearBalls (finiteTrialBalls (L ω) (A ω)) (q ω)} =
      {ω | (⟨L ω i, (A ω i).1, (A ω i).2⟩ : LBall d) ∈
        contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω)} ∩
        ((fun ω => (A ω i, q ω)) ⁻¹' {x | ∃ z, (x, z) ∈ (univ : Set (X × Vec d)) ∧ f (x, z) < 0}) := by
    ext ω
    change (_ ∧ (eBall (A ω i).1 (A ω i).2 ∩ eBall (q ω).1 (2.5 * (q ω).2)).Nonempty) ↔ _
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_univ, true_and, f, max_lt_iff, sub_neg]
    exact and_congr_right fun _ => Iff.rfl
  rw [he]
  exact (measurableSet_trial_contact hA hq i).inter (h.preimage (((measurable_pi_apply i).comp hA).prodMk hq))

end MeasurableTests

end IsotropicDrift.Construction

end
