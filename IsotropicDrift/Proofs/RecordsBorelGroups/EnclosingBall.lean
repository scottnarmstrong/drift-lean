/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.RandomSets
public import IsotropicDrift.Construction.Merge
public import PDEFoundation.Ambient.EuclideanNorm
import IsotropicDrift.Proofs.Merge.Enclosing
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences

/-!
# The ball of least radius of a random finite family of balls is Borel (Section 13)

The least ball containing finitely many balls `B̄_{r_i}(c_i)` is the unique minimiser of
`x ↦ max_i (|x - c_i| + r_i)`.  The minimum is a countable infimum and the minimiser the limit of
the first near-minimisers in a countable dense sequence, so both are measurable.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open IsotropicDrift IsotropicDrift.Construction
open scoped Topology

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The unit vector in the first direction. -/
private theorem exists_unit_vector (hd : 0 < d) :
    ∃ e : PDE.Vec d, PDE.vecEuclideanNorm e = 1 := by
  refine ⟨Pi.single (⟨0, hd⟩ : Fin d) 1, ?_⟩
  have h : PDE.vecNormSq (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : PDE.Vec d) = 1 := by
    rw [PDE.vecNormSq_eq_sum_sq, Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [PDE.vecEuclideanNorm, h, Real.sqrt_one]

/-- From the centre `c` there is a unit direction pointing away from `z`. -/
private theorem exists_far_direction (hd : 0 < d) (c z : PDE.Vec d) :
    ∃ u : PDE.Vec d, PDE.vecEuclideanNorm u = 1 ∧ ∀ t : ℝ, 0 ≤ t →
      PDE.vecEuclideanNorm (c + t • u - z) = PDE.vecEuclideanNorm (c - z) + t := by
  by_cases h : c = z
  · obtain ⟨e, he⟩ := exists_unit_vector hd
    refine ⟨e, he, fun t ht => ?_⟩
    rw [h, add_sub_cancel_left, PDE.vecEuclideanNorm_smul, he, sub_self,
      PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl, abs_of_nonneg ht, mul_one, zero_add]
  · have hn : 0 < PDE.vecEuclideanNorm (c - z) :=
      lt_of_le_of_ne (PDE.vecEuclideanNorm_nonneg _) fun h0 =>
        h (sub_eq_zero.mp (PDE.vecEuclideanNorm_eq_zero_iff.mp h0.symm))
    refine ⟨(PDE.vecEuclideanNorm (c - z))⁻¹ • (c - z), ?_, fun t ht => ?_⟩
    · rw [PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    · have he : c + t • ((PDE.vecEuclideanNorm (c - z))⁻¹ • (c - z)) - z =
          (1 + t * (PDE.vecEuclideanNorm (c - z))⁻¹) • (c - z) := by
        rw [add_smul, one_smul, smul_smul]
        abel
      have ht' : 0 ≤ t * (PDE.vecEuclideanNorm (c - z))⁻¹ :=
        mul_nonneg ht (inv_nonneg.2 hn.le)
      rw [he, PDE.vecEuclideanNorm_smul, abs_of_nonneg (by linarith only [ht'])]
      field_simp

/-- A closed ball lies in another closed ball iff the distance of the centres plus the radius is
at most the radius. -/
theorem rbg_closedEBall_subset_iff (hd : 0 < d) {c z : PDE.Vec d} {r R : ℝ} (hr : 0 ≤ r) :
    closedEBall c r ⊆ closedEBall z R ↔ PDE.vecEuclideanNorm (z - c) + r ≤ R := by
  constructor
  · intro h
    obtain ⟨u, hu, hfar⟩ := exists_far_direction hd c z
    have hx : c + r • u ∈ closedEBall c r := by
      change PDE.vecEuclideanNorm (c + r • u - c) ≤ r
      rw [add_sub_cancel_left, PDE.vecEuclideanNorm_smul, hu, abs_of_nonneg hr, mul_one]
    have := h hx
    change PDE.vecEuclideanNorm (c + r • u - z) ≤ R at this
    rwa [hfar r hr, PDE.vecEuclideanNorm_sub_comm] at this
  · intro h x hx
    change PDE.vecEuclideanNorm (x - c) ≤ r at hx
    change PDE.vecEuclideanNorm (x - z) ≤ R
    have ht := PDE.vecEuclideanNorm_add_le (x - c) (c - z)
    rw [sub_add_sub_cancel, PDE.vecEuclideanNorm_sub_comm c z] at ht
    linarith only [ht, hx, h]

/-- The same for an open ball of positive radius inside a closed ball. -/
theorem rbg_eBall_subset_closedEBall_iff (hd : 0 < d) {c z : PDE.Vec d} {r R : ℝ} (hr : 0 < r) :
    eBall c r ⊆ closedEBall z R ↔ PDE.vecEuclideanNorm (z - c) + r ≤ R := by
  constructor
  · intro h
    obtain ⟨u, hu, hfar⟩ := exists_far_direction hd c z
    have key : ∀ t : ℝ, 0 ≤ t → t < r → PDE.vecEuclideanNorm (z - c) + t ≤ R := by
      intro t ht htr
      have hx : c + t • u ∈ eBall c r := by
        change PDE.vecEuclideanNorm (c + t • u - c) < r
        rwa [add_sub_cancel_left, PDE.vecEuclideanNorm_smul, hu, abs_of_nonneg ht, mul_one]
      have := h hx
      change PDE.vecEuclideanNorm (c + t • u - z) ≤ R at this
      rwa [hfar t ht, PDE.vecEuclideanNorm_sub_comm] at this
    by_contra! hlt
    have h0 := key 0 le_rfl hr
    obtain ⟨t, ht1, ht2⟩ := exists_between (show max 0 (R - PDE.vecEuclideanNorm (z - c)) < r
      from max_lt hr (by linarith only [hlt]))
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht1.le
    have htR : R - PDE.vecEuclideanNorm (z - c) < t := (le_max_right _ _).trans_lt ht1
    have := key t ht0 ht2
    linarith only [this, htR]
  · intro h x hx
    exact (rbg_closedEBall_subset_iff hd hr.le).2 h (le_of_lt hx : _ ≤ r)

private theorem isBounded_closedEBall (c : PDE.Vec d) (r : ℝ) :
    Bornology.IsBounded (closedEBall c r) := by
  refine (Metric.isBounded_closedBall (x := c) (r := r)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (PDE.norm_le_vecEuclideanNorm _).trans hx

/-- **The least ball of a random finite nonempty family of closed balls is measurable.** -/
theorem rbg_exists_measurable_meb (hd : 0 < d) {A : Ω → Set ℕ}
    (hA : ∀ i, Measurable fun ω => i ∈ A ω) (hfin : ∀ ω, (A ω).Finite)
    (hne : ∀ ω, (A ω).Nonempty) {c : ℕ → Ω → PDE.Vec d} {r : ℕ → Ω → ℝ}
    (hc : ∀ i, Measurable (c i)) (hr : ∀ i, Measurable (r i))
    (hr0 : ∀ ω, ∀ i ∈ A ω, 0 ≤ r i ω) :
    ∃ (z : Ω → PDE.Vec d) (R : Ω → ℝ), Measurable z ∧ Measurable R ∧
      ∀ ω, IsMinEnclosingBall (⋃ i ∈ A ω, closedEBall (c i ω) (r i ω)) (z ω, R ω) := by
  classical
  let E : Ω → Set (PDE.Vec d) := fun ω => ⋃ i ∈ A ω, closedEBall (c i ω) (r i ω)
  have hEne : ∀ ω, (E ω).Nonempty := by
    intro ω
    obtain ⟨i, hi⟩ := hne ω
    refine ⟨c i ω, mem_biUnion hi ?_⟩
    change PDE.vecEuclideanNorm (c i ω - c i ω) ≤ r i ω
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr0 ω i hi
  have hEb : ∀ ω, Bornology.IsBounded (E ω) := fun ω =>
    (Bornology.isBounded_biUnion (hfin ω)).2 fun i _ => isBounded_closedEBall _ _
  have huniq := fun ω => minEnclosingBall_existsUnique (E ω) (hEne ω) (hEb ω)
  choose q hq hqu using huniq
  have hfne : ∀ ω, (hfin ω).toFinset.Nonempty := fun ω => (hfin ω).toFinset_nonempty.2 (hne ω)
  let f : Ω → PDE.Vec d → ℝ := fun ω x => (hfin ω).toFinset.sup' (hfne ω)
    fun i => PDE.vecEuclideanNorm (x - c i ω) + r i ω
  have hfle : ∀ ω x s, f ω x ≤ s ↔ E ω ⊆ closedEBall x s := by
    intro ω x s
    simp only [f, E, Finset.sup'_le_iff, Set.Finite.mem_toFinset, iUnion_subset_iff]
    exact forall₂_congr fun i hi => (rbg_closedEBall_subset_iff hd (hr0 ω i hi)).symm
  have hfcont : ∀ ω, Continuous (f ω) := fun ω =>
    Continuous.finset_sup'_apply (hfne ω) fun i _ =>
      (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).add
        continuous_const
  have hmin : ∀ ω x, (q ω).2 ≤ f ω x := fun ω x =>
    (hq ω).2 x (f ω x) ((hfle ω x _).1 le_rfl)
  have hval : ∀ ω, f ω (q ω).1 = (q ω).2 := fun ω =>
    le_antisymm ((hfle ω _ _).2 (hq ω).1) (hmin ω _)
  have hunique : ∀ ω x, f ω x ≤ (q ω).2 → x = (q ω).1 := by
    intro ω x hx
    have hx' : IsMinEnclosingBall (E ω) (x, (q ω).2) :=
      ⟨(hfle ω x _).1 hx, (hq ω).2⟩
    exact congrArg Prod.fst (hqu ω _ hx')
  -- measurability of the values on the dense sequence
  have hfm : ∀ m, Measurable fun ω => f ω (denseSeq (PDE.Vec d) m) := by
    intro m
    let G : Finset ℕ → Ω → ℝ := fun F ω => if h : F.Nonempty then
      F.sup' h (fun i => PDE.vecEuclideanNorm (denseSeq (PDE.Vec d) m - c i ω) + r i ω) else 0
    have hG : ∀ F, Measurable (G F) := by
      intro F
      by_cases h : F.Nonempty
      · have he : G F = F.sup' h
            (fun i ω => PDE.vecEuclideanNorm (denseSeq (PDE.Vec d) m - c i ω) + r i ω) := by
          funext ω
          simp only [G, dite_eq_left h, Finset.sup'_apply]
        rw [he]
        refine Finset.measurable_sup' h fun i _ => ?_
        exact (PDE.continuous_vecEuclideanNorm.measurable.comp
          (measurable_const.sub (hc i))).add (hr i)
      · have he : G F = fun _ => 0 := by
          funext ω
          simp only [G, dite_eq_right h]
        rw [he]
        exact measurable_const
    have h := rbg_measurable_finset_cases hA hfin G hG
    have he : (fun ω => f ω (denseSeq (PDE.Vec d) m)) = fun ω => G (hfin ω).toFinset ω := by
      funext ω
      simp only [G, f, dite_eq_left (hfne ω)]
    rw [he]
    exact h
  have hbdd : ∀ ω, BddBelow (range fun m => f ω (denseSeq (PDE.Vec d) m)) := fun ω =>
    ⟨(q ω).2, by rintro _ ⟨m, rfl⟩; exact hmin ω _⟩
  have hnear : ∀ ω (ε : ℝ), 0 < ε → ∃ m, f ω (denseSeq (PDE.Vec d) m) < (q ω).2 + ε := by
    intro ω ε hε
    have ho : IsOpen {x | f ω x < (q ω).2 + ε} := isOpen_lt (hfcont ω) continuous_const
    have hn : {x | f ω x < (q ω).2 + ε}.Nonempty :=
      ⟨(q ω).1, by
        change f ω (q ω).1 < (q ω).2 + ε
        rw [hval ω]
        linarith only [hε]⟩
    exact (denseRange_denseSeq (PDE.Vec d)).exists_mem_open ho hn
  have hR : (fun ω => (q ω).2) = fun ω => ⨅ m, f ω (denseSeq (PDE.Vec d) m) := by
    funext ω
    refine le_antisymm (le_ciInf fun m => hmin ω _) ?_
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := hnear ω ε hε
    exact (ciInf_le (hbdd ω) m).trans_lt hm
  have hRm : Measurable fun ω => (q ω).2 := by
    rw [hR]
    exact Measurable.iInf hfm
  have hex : ∀ k : ℕ, ∀ ω, ∃ m, f ω (denseSeq (PDE.Vec d) m) < (q ω).2 + 1 / ((k : ℝ) + 1) :=
    fun k ω => hnear ω _ (by positivity)
  let N : ℕ → Ω → ℕ := fun k ω => Nat.find (hex k ω)
  have hN : ∀ k, Measurable (N k) := fun k =>
    measurable_find (hex k) fun m =>
      measurableSet_setOfPred.2 ((hfm m).lt (hRm.add_const _))
  let x : ℕ → Ω → PDE.Vec d := fun k ω => denseSeq (PDE.Vec d) (N k ω)
  have hx : ∀ k, Measurable (x k) := fun k =>
    (measurable_from_nat (f := denseSeq (PDE.Vec d))).comp (hN k)
  have hlim : ∀ ω, Tendsto (fun k => x k ω) atTop (𝓝 (q ω).1) := by
    intro ω
    have hxlt : ∀ k : ℕ, f ω (x k ω) < (q ω).2 + 1 / ((k : ℝ) + 1) := fun k =>
      Nat.find_spec (hex k ω)
    have hflim : Tendsto (fun k => f ω (x k ω)) atTop (𝓝 (q ω).2) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (g := fun _ => (q ω).2) (h := fun k : ℕ => (q ω).2 + 1 / ((k : ℝ) + 1)) ?_
        (fun k => hmin ω _) fun k => (hxlt k).le
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨i, hi⟩ := hne ω
    have hmem : ∀ k, x k ω ∈ Metric.closedBall (c i ω) ((q ω).2 + 1) := by
      intro k
      have h1 : PDE.vecEuclideanNorm (x k ω - c i ω) + r i ω ≤ f ω (x k ω) :=
        Finset.le_sup' (fun j => PDE.vecEuclideanNorm (x k ω - c j ω) + r j ω)
          ((hfin ω).mem_toFinset.2 hi)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith only [this]
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (PDE.norm_le_vecEuclideanNorm _).trans (by
        linarith only [h1, h2, hxlt k, hr0 ω i hi])
    refine (isCompact_closedBall (c i ω) ((q ω).2 + 1)).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall hmem) fun y _ hy => ?_
    have h1 : MapClusterPt (f ω y) atTop (f ω ∘ fun k => x k ω) :=
      hy.continuousAt_comp (hfcont ω).continuousAt
    have h2 : ClusterPt (f ω y) (𝓝 (q ω).2) := ClusterPt.mono h1 hflim
    exact hunique ω y (eq_of_nhds_neBot h2).le
  have hzm : Measurable fun ω => (q ω).1 :=
    measurable_of_tendsto_metrizable hx (tendsto_pi_nhds.2 hlim)
  exact ⟨fun ω => (q ω).1, fun ω => (q ω).2, hzm, hRm, hq⟩

end IsotropicDrift.Proofs.RecordsBorelGroups

end
