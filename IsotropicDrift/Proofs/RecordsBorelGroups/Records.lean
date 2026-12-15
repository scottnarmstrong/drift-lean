/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.StageData
import IsotropicDrift.Proofs.RecordsBorelGroups.FailureSites
import IsotropicDrift.Proofs.RecordsBorelGroups.EnclosingBall
import IsotropicDrift.Proofs.Fill.SamplingComponents
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The records of the dates up to `n` are listed (Section 13)

A raw cluster of date `h` is the union of the balls `B_{b_h}` over a connected component of the
failure sites; it is a record if the component is finite and the cluster has diameter at most
`A_h`.  The records of all dates `h ≤ n` form a listed random family, with measurable clusters
and least balls.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A listing of the records of the dates `h ≤ n` of a random history. -/
structure RbgRecords (c : Ω → RepairCtx d) (n : ℕ) where
  /-- The indices of the records present. -/
  S : Ω → Set ℕ
  /-- The records. -/
  q : ℕ → Ω → Record d
  /-- The date of the `j`-th record (deterministic). -/
  date : ℕ → ℕ
  /-- The centre of the least ball of the raw cluster. -/
  y : ℕ → Ω → PDE.Vec d
  /-- The radius of the least ball of the raw cluster. -/
  rad : ℕ → Ω → ℝ
  /-- The raw cluster. -/
  cl : ℕ → Ω → Set (PDE.Vec d)
  hS : ∀ j, Measurable fun ω => j ∈ S ω
  hsites : ∀ (j : ℕ) (B : Set (PDE.Vec d)), MeasurableSet B →
    Measurable fun ω => ((q j ω).sites : Set (PDE.Vec d)) ∩ B |>.encard
  hy : ∀ j, Measurable (y j)
  hrad : ∀ j, Measurable (rad j)
  hcl : ∀ j, RbgOpen (cl j)
  date_le : ∀ ω, ∀ j ∈ S ω, date j ≤ n
  q_date : ∀ ω j, (q j ω).date = date j
  injOn : ∀ ω, InjOn (fun j => q j ω) (S ω)
  image : ∀ ω, ∀ h ≤ n,
    (c ω).recordsOfDate h = (fun j => q j ω) '' {j | j ∈ S ω ∧ date j = h}
  cluster_eq : ∀ ω, ∀ j ∈ S ω, (c ω).cluster (q j ω) = cl j ω
  least : ∀ ω, ∀ j ∈ S ω, ∀ (z : PDE.Vec d) (s : ℝ),
    (c ω).IsLeastBallOf (q j ω) z s ↔ z = y j ω ∧ s = rad j ω
  rad_pos : ∀ ω, ∀ j ∈ S ω, 0 < rad j ω

private theorem minBall_congr {E F : Set (PDE.Vec d)}
    (h : ∀ (z : PDE.Vec d) (s : ℝ), E ⊆ closedEBall z s ↔ F ⊆ closedEBall z s)
    (q : PDE.Vec d × ℝ) : IsMinEnclosingBall E q ↔ IsMinEnclosingBall F q := by
  unfold IsMinEnclosingBall
  rw [h q.1 q.2]
  exact and_congr_right fun _ => forall₂_congr fun z s => by rw [h z s]

/-- Reachability between sites of `S` closer than `t`. -/
private def siteReach (ℓ : ℕ → PDE.Vec d) (S : Set ℕ) (t : ℝ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen fun a b => a ∈ S ∧ b ∈ S ∧ PDE.vecEuclideanNorm (ℓ a - ℓ b) < t

private theorem siteReach_mem {ℓ : ℕ → PDE.Vec d} {S : Set ℕ} {t : ℝ} {i k : ℕ}
    (hi : i ∈ S) (h : siteReach ℓ S t i k) : k ∈ S := by
  induction h with
  | refl => exact hi
  | tail _ h _ => exact h.2.1

private theorem siteReach_symm {ℓ : ℕ → PDE.Vec d} {S : Set ℕ} {t : ℝ} {i k : ℕ}
    (h : siteReach ℓ S t i k) : siteReach ℓ S t k i := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    refine Relation.ReflTransGen.head ⟨h.2.1, h.1, ?_⟩ ih
    rw [PDE.vecEuclideanNorm_sub_comm]
    exact h.2.2

/-- Reachability of points is the image of reachability of indices. -/
private theorem pointReach_eq {ℓ : ℕ → PDE.Vec d} {S : Set ℕ} {F : Set (PDE.Vec d)}
    (hF : ℓ '' S = F) {t : ℝ} {i : ℕ} (hi : i ∈ S) :
    {x | Relation.ReflTransGen
      (fun a a' => a ∈ F ∧ a' ∈ F ∧ PDE.vecEuclideanNorm (a - a') < t) (ℓ i) x} =
      ℓ '' {k | siteReach ℓ S t i k} := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · change Relation.ReflTransGen _ (ℓ i) x at hx
    induction hx with
    | refl => exact ⟨i, .refl, rfl⟩
    | @tail a b _ h ih =>
      obtain ⟨k, hk, rfl⟩ := ih
      obtain ⟨-, hb, hd⟩ := h
      rw [← hF] at hb
      obtain ⟨l, hl, rfl⟩ := hb
      exact ⟨l, Relation.ReflTransGen.tail hk ⟨siteReach_mem hi hk, hl, hd⟩, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    change siteReach ℓ S t i k at hk
    change Relation.ReflTransGen _ (ℓ i) (ℓ k)
    induction hk with
    | refl => exact .refl
    | tail _ h ih =>
      exact Relation.ReflTransGen.tail ih ⟨hF ▸ ⟨_, h.1, rfl⟩, hF ▸ ⟨_, h.2.1, rfl⟩, h.2.2⟩

open scoped Classical in
/-- **The records of the dates `h ≤ n` are listed.** -/
theorem rbg_exists_records (hd : 3 ≤ d) {p : ConstructionParams d} {c : Ω → RepairCtx d}
    {n : ℕ} (H : RbgData p c n) : Nonempty (RbgRecords c n) := by
  have hd0 : 0 < d := by omega
  have hsites : ∀ h, ∃ (ℓ : ℕ → Ω → PDE.Vec d) (T : Ω → Set ℕ), (∀ i, Measurable (ℓ i)) ∧
      (∀ i, Measurable fun ω => i ∈ T ω) ∧ (∀ ω, InjOn (fun i => ℓ i ω) (T ω)) ∧
      (h ≤ n → ∀ ω, (fun i => ℓ i ω) '' T ω = (c ω).failureSites h) := by
    intro h
    by_cases hh : h ≤ n
    · obtain ⟨ℓ, T, h1, h2, h3, h4⟩ := rbg_listed_failureSites H hh
      exact ⟨ℓ, T, h1, h2, h3, fun _ => h4⟩
    · exact ⟨fun _ _ => 0, fun _ => ∅, fun _ => measurable_const, fun _ => measurable_const,
        fun _ => injOn_empty _, fun h => absurd h hh⟩
  choose ℓ T hℓ hT hinj himg using hsites
  let b : ℕ → ℝ := fun h => 66 * Real.sqrt d * p.S.r h
  have hb : ∀ h, 0 < b h := by
    intro h
    have h1 : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd0)
    exact mul_pos (mul_pos (by norm_num) h1) (hierarchy_radius_pos p.S h)
  have hbR : ∀ ω h, (c ω).bRad h = b h := by
    intro ω h
    exact congrArg (fun p : ConstructionParams d => 66 * Real.sqrt d * p.S.r h) (H.par ω)
  let A : ℕ → ℝ := fun h => 262 * Real.sqrt d * (p.S.capN (h + 8) : ℝ) * p.S.r h
  have hA : ∀ ω h, (c ω).aRad h = A h := by
    intro ω h
    exact congrArg (fun p : ConstructionParams d =>
      262 * Real.sqrt d * (p.S.capN (h + 8) : ℝ) * p.S.r h) (H.par ω)
  let comp : ℕ → ℕ → Ω → Set ℕ := fun h i ω =>
    {k | siteReach (fun a => ℓ h a ω) (T h ω) (2 * b h) i k}
  have hcomp : ∀ h i k, Measurable fun ω => k ∈ comp h i ω := by
    intro h i k
    refine measurableSet_setOfPred.1 (measurableSet_fill_reachable
      (fun ω a a' => a ∈ T h ω ∧ a' ∈ T h ω ∧
        PDE.vecEuclideanNorm (ℓ h a ω - ℓ h a' ω) < 2 * b h)
      (fun a a' => measurableSet_setOfPred.2 ?_) i k)
    exact (hT h a).and ((hT h a').and
      ((rbg_measurable_norm_sub (hℓ h a) (hℓ h a')).lt measurable_const))
  let cl : ℕ → ℕ → Ω → Set (PDE.Vec d) := fun h i ω =>
    ⋃ k ∈ comp h i ω, eBall (ℓ h k ω) (b h)
  have hcl : ∀ h i, RbgOpen (cl h i) := fun h i =>
    rbgOpen_biUnion (hcomp h i) fun k => rbgOpen_eBall (hℓ h k) measurable_const
  let good : ℕ → ℕ → Ω → Prop := fun h i ω => h ≤ n ∧ i ∈ T h ω ∧ (comp h i ω).Finite ∧
    (∀ k, k < i → ¬ k ∈ comp h i ω) ∧
    ∀ z ∈ cl h i ω, ∀ z' ∈ cl h i ω, PDE.vecEuclideanNorm (z - z') ≤ A h
  have hgood : ∀ h i, Measurable (good h i) := fun h i =>
    measurable_const.and ((hT h i).and ((rbg_measurable_finite (hcomp h i)).and
      ((Measurable.forall fun k => measurable_const.imp (hcomp h i k).not).and
        (rbg_measurable_forall_dist_le (hcl h i) measurable_const))))
  -- the least balls
  let K : ℕ → ℕ → Ω → Set ℕ := fun h i ω =>
    {k | (good h i ω ∧ k ∈ comp h i ω) ∨ (¬ good h i ω ∧ k = i)}
  have hKm : ∀ h i k, Measurable fun ω => k ∈ K h i ω := fun h i k =>
    ((hgood h i).and (hcomp h i k)).or ((hgood h i).not.and measurable_const)
  have hKgood : ∀ h i ω, good h i ω → K h i ω = comp h i ω := by
    intro h i ω hg
    ext k
    exact ⟨fun hk => hk.elim (fun h => h.2) (fun h' => absurd hg h'.1),
      fun hk => Or.inl ⟨hg, hk⟩⟩
  have hKfin : ∀ h i ω, (K h i ω).Finite := by
    intro h i ω
    by_cases hg : good h i ω
    · rw [hKgood h i ω hg]
      exact hg.2.2.1
    · refine (finite_singleton i).subset fun k hk => ?_
      exact hk.elim (fun h' => absurd h'.1 hg) fun h' => h'.2
  have hKne : ∀ h i ω, (K h i ω).Nonempty := by
    intro h i ω
    refine ⟨i, ?_⟩
    by_cases hg : good h i ω
    · exact Or.inl ⟨hg, Relation.ReflTransGen.refl⟩
    · exact Or.inr ⟨hg, rfl⟩
  have hmeb : ∀ h i, ∃ (z : Ω → PDE.Vec d) (R : Ω → ℝ), Measurable z ∧ Measurable R ∧
      ∀ ω, IsMinEnclosingBall (⋃ k ∈ K h i ω, closedEBall (ℓ h k ω) (b h))
        (z ω, R ω) := fun h i =>
    rbg_exists_measurable_meb hd0 (hKm h i) (hKfin h i) (hKne h i) (hℓ h)
      (r := fun _ _ => b h) (fun _ => measurable_const) fun _ _ _ => (hb h).le
  choose z R hz hR hzR using hmeb
  let rec_ : ℕ → ℕ → Ω → Record d := fun h i ω =>
    ⟨h, if hf : (comp h i ω).Finite then hf.toFinset.image fun k => ℓ h k ω else ∅⟩
  have hsitesCoe : ∀ h i ω, good h i ω →
      ((rec_ h i ω).sites : Set (PDE.Vec d)) = (fun k => ℓ h k ω) '' comp h i ω := by
    intro h i ω hg
    simp only [rec_, dite_eq_left hg.2.2.1, Finset.coe_image, Finite.coe_toFinset]
  have hclEq : ∀ h i ω, good h i ω → (c ω).cluster (rec_ h i ω) = cl h i ω := by
    intro h i ω hg
    change (⋃ x ∈ (rec_ h i ω).sites, eBall x ((c ω).bRad h)) = cl h i ω
    rw [hbR]
    ext x
    simp only [mem_iUnion, exists_prop, cl]
    constructor
    · rintro ⟨s, hs, hx⟩
      rw [← Finset.mem_coe, hsitesCoe h i ω hg] at hs
      obtain ⟨k, hk, rfl⟩ := hs
      exact ⟨k, hk, hx⟩
    · rintro ⟨k, hk, hx⟩
      refine ⟨ℓ h k ω, ?_, hx⟩
      rw [← Finset.mem_coe, hsitesCoe h i ω hg]
      exact ⟨k, hk, rfl⟩
  have hsitesm : ∀ h i (B : Set (PDE.Vec d)), MeasurableSet B →
      Measurable fun ω => (((rec_ h i ω).sites : Set (PDE.Vec d)) ∩ B).encard := by
    intro h i B hB
    let J : Ω → Set ℕ := fun ω =>
      {k | (comp h i ω).Finite ∧ k ∈ comp h i ω ∧ ℓ h k ω ∈ B}
    have hJ : ∀ k, Measurable fun ω => k ∈ J ω := fun k =>
      (rbg_measurable_finite (hcomp h i)).and ((hcomp h i k).and
        (measurableSet_setOfPred.1 (hℓ h k hB)))
    have hfirst := rbg_measurable_first (g := fun ω k => ℓ h k ω) hJ
      fun a b => (hℓ h a).eq (hℓ h b)
    have he : (fun ω => (((rec_ h i ω).sites : Set (PDE.Vec d)) ∩ B).encard) =
        fun ω => (rbgFirst (fun k => ℓ h k ω) (J ω)).encard := by
      funext ω
      have h1 : ((rec_ h i ω).sites : Set (PDE.Vec d)) ∩ B = (fun k => ℓ h k ω) '' J ω := by
        by_cases hf : (comp h i ω).Finite
        · have h2 : ((rec_ h i ω).sites : Set (PDE.Vec d)) =
              (fun k => ℓ h k ω) '' comp h i ω := by
            simp only [rec_, dite_eq_left hf, Finset.coe_image, Finite.coe_toFinset]
          rw [h2]
          ext x
          constructor
          · rintro ⟨⟨k, hk, rfl⟩, hx⟩
            exact ⟨k, ⟨hf, hk, hx⟩, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            exact ⟨⟨k, hk.2.1, rfl⟩, hk.2.2⟩
        · have h2 : ((rec_ h i ω).sites : Set (PDE.Vec d)) = ∅ := by
            simp only [rec_, dite_eq_right hf, Finset.coe_empty]
          have h3 : J ω = ∅ := eq_empty_iff_forall_notMem.2 fun k hk => hf hk.1
          rw [h2, h3, empty_inter, image_empty]
      rw [h1, ← rbgFirst_image, (rbgFirst_injOn _ _).encard_image]
    rw [he]
    exact rbg_measurable_encard hfirst
  have hcompSub : ∀ h i ω, i ∈ T h ω → comp h i ω ⊆ T h ω := fun h i ω hi k hk =>
    siteReach_mem hi hk
  have hleast : ∀ h i ω, good h i ω → ∀ (w : PDE.Vec d) (s : ℝ),
      (c ω).IsLeastBallOf (rec_ h i ω) w s ↔ w = z h i ω ∧ s = R h i ω := by
    intro h i ω hg w s
    have hcongr : ∀ (q : PDE.Vec d × ℝ), IsMinEnclosingBall (cl h i ω) q ↔
        IsMinEnclosingBall (⋃ k ∈ K h i ω, closedEBall (ℓ h k ω) (b h)) q := by
      refine minBall_congr fun w s => ?_
      rw [hKgood h i ω hg]
      simp only [cl, iUnion_subset_iff]
      exact forall₂_congr fun k _ => by
        rw [rbg_eBall_subset_closedEBall_iff hd0 (hb h),
          rbg_closedEBall_subset_iff hd0 (hb h).le]
    have hq : IsMinEnclosingBall (cl h i ω) (z h i ω, R h i ω) := (hcongr _).2 (hzR h i ω)
    unfold RepairCtx.IsLeastBallOf
    rw [hclEq h i ω hg]
    refine ⟨fun hw => ?_, fun ⟨hw, hs⟩ => hw ▸ hs ▸ hq⟩
    have hne : (cl h i ω).Nonempty := by
      refine ⟨ℓ h i ω, mem_biUnion (x := i) Relation.ReflTransGen.refl ?_⟩
      change PDE.vecEuclideanNorm (ℓ h i ω - ℓ h i ω) < b h
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hb h
    have hbd : Bornology.IsBounded (cl h i ω) := by
      refine (Bornology.isBounded_biUnion hg.2.2.1).2 fun k _ => ?_
      refine (Metric.isBounded_closedBall (x := ℓ h k ω) (r := b h)).subset fun x hx => ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (PDE.norm_le_vecEuclideanNorm _).trans (le_of_lt hx)
    have := (minEnclosingBall_existsUnique _ hne hbd).unique hw hq
    exact Prod.mk.inj this
  have hrec : ∀ h ≤ n, ∀ ω, (c ω).recordsOfDate h =
      (fun i => rec_ h i ω) '' {i | good h i ω} := by
    intro h hh ω
    refine Subset.antisymm (fun q hq => ?_) ?_
    · obtain ⟨hqd, ⟨x₀, hx₀, hS⟩, hdiam⟩ := hq
      rw [hqd, ← himg h hh ω] at hx₀
      obtain ⟨i₀, hi₀, rfl⟩ := hx₀
      rw [hqd, hbR, pointReach_eq (himg h hh ω) hi₀] at hS
      change (q.sites : Set (PDE.Vec d)) = (fun k => ℓ h k ω) '' comp h i₀ ω at hS
      have hfin : (comp h i₀ ω).Finite :=
        Set.Finite.of_finite_image (hS ▸ q.sites.finite_toSet)
          ((hinj h ω).mono (hcompSub h i₀ ω hi₀))
      have hex : ∃ k, k ∈ comp h i₀ ω := ⟨i₀, Relation.ReflTransGen.refl⟩
      set i := Nat.find hex with hidef
      have hic : i ∈ comp h i₀ ω := Nat.find_spec hex
      have hiT : i ∈ T h ω := hcompSub h i₀ ω hi₀ hic
      have hCeq : comp h i ω = comp h i₀ ω := by
        ext k
        exact ⟨fun hk => Relation.ReflTransGen.trans hic hk,
          fun hk => Relation.ReflTransGen.trans (siteReach_symm hic) hk⟩
      have hsites' : (q.sites : Set (PDE.Vec d)) = (fun k => ℓ h k ω) '' comp h i ω := by
        rw [hCeq, hS]
      have hqc : (c ω).cluster q = cl h i ω := by
        change (⋃ x ∈ q.sites, eBall x ((c ω).bRad q.date)) = _
        rw [hqd, hbR]
        ext x
        simp only [mem_iUnion, exists_prop, cl]
        constructor
        · rintro ⟨s, hs, hx⟩
          rw [← Finset.mem_coe, hsites'] at hs
          obtain ⟨k, hk, rfl⟩ := hs
          exact ⟨k, hk, hx⟩
        · rintro ⟨k, hk, hx⟩
          refine ⟨ℓ h k ω, ?_, hx⟩
          rw [← Finset.mem_coe, hsites']
          exact ⟨k, hk, rfl⟩
      have hg : good h i ω := by
        refine ⟨hh, hiT, hCeq ▸ hfin, fun k hk hkc => ?_, ?_⟩
        · rw [hCeq] at hkc
          exact Nat.find_min hex hk hkc
        · rw [← hqc, ← hA ω h, ← hqd]
          exact hdiam
      refine ⟨i, hg, ?_⟩
      have hsq : (rec_ h i ω).sites = q.sites := by
        refine Finset.coe_injective ?_
        rw [hsitesCoe h i ω hg, hsites']
      change rec_ h i ω = q
      obtain ⟨qd, qs⟩ := q
      change qd = h at hqd
      change (rec_ h i ω).sites = qs at hsq
      rw [hqd, ← hsq]
    · rintro _ ⟨i, hg, rfl⟩
      refine ⟨rfl, ⟨ℓ h i ω, ?_, ?_⟩, ?_⟩
      · change ℓ h i ω ∈ (c ω).failureSites h
        rw [← himg h hh ω]
        exact ⟨i, hg.2.1, rfl⟩
      · change ((rec_ h i ω).sites : Set (PDE.Vec d)) = _
        rw [hsitesCoe h i ω hg]
        have := pointReach_eq (t := 2 * (c ω).bRad h) (himg h hh ω) hg.2.1
        change _ = {x | Relation.ReflTransGen (fun a a' => a ∈ (c ω).failureSites h ∧
          a' ∈ (c ω).failureSites h ∧
          PDE.vecEuclideanNorm (a - a') < 2 * (c ω).bRad h) (ℓ h i ω) x}
        rw [this, hbR]
      · change ∀ y ∈ (c ω).cluster (rec_ h i ω), ∀ y' ∈ (c ω).cluster (rec_ h i ω),
          PDE.vecEuclideanNorm (y - y') ≤ (c ω).aRad h
        rw [hclEq h i ω hg, hA]
        exact hg.2.2.2.2
  refine ⟨{
    S := fun ω => {j | good j.unpair.1 j.unpair.2 ω}
    q := fun j => rec_ j.unpair.1 j.unpair.2
    date := fun j => j.unpair.1
    y := fun j => z j.unpair.1 j.unpair.2
    rad := fun j => R j.unpair.1 j.unpair.2
    cl := fun j => cl j.unpair.1 j.unpair.2
    hS := fun j => hgood _ _
    hy := fun j => hz _ _
    hrad := fun j => hR _ _
    hcl := fun j => hcl _ _
    date_le := fun ω j hj => hj.1
    q_date := fun ω j => rfl
    hsites := fun j B hB => hsitesm _ _ B hB
    injOn := ?_
    image := ?_
    cluster_eq := fun ω j hj => hclEq _ _ ω hj
    least := fun ω j hj => hleast _ _ ω hj
    rad_pos := ?_ }⟩
  · intro ω j hj j' hj' he
    change rec_ j.unpair.1 j.unpair.2 ω = rec_ j'.unpair.1 j'.unpair.2 ω at he
    have hdate : j.unpair.1 = j'.unpair.1 := congrArg Record.date he
    have hsit : (rec_ j.unpair.1 j.unpair.2 ω).sites =
        (rec_ j'.unpair.1 j'.unpair.2 ω).sites := congrArg Record.sites he
    have h1 := congrArg (fun s : Finset (PDE.Vec d) => (s : Set (PDE.Vec d))) hsit
    change good j.unpair.1 j.unpair.2 ω at hj
    change good j'.unpair.1 j'.unpair.2 ω at hj'
    rw [hsitesCoe _ _ ω hj, hsitesCoe _ _ ω hj'] at h1
    have key : ∀ h h' i i', h = h' → good h i ω → good h' i' ω →
        (fun k => ℓ h k ω) '' comp h i ω = (fun k => ℓ h' k ω) '' comp h' i' ω → i = i' := by
      rintro h _ i i' rfl hg hg' himeq
      have hC : comp h i ω = comp h i' ω :=
        ((hinj h ω).image_eq_image_iff (hcompSub h i ω hg.2.1)
          (hcompSub h i' ω hg'.2.1)).1 himeq
      have h2 : i ∈ comp h i' ω := hC ▸ Relation.ReflTransGen.refl
      have h3 : i' ∈ comp h i ω := hC.symm ▸ Relation.ReflTransGen.refl
      exact le_antisymm (le_of_not_gt fun hlt => hg.2.2.2.1 i' hlt h3)
        (le_of_not_gt fun hlt => hg'.2.2.2.1 i hlt h2)
    have h2 := key _ _ _ _ hdate hj hj' h1
    rw [← Nat.pair_unpair j, ← Nat.pair_unpair j', hdate, h2]
  · intro ω h hh
    rw [hrec h hh ω]
    ext q
    constructor
    · rintro ⟨i, hg, rfl⟩
      refine ⟨Nat.pair h i, ⟨?_, ?_⟩, ?_⟩
      · change good (Nat.pair h i).unpair.1 (Nat.pair h i).unpair.2 ω
        rw [Nat.unpair_pair]
        exact hg
      · exact congrArg Prod.fst (Nat.unpair_pair h i)
      · change rec_ (Nat.pair h i).unpair.1 (Nat.pair h i).unpair.2 ω = rec_ h i ω
        rw [Nat.unpair_pair]
    · rintro ⟨j, ⟨hj, rfl⟩, rfl⟩
      exact ⟨j.unpair.2, hj, rfl⟩
  · intro ω j hj
    have hmem : j.unpair.2 ∈ K j.unpair.1 j.unpair.2 ω := Or.inl ⟨hj, Relation.ReflTransGen.refl⟩
    have h1 := (subset_biUnion_of_mem (u := fun k => closedEBall (ℓ j.unpair.1 k ω)
      (b j.unpair.1)) hmem).trans (hzR j.unpair.1 j.unpair.2 ω).1
    have h2 := (rbg_closedEBall_subset_iff hd0 (hb _).le).1 h1
    change 0 < R j.unpair.1 j.unpair.2 ω
    have h3 := PDE.vecEuclideanNorm_nonneg
      (z j.unpair.1 j.unpair.2 ω - ℓ j.unpair.1 j.unpair.2 ω)
    linarith only [h2, h3, hb j.unpair.1]

end IsotropicDrift.Proofs.RecordsBorelGroups

end
