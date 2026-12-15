/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Proofs.Probability.ContactRecords
import IsotropicDrift.Proofs.Probability.GoodTails
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import Mathlib.Algebra.Order.Round

/-! # Lattice witnesses of contact at the five ancestry dates (Section 11, Section 14) -/

public section

open Set PDE
open scoped BigOperators

namespace IsotropicDrift.Construction

open Foundations.PoincareForms
variable {d : ℕ}

private theorem distance_to_rounded (x : Vec d) :
    dist (latticePoint (fun i => round (x i))) x ≤ 1 / 2 := by
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
  intro i
  rw [dist_comm, Real.dist_eq]
  exact abs_sub_round (x i)

private theorem dist_le_norm_sub (x y : Vec d) : dist x y ≤ vecEuclideanNorm (x - y) := by
  rw [dist_eq_norm]
  exact norm_le_vecEuclideanNorm _

private theorem scale_three_le (p : ConstructionParams d) (h : ℕ) : 3 ≤ p.S.r h := by
  unfold ScaleParameters.r
  calc
    (3 : ℝ) = 3 ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (p.S.one_le_mBase.trans (scale_base_le_m p h))

private theorem witness_of_failureSite {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {ω : Realization d} {h : ℕ} {x : Vec d}
    (hHole : ∀ D ∈ holeSet (run.state h ω).labels,
      D.rootRadius ≤ p.S.r h / 4 ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hx : x ∈ (RepairCtx.ofRun p (good p kit run) run ω).failureSites h) :
    ∃ w : Fin d → ℤ, dist (latticePoint w) x ≤ 1 / 2 ∧ failure p run h (good p kit run h) w ω := by
  rcases hx with ⟨w, rfl, hw⟩ | ⟨D, hD, rfl, _, y, hy, hf⟩
  · exact ⟨w, by rw [dist_self]; norm_num, Or.inl hw⟩
  · let w : Fin d → ℤ := fun i => round (D.rootCenter i)
    have hw : dist (latticePoint w) D.rootCenter ≤ 1 / 2 := distance_to_rounded D.rootCenter
    have hD' := hHole D hD
    have hy' : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius := hD'.2 hy
    refine ⟨w, hw, Or.inr ⟨y, ?_, hf⟩⟩
    rw [cube_eq_metric_ball _ (by have := hierarchy_radius_pos p.S h; positivity), Metric.mem_ball]
    have hdist := dist_triangle y D.rootCenter (latticePoint w)
    rw [dist_comm D.rootCenter (latticePoint w)] at hdist
    linarith only [hdist, dist_le_norm_sub y D.rootCenter, hw, hy', hD'.1, scale_three_le p h]

private theorem raw_sites_separated {c : RepairCtx d} {h : ℕ} {S T : Set (Vec d)}
    (hS : c.IsRawSites h S) (hT : c.IsRawSites h T) (hne : S ≠ T)
    {x y : Vec d} (hx : x ∈ S) (hy : y ∈ T) :
    2 * c.bRad h ≤ vecEuclideanNorm (x - y) := by
  let R (a b : Vec d) := a ∈ c.failureSites h ∧ b ∈ c.failureSites h ∧
    vecEuclideanNorm (a - b) < 2 * c.bRad h
  have hsym : ∀ ⦃a b⦄, R a b → R b a := by
    intro a b hab
    exact ⟨hab.2.1, hab.1, by rw [vecEuclideanNorm_sub_comm]; exact hab.2.2⟩
  have hrev {a b} (hab : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.head (hsym hbc)
  have hsite {a b} (ha : a ∈ c.failureSites h) (hab : Relation.ReflTransGen R a b) :
      b ∈ c.failureSites h := by
    rcases hab.cases_tail with he | ⟨_, _, hr⟩
    · exact he ▸ ha
    · exact hr.2.1
  obtain ⟨a, ha, rfl⟩ := hS
  obtain ⟨b, hb, rfl⟩ := hT
  change Relation.ReflTransGen R a x at hx
  change Relation.ReflTransGen R b y at hy
  by_contra! hxy
  have hab := (hx.tail (show R x y from ⟨hsite ha hx, hsite hb hy, hxy⟩)).trans (hrev hy)
  apply hne
  ext z
  exact ⟨fun hz => (hrev hab).trans hz, fun hz => hab.trans hz⟩

private theorem record_witness_separation {c : RepairCtx d} {q q' : Record d}
    (hd : 0 < d) (hq : c.IsRecord q) (hq' : c.IsRecord q') (hne : q ≠ q') (hSame : q.date = q'.date)
    {x y : Vec d} (hx : x ∈ q.sites) (hy : y ∈ q'.sites) {w v : Fin d → ℤ}
    (hw : dist (latticePoint w) x ≤ 1 / 2) (hv : dist (latticePoint v) y ≤ 1 / 2) :
    64 * c.p.S.r q.date ≤ dist (latticePoint w) (latticePoint v) := by
  have hsites : (q.sites : Set (Vec d)) ≠ q'.sites := by
    intro he
    have he' : q.sites = q'.sites := Finset.coe_injective he
    exact hne (by cases q; cases q'; congr)
  have hq'' : c.IsRawSites q.date (q'.sites : Set (Vec d)) := hSame ▸ hq'.1
  have hsep := raw_sites_separated hq.1 hq'' hsites hx hy
  have hdist : 132 * c.p.S.r q.date ≤ dist x y := by
    have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    apply le_of_mul_le_mul_left _ hs
    have h := vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - y)
    rw [← dist_eq_norm] at h
    calc
      _ = 2 * c.bRad q.date := by unfold RepairCtx.bRad; ring
      _ ≤ _ := hsep.trans h
  have htri := dist_triangle x (latticePoint w) y
  have htri' := dist_triangle (latticePoint w) (latticePoint v) y
  rw [dist_comm x (latticePoint w)] at htri
  linarith only [hdist, htri, htri', hw, hv, scale_three_le c.p q.date]

private theorem witness_in_contact_window {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {n : ℕ} {ω : Realization d} {z : Fin d → ℤ} {γ : GroupBall d} {q : Record d}
    (hγ : γ ∈ contactGroups p kit run (n + 1) z ω) (hR : γ.radius ≤ p.S.r (n + 1))
    (hq : (RepairCtx.ofRun p (good p kit run) run ω).cluster q ⊆ closedEBall γ.center γ.radius)
    {x : Vec d} (hx : x ∈ q.sites) (hd : 0 < d) {w : Fin d → ℤ}
    (hw : dist (latticePoint w) x ≤ 1 / 2) :
    latticePoint w ∈ cube (latticePoint z) (61 * p.S.r (n + 1)) := by
  let c := RepairCtx.ofRun p (good p kit run) run ω
  have hb : 0 < c.bRad q.date := by
    have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    change 0 < 66 * Real.sqrt (d : ℝ) * p.S.r q.date
    exact mul_pos (mul_pos (by norm_num) hs) (hierarchy_radius_pos p.S _)
  have hx' : x ∈ c.cluster q := mem_iUnion₂.mpr
    ⟨x, hx, by change vecEuclideanNorm (x - x) < c.bRad q.date
               rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]⟩
  obtain ⟨y, hy, hyγ⟩ := hγ.2
  have hdy : dist y (latticePoint z) ≤ 1 / 2 := by
    rw [Foundations.ConstitutiveCore.closure_cube_eq_pi _ one_pos] at hy
    apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro i
    rw [Real.dist_eq, abs_le]
    have h := hy i (mem_univ i)
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hyγ' : dist γ.center y < 2 * γ.radius := by
    rw [dist_comm]
    exact (dist_le_norm_sub y γ.center).trans_lt hyγ
  have hxγ : dist x γ.center ≤ γ.radius := (dist_le_norm_sub x γ.center).trans (hq hx')
  rw [cube_eq_metric_ball _ (by have := hierarchy_radius_pos p.S (n + 1); positivity), Metric.mem_ball]
  linarith only [dist_triangle (latticePoint w) x (latticePoint z),
    dist_triangle x γ.center (latticePoint z), dist_triangle γ.center y (latticePoint z),
    hw, hxγ, hyγ', hdy, hR, scale_three_le p (n + 1)]

/-- The witness sets at the five ancestry dates. Their cardinalities pay for every core, and
the first date has a witness because an admitted group contains a qualifying candidate. -/
theorem contactGroup_witness_sets {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {n : ℕ} {ω : Realization d} {z : Fin d → ℤ} {γ : GroupBall d}
    (hd : 0 < d) (hn : 8 ≤ n)
    (hγ : γ ∈ contactGroups p kit run (n + 1) z ω)
    (hH : IsAdmissibleHierarchy p.S n (run.state n ω).labels)
    (hHoles : ∀ h ≤ n, ∀ D ∈ holeSet (run.state h ω).labels,
      D.rootRadius ≤ p.S.r h / 4 ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hR : γ.radius ≤ p.S.r (n + 1))
    (hCl : ∀ q ∈ groupRecords γ, (RepairCtx.ofRun p (good p kit run) run ω).cluster q ⊆
      closedEBall γ.center γ.radius)
    (A : Finset (Fin d → ℤ))
    (hA : ∀ w : Fin d → ℤ, latticePoint w ∈ cube (latticePoint z) (61 * p.S.r (n + 1)) → w ∈ A) :
    ∃ W : Fin 5 → Finset (Fin d → ℤ), (groupCores γ).ncard ≤ ∑ i, (W i).card ∧
      1 ≤ (W 0).card ∧ ∀ i : Fin 5,
      let h := n + 1 - 9 + (i : ℕ)
      W i ⊆ A ∧
      (∀ w ∈ W i, ∀ v ∈ W i, w ≠ v → 64 * p.S.r h ≤ dist (latticePoint w) (latticePoint v)) ∧
      ∀ w ∈ W i, failure p run h (good p kit run h) w ω := by
  classical
  let c := RepairCtx.ofRun p (good p kit run) run ω
  let b := n + 1 - 9
  have ha : γ ∈ c.admitted n := by simpa only [Nat.succ_sub_one] using hγ.1
  obtain ⟨hf, hN, hr⟩ := contactGroup_records (c := c) (n := n) hd hH ha
  have hget (q : Record d) (hq : q ∈ groupRecords γ) :
      ∃ (x : Vec d) (w : Fin d → ℤ), x ∈ q.sites ∧ dist (latticePoint w) x ≤ 1 / 2 ∧
        failure p run q.date (good p kit run q.date) w ω := by
    obtain ⟨x, hx, he⟩ := (hr q hq).1.1
    have hxS : x ∈ q.sites := by
      change x ∈ (q.sites : Set (Vec d))
      rw [he]
      exact Relation.ReflTransGen.refl
    obtain ⟨w, hw, hwf⟩ := witness_of_failureSite (hHoles q.date (by have := (hr q hq).2.2; omega)) hx
    exact ⟨x, w, hxS, hw, hwf⟩
  choose! x w hw using hget
  let f (q : Record d) : Fin 5 := ⟨(q.date - b) % 5, Nat.mod_lt _ (by omega)⟩
  have hdate (q : Record d) (hq : q ∈ groupRecords γ) : q.date = b + (f q : ℕ) := by
    have h := (hr q hq).2
    have hlt : q.date - b < 5 := by dsimp [b]; omega
    dsimp only [f]
    rw [Nat.mod_eq_of_lt hlt]
    dsimp [b]
    omega
  let F (i : Fin 5) := hf.toFinset.filter fun q => f q = i
  let W (i : Fin 5) := (F i).image w
  have hF {i : Fin 5} {q : Record d} (hq : q ∈ F i) :
      q ∈ groupRecords γ ∧ q.date = b + (i : ℕ) := by
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hq
    have h := hf.mem_toFinset.mp hm
    exact ⟨h, (hdate q h).trans (by rw [he])⟩
  have hsep {i : Fin 5} {q q' : Record d} (hq : q ∈ F i) (hq' : q' ∈ F i) (hne : q ≠ q') :
      64 * p.S.r (b + (i : ℕ)) ≤ dist (latticePoint (w q)) (latticePoint (w q')) := by
    obtain ⟨hqa, hqd⟩ := hF hq
    obtain ⟨hq'a, hq'd⟩ := hF hq'
    rw [← hqd]
    exact record_witness_separation hd (hr q hqa).1 (hr q' hq'a).1 hne (hqd.trans hq'd.symm)
      (hw q hqa).1 (hw q' hq'a).1 (hw q hqa).2.1 (hw q' hq'a).2.1
  have hcard (i : Fin 5) : (W i).card = (F i).card := by
    apply Finset.card_image_of_injOn
    intro q hq q' hq' he
    by_contra hne
    have h := hsep hq hq' hne
    rw [he, dist_self] at h
    linarith only [h, hierarchy_radius_pos p.S (b + (i : ℕ))]
  refine ⟨W, ?_, ?_, ?_⟩
  · simp only [hcard]
    have hh := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := hf.toFinset) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rwa [ncard_eq_toFinset_card _ hf, hh] at hN
  · obtain ⟨q, hq, hdate'⟩ := (contactGroup_candidate_data (c := c) (n := n) ha).2.2
    have hzero : f q = 0 := by
      apply Fin.ext
      change q.date + 9 = n + 1 at hdate'
      have h := hdate q hq
      dsimp [b] at h
      omega
    apply Finset.card_pos.mpr
    exact ⟨w q, Finset.mem_image_of_mem w (Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hq, hzero⟩)⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      have hmem := (hF hq).1
      exact hA _ (witness_in_contact_window (n := n) hγ hR (hCl q hmem)
        (hw q hmem).1 hd (hw q hmem).2.1)
    · intro u hu v hv hne
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hv
      exact hsep hq hq' (fun he => hne (congrArg w he))
    · intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hmem, hdate'⟩ := hF hq
      rw [← hdate']
      exact (hw q hmem).2.2

end IsotropicDrift.Construction
