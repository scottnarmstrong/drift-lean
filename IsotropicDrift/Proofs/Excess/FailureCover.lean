/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Excess.RecordSurvival
import IsotropicDrift.Proofs.Merge.Enclosing

/-! # The next continuing material covers recent failure sites -/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem center_mem_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  change vecEuclideanNorm (x - x) < r
  rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]

private theorem finite_lattice_in_bounded {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    {x ∈ U | ∃ w : Fin d → ℤ, x = latticePoint w}.Finite := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hU
  let I : Set (Fin d → ℤ) := {w | ∀ i, w i ∈ Set.Icc (-⌈M⌉ : ℤ) ⌈M⌉}
  have hI : I.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  apply (hI.image latticePoint).subset
  rintro x ⟨hx, w, rfl⟩
  refine ⟨w, fun i => ?_, rfl⟩
  have hn := (norm_le_pi_norm (latticePoint w) i).trans (hM _ hx)
  rw [Real.norm_eq_abs] at hn
  change |(w i : ℝ)| ≤ M at hn
  have hb : |w i| ≤ ⌈M⌉ := by
    exact_mod_cast hn.trans (Int.le_ceil M)
  exact abs_le.mp hb

private theorem finite_failures_in_bounded (c : RepairCtx d) {n : ℕ}
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hroot : ∀ D ∈ c.holes n, ∃ β ∈ (c.st n).labels, D.rootCenter = β.center)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) : (U ∩ c.failureSites n).Finite := by
  have hcenter := (hH.1.2 U hU).image (fun β : Label d => β.center)
  apply ((finite_lattice_in_bounded hU).union hcenter).subset
  rintro x ⟨hx, hfail⟩
  rcases hfail with ⟨w, hw, _⟩ | ⟨D, hD, he, _⟩
  · exact Or.inl ⟨hx, w, hw⟩
  · obtain ⟨β, hβ, hb⟩ := hroot D hD
    exact Or.inr ⟨β, ⟨hβ, (he.trans hb) ▸ hx⟩, (he.trans hb).symm⟩

private theorem rawSites_subset_failureSites {c : RepairCtx d} {n : ℕ} {S : Set (Vec d)}
    (hS : c.IsRawSites n S) : S ⊆ c.failureSites n := by
  obtain ⟨x, hx, rfl⟩ := hS
  intro z hz
  change Relation.ReflTransGen _ x z at hz
  cases hz with
  | refl => exact hx
  | tail _ hy => exact hy.2.1

/-- Step 1(c) at Section 12. The diameter premise is clause (ii) of `p.records` on the
particular raw cluster. The conclusion uses the base of a continuing region of date `n`. -/
theorem exists_continuing_base_of_failure (c : RepairCtx d) {n : ℕ} (hd : 0 < d)
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hroot : ∀ D ∈ c.holes n, ∃ β ∈ (c.st n).labels, D.rootCenter = β.center)
    (hb : 0 < c.bRad n) {x : Vec d} (hx : x ∈ c.failureSites n)
    (hdiam : ∀ S : Set (Vec d), c.IsRawSites n S → x ∈ S →
      ∀ y ∈ c.clusterSet n S, ∀ y' ∈ c.clusterSet n S,
        vecEuclideanNorm (y - y') ≤ c.aRad n) :
    ∃ e ∈ c.continuing n, e.kind = PendingKind.cont ∧ e.owner.date = n ∧
      eBall x (c.bRad n) ⊆ eBall e.baseCenter e.baseRadius := by
  classical
  let S : Set (Vec d) := {y | Relation.ReflTransGen
    (fun a b => a ∈ c.failureSites n ∧ b ∈ c.failureSites n ∧
      vecEuclideanNorm (a - b) < 2 * c.bRad n) x y}
  have hS : c.IsRawSites n S := ⟨x, hx, rfl⟩
  have hxS : x ∈ S := Relation.ReflTransGen.refl
  have hxB : x ∈ c.clusterSet n S := mem_iUnion₂.mpr ⟨x, hxS, center_mem_eBall x hb⟩
  have hdiamS := hdiam S hS hxS
  have hcluster : c.clusterSet n S ⊆ closedEBall x (c.aRad n) :=
    fun y hy => hdiamS y hy x hxB
  have hfinite : S.Finite := (finite_failures_in_bounded c hH hroot
    (closedEBall_isBounded x (c.aRad n))).subset fun y hy =>
      ⟨hcluster (mem_iUnion₂.mpr ⟨y, hy, center_mem_eBall y hb⟩), rawSites_subset_failureSites hS hy⟩
  let q : Record d := ⟨n, hfinite.toFinset⟩
  have hsites : (q.sites : Set (Vec d)) = S := hfinite.coe_toFinset
  have hqCluster : c.cluster q = c.clusterSet n S := by
    change c.clusterSet n (q.sites : Set (Vec d)) = _
    rw [hsites]
  have hrec : c.IsRecord q := by
    refine ⟨?_, ?_⟩
    · change c.IsRawSites n (q.sites : Set (Vec d))
      rwa [hsites]
    · rw [hqCluster]
      exact hdiamS
  have hactive : q ∈ c.activeAfter n := by
    cases n with
    | zero => exact ⟨rfl, hrec⟩
    | succ n => rw [RepairCtx.activeAfter]; exact Or.inl ⟨rfl, hrec⟩
  have hne : (c.cluster q).Nonempty := ⟨x, hqCluster ▸ hxB⟩
  have hbdd : Bornology.IsBounded (c.cluster q) :=
    (closedEBall_isBounded x (c.aRad n)).subset (hqCluster ▸ hcluster)
  obtain ⟨⟨y, r⟩, hball, _⟩ := minEnclosingBall_existsUnique (c.cluster q) hne hbdd
  have hr : 0 ≤ r := (vecEuclideanNorm_nonneg _).trans (hball.1 (hqCluster ▸ hxB))
  let e : PendingEntry d :=
    ⟨PendingKind.cont, q, y, (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r⟩
  refine ⟨e, mem_continuing_of_recent_record c hactive (by change n ≤ n + 1; omega) hball,
    rfl, rfl, ?_⟩
  intro u hu
  have huB : u ∈ c.cluster q := hqCluster ▸ (mem_iUnion₂.mpr ⟨x, hxS, hu⟩ :
    u ∈ c.clusterSet n S)
  have hnorm : vecEuclideanNorm (u - y) ≤ r := hball.1 huB
  have hrpos : 0 < r := by
    by_contra! h
    have hrzero := le_antisymm h hr
    have hall : ∀ v ∈ eBall x (c.bRad n), v = y := by
      intro v hv
      have hv' : v ∈ c.cluster q := hqCluster ▸ (mem_iUnion₂.mpr ⟨x, hxS, hv⟩ :
        v ∈ c.clusterSet n S)
      have hd : vecEuclideanNorm (v - y) ≤ r := hball.1 hv'
      rw [hrzero] at hd
      exact sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp
        (le_antisymm hd (vecEuclideanNorm_nonneg _)))
    have heq := hall x (center_mem_eBall x hb)
    subst y
    let i : Fin d := ⟨0, hd⟩
    let v : Vec d := Pi.single i (c.bRad n / 2)
    have hnv : vecEuclideanNorm v = c.bRad n / 2 := by
      rw [vecEuclideanNorm, vecNormSq_eq_sum_sq]
      simp only [v, Pi.single_apply, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Real.sqrt_sq (by positivity : 0 ≤ c.bRad n / 2)]
    have hv : x + v ∈ eBall x (c.bRad n) := by
      change vecEuclideanNorm (x + v - x) < c.bRad n
      rw [add_sub_cancel_left, hnv]
      linarith only [hb]
    have hzero : v = 0 := add_eq_left.mp (hall (x + v) hv)
    rw [hzero, vecEuclideanNorm_eq_zero_iff.mpr rfl] at hnv
    linarith only [hnv, hb]
  change vecEuclideanNorm (u - y) < (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r
  apply hnorm.trans_lt
  change r < (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - n)) * r
  push_cast
  ring_nf
  linarith only [hrpos]

end IsotropicDrift.Construction

end
