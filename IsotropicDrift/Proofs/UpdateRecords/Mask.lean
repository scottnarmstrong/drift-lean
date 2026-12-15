/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Pending
import IsotropicDrift.Proofs.Merge.Enclosing
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The records of date `n` and the bases of the mask (Section 11, records (R4)–(R7))
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.UpdateRecords

open IsotropicDrift.Construction

variable {d : ℕ}

/-- Only finitely many lattice points lie in a bounded set. -/
private theorem finite_lattice_preimage {E : Set (Vec d)} (hE : Bornology.IsBounded E) :
    {w : Fin d → ℤ | latticePoint w ∈ E}.Finite := by
  classical
  obtain ⟨M, hM⟩ := hE.subset_closedBall (0 : Vec d)
  refine (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(⌈M⌉)) ⌈M⌉).finite_toSet.subset
    fun w hw => ?_
  have h : ‖latticePoint w‖ ≤ M := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hM hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hi : |(w i : ℝ)| ≤ (⌈M⌉ : ℝ) :=
    ((norm_le_pi_norm (latticePoint w) i).trans h).trans (Int.le_ceil M)
  rw [abs_le] at hi
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

/-- The failure sites in a bounded set are finitely many. -/
theorem finite_failureSites {c : RepairCtx d} {n : ℕ}
    (hfin : ∀ B : Set (Vec d), Bornology.IsBounded B → {D ∈ c.holes n | D.rootCenter ∈ B}.Finite)
    {E : Set (Vec d)} (hE : Bornology.IsBounded E) : (c.failureSites n ∩ E).Finite := by
  refine (((finite_lattice_preimage hE).image latticePoint).union
    ((hfin E hE).image Hole.rootCenter)).subset ?_
  rintro x ⟨hx, hxE⟩
  rcases hx with ⟨w, rfl, _⟩ | ⟨D, hD, rfl, _⟩
  · exact Or.inl ⟨w, hxE, rfl⟩
  · exact Or.inr ⟨D, ⟨hD, hxE⟩, rfl⟩

section

variable {c : RepairCtx d} {n : ℕ} {z : Fin d → ℤ} {T : ℝ}

/-- **(R4)** from (R3): a failure site of date `n` in `z + 58T□₀` has
`B_{b_n}(x) ⊆ K_q ⊆ B_q(n+1) ⊆ 𝒫_n^-` for a record `q` of date `n` active after output `n`. -/
theorem failure_ball_subset_mask (hd : 0 < d) (hr : 0 < c.p.S.r n)
    (hfin : ∀ B : Set (Vec d), Bornology.IsBounded B → {D ∈ c.holes n | D.rootCenter ∈ B}.Finite)
    (hR3 : ∀ S, c.IsRawSites n S → (c.clusterSet n S ∩ cube (latticePoint z) (58 * T)).Nonempty →
      ∃ δ < c.aRad n, ∀ y ∈ c.clusterSet n S, ∀ y' ∈ c.clusterSet n S,
        vecEuclideanNorm (y - y') ≤ δ)
    {x : Vec d} (hx : x ∈ c.failureSites n) (hxz : x ∈ cube (latticePoint z) (58 * T)) :
    ∃ (q : Record d) (B : Set (Vec d)), q ∈ c.recordsOfDate n ∧ q ∈ c.activeAfter n ∧
      x ∈ q.sites ∧ c.IsBase q (n + 1) B ∧ eBall x (c.bRad n) ⊆ c.cluster q ∧
      c.cluster q ⊆ B ∧ B ⊆ c.mask n := by
  have hb : 0 < c.bRad n := bRad_pos c hd n hr
  let S := {y | Relation.ReflTransGen (SiteAdj c n) x y}
  have hS : c.IsRawSites n S := isRawSites_reach hx
  have hxS : x ∈ S := Relation.ReflTransGen.refl
  have hxK : eBall x (c.bRad n) ⊆ c.clusterSet n S := eBall_subset_clusterSet hxS
  obtain ⟨δ, hδ, hdiam⟩ := hR3 S hS ⟨x, hxK (mem_eBall_self hb), hxz⟩
  have hSfin : S.Finite := by
    have hbd : Bornology.IsBounded (closedEBall x δ) := closedEBall_isBounded x δ
    refine (finite_failureSites hfin hbd).subset fun y hy => ⟨IsRawSites.subset hS hy, ?_⟩
    exact hdiam y (eBall_subset_clusterSet hy (mem_eBall_self hb)) x (hxK (mem_eBall_self hb))
  let q : Record d := ⟨n, hSfin.toFinset⟩
  have hcl : c.cluster q = c.clusterSet n S := by
    change c.clusterSet n (hSfin.toFinset : Set (Vec d)) = _
    rw [hSfin.coe_toFinset]
  have hq : c.IsRecord q := by
    refine ⟨?_, fun y hy y' hy' => ?_⟩
    · change c.IsRawSites n (hSfin.toFinset : Set (Vec d))
      rwa [hSfin.coe_toFinset]
    · rw [hcl] at hy hy'
      exact (hdiam y hy y' hy').trans hδ.le
  have hqd : q ∈ c.recordsOfDate n := ⟨rfl, hq⟩
  have hqa := mem_activeAfter_of_date hqd
  obtain ⟨y, r, hy⟩ := IsRecord.exists_leastBall hq hb
  have hbr : c.bRad n ≤ r := IsRecord.bRad_le_radius hd hq hb hy
  have hbase : c.IsBase q (n + 1) (recordBase q (n + 1) y r) := ⟨y, r, hy, rfl⟩
  refine ⟨q, _, hqd, hqa, hSfin.mem_toFinset.mpr hxS, hbase, hcl ▸ hxK, fun w hw => ?_,
    fun w hw => region_base_subset_mask hqa hbase (Or.inl hw)⟩
  have hw' : vecEuclideanNorm (w - y) ≤ r := hy.1 hw
  change vecEuclideanNorm (w - y) < (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - (n : ℕ))) * r
  have he : (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - (n : ℕ))) * r = 2.11 * r := by
    push_cast
    ring
  rw [he]
  linarith only [hw', hbr, hb]

end

section Bases

variable {c : RepairCtx d} {n : ℕ} {q : Record d}

/-- A record has at most one base at each output. -/
theorem isBase_unique (hd : 0 < d) (hq : c.IsRecord q) (hb : 0 < c.bRad q.date) {t : ℕ}
    {B B' : Set (Vec d)} (hB : c.IsBase q t B) (hB' : c.IsBase q t B') : B = B' := by
  obtain ⟨y, r, hy, rfl⟩ := hB
  obtain ⟨y', r', hy', rfl⟩ := hB'
  have : 0 < d := hd
  obtain ⟨m, _, huniq⟩ := minEnclosingBall_existsUnique (c.cluster q)
    (IsRecord.cluster_nonempty hq hb) (cluster_isBounded c q)
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ (huniq (y, r) hy).trans (huniq (y', r') hy').symm
  rfl

/-- The radius of a base of an active record is at most `2.2 A_h`. -/
theorem base_radius_le (hd : 0 < d) (hqa : q ∈ c.activeAfter n) (hb : 0 < c.bRad q.date)
    {y : Vec d} {r : ℝ} (hy : c.IsLeastBallOf q y r) :
    (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r ≤ 2.2 * c.aRad q.date ∧
      0 ≤ (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r ∧ r ≤ c.aRad q.date := by
  have hq := activeAfter_record hqa
  have hbr : c.bRad q.date ≤ r := IsRecord.bRad_le_radius hd hq.1 hb hy
  have hrA : r ≤ c.aRad q.date := IsRecord.radius_le_aRad hq.1 hb hy
  have hr : 0 ≤ r := hb.le.trans hbr
  have h₁ : (q.date : ℝ) ≤ n := by exact_mod_cast hq.2.1
  have h₂ : (n : ℝ) + 1 ≤ q.date + 9 := by exact_mod_cast Nat.succ_le_of_lt hq.2.2
  have hf : 2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date) ≤ 2.19 := by
    push_cast
    linarith only [h₂]
  have hf0 : 0 ≤ 2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date) := by
    push_cast
    linarith only [h₁]
  refine ⟨?_, mul_nonneg hf0 hr, hrA⟩
  exact mul_le_mul (hf.trans (by norm_num)) hrA hr (by norm_num)

/-- A base lies within `3.2 A_{h_q}` of its cluster. -/
theorem base_near_cluster (hd : 0 < d) (hqa : q ∈ c.activeAfter n) (hb : 0 < c.bRad q.date)
    {B : Set (Vec d)} (hB : c.IsBase q (n + 1) B) {u : Vec d} (hu : u ∈ B) {k : Vec d}
    (hk : k ∈ c.cluster q) : vecEuclideanNorm (u - k) ≤ 3.2 * c.aRad q.date := by
  obtain ⟨y, r, hy, rfl⟩ := hB
  have hrad := base_radius_le hd hqa hb hy
  have hu' : vecEuclideanNorm (u - y) < (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r := hu
  have hk' : vecEuclideanNorm (k - y) ≤ r := hy.1 hk
  have h := norm_sub_triangle u y k
  rw [vecEuclideanNorm_sub_comm y k] at h
  have hA : 0 ≤ c.aRad q.date := (vecEuclideanNorm_nonneg _).trans (hk'.trans hrad.2.2)
  linarith only [h, hu', hk', hrad.1, hrad.2.2, hA]

/-- Incident holes protrude from a set by at most `2.86 r_D`. -/
theorem hole_protrusion {D : Hole d} {B : Set (Vec d)}
    (hD : D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hne : (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty) {x : Vec d}
    (hx : x ∈ D.carrier) : ∃ u ∈ B, vecEuclideanNorm (x - u) ≤ 2.86 * D.rootRadius := by
  obtain ⟨u, huD, huB⟩ := hne
  have hu : vecEuclideanNorm (u - D.rootCenter) < 1.85 * D.rootRadius := huD
  have hx' : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hD hx
  have h := norm_sub_triangle x D.rootCenter u
  rw [vecEuclideanNorm_sub_comm D.rootCenter u] at h
  exact ⟨u, huB, by linarith only [h, hu, hx']⟩

/-- **(R5), counting**, from (R3) at the dates `n - 8, …, n`: fewer than `9N` active records have
a base meeting `z + 54T□₀`, when the caps of those dates are at most `N` and `3.2 A_h ≤ 2T`. -/
theorem meeting_records_encard_lt {z : Fin d → ℤ} {T : ℝ} {N : ℕ} {cap : ℕ → ℕ} (hd : 0 < d)
    (hT : 0 < T) (hN : 0 < N) (hb : ∀ h, 0 < c.bRad h)
    (hcap : ∀ h ≤ n, cap h ≤ N)
    (hA : ∀ h ≤ n, 3.2 * c.aRad h ≤ 2 * T)
    (hR3 : ∀ h ≤ n, n ≤ h + 8 →
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}.encard < cap h) :
    {q ∈ c.activeAfter n | ∃ B, c.IsBase q (n + 1) B ∧
      (B ∩ cube (latticePoint z) (54 * T)).Nonempty}.encard < ((9 * N : ℕ) : ℕ∞) := by
  classical
  set Q := {q ∈ c.activeAfter n | ∃ B, c.IsBase q (n + 1) B ∧
      (B ∩ cube (latticePoint z) (54 * T)).Nonempty} with hQ
  let part : ℕ → Set (Record d) := fun h => {q ∈ Q | q.date = h}
  have hpart : ∀ h ∈ Finset.Icc (n - 8) n, (part h).Finite ∧ (part h).ncard ≤ N - 1 := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    let U := {S | c.IsRawSites h S ∧
      (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}
    have hU : U.encard < cap h := hR3 h hh.2 (by omega)
    have hUfin : U.Finite := finite_of_encard_le_coe hU.le
    have hUcard : U.ncard ≤ N - 1 := by
      have h' : U.ncard < cap h := by
        rw [← hUfin.cast_ncard_eq] at hU
        exact_mod_cast hU
      have := hcap h hh.2
      omega
    have hmaps : MapsTo (fun q : Record d => (q.sites : Set (Vec d))) (part h) U := by
      rintro q ⟨⟨hqa, B, hB, u, huB, hu⟩, rfl⟩
      have hq := activeAfter_record hqa
      obtain ⟨k, hk⟩ := IsRecord.cluster_nonempty hq.1 (hb _)
      refine ⟨hq.1.1, k, hk, (mem_cube_iff_dist (by linarith only [hT])).mpr ?_⟩
      have hnear := base_near_cluster hd hqa (hb _) hB huB hk
      have huz : dist u (latticePoint z) < 54 * T / 2 :=
        (mem_cube_iff_dist (by linarith only [hT])).mp hu
      have htri := dist_triangle k u (latticePoint z)
      rw [dist_comm k u] at htri
      linarith only [htri, huz, dist_le_euclidean u k, hnear, hA _ hq.2.1]
    have hinj : InjOn (fun q : Record d => (q.sites : Set (Vec d))) (part h) := by
      intro q hq q' hq' he
      have he' : q.sites = q'.sites := Finset.coe_injective he
      have hdate : q.date = q'.date := hq.2.trans hq'.2.symm
      cases q
      cases q'
      congr
    have hfin : (part h).Finite := Finite.of_injOn hmaps hinj hUfin
    exact ⟨hfin, (ncard_le_ncard_of_injOn _ hmaps hinj hUfin).trans hUcard⟩
  have hcover : Q ⊆ ⋃ h ∈ Finset.Icc (n - 8) n, part h := by
    intro q hq
    have h := activeAfter_record hq.1
    refine mem_iUnion₂.mpr ⟨q.date, Finset.mem_Icc.mpr ⟨?_, h.2.1⟩, hq, rfl⟩
    have := h.2.2
    omega
  have hUfin : (⋃ h ∈ Finset.Icc (n - 8) n, part h).Finite :=
    (Finset.Icc (n - 8) n).finite_toSet.biUnion fun h hh => (hpart h hh).1
  have hQfin : Q.Finite := hUfin.subset hcover
  have hcard : Q.ncard ≤ 9 * (N - 1) := by
    calc
      _ ≤ (⋃ h ∈ Finset.Icc (n - 8) n, part h).ncard := ncard_le_ncard hcover hUfin
      _ ≤ ∑ h ∈ Finset.Icc (n - 8) n, (part h).ncard := Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _h ∈ Finset.Icc (n - 8) n, (N - 1) := Finset.sum_le_sum fun h hh => (hpart h hh).2
      _ ≤ _ := by
        rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
        exact Nat.mul_le_mul_right _ (by omega)
  rw [← hQfin.cast_ncard_eq, ENat.natCast_lt_natCast]
  omega

/-- The bases of the mask meeting a set are at most as many as the records owning them. -/
theorem meeting_bases_encard_le {E : Set (Vec d)} (hd : 0 < d) (hb : ∀ h, 0 < c.bRad h) :
    {B | (∃ q ∈ c.activeAfter n, c.IsBase q (n + 1) B) ∧ (B ∩ E).Nonempty}.encard ≤
      {q ∈ c.activeAfter n | ∃ B, c.IsBase q (n + 1) B ∧ (B ∩ E).Nonempty}.encard := by
  classical
  let base : Record d → Set (Vec d) := fun q =>
    if h : ∃ B, c.IsBase q (n + 1) B then h.choose else ∅
  refine (encard_le_encard ?_).trans (encard_image_le base _)
  rintro B ⟨⟨q, hq, hB⟩, hne⟩
  have hex : ∃ B, c.IsBase q (n + 1) B := ⟨B, hB⟩
  have he : base q = B := by
    simp only [base, dite_eq_left hex]
    exact isBase_unique hd (activeAfter_record hq).1 (hb _) hex.choose_spec hB
  exact ⟨q, ⟨hq, B, hB, hne⟩, he⟩

end Bases

/-- **(R7)** from (R1), (R4)/(R6), (H4)(s) and the geometry of the holes: a hole of `𝒟_n` meeting
`z + 56T□₀` and missing the mask `Pm` is selected. -/
theorem selected_of_disjoint_mask {p : ConstructionParams d} {n : ℕ} {st : State d}
    {ω : Realization d} {Pm : Set (Vec d)} {z : Fin d → ℤ} {T : ℝ} {D : Hole d}
    {c : RepairCtx d} (hd : 0 < d) (hcp : c.p = p) (hcs : c.st n = st) (hr : 3 ≤ p.S.r n)
    (hrT : 4 * p.S.r n ≤ T)
    (hD : D ∈ holes p st.labels) (hopen : IsOpen D.carrier)
    (hrad : D.rootRadius ≤ p.S.r n / 4) (hin : D.rootCenter ∈ D.carrier)
    (hout : D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hpend : pendingMaterial (holes p st.labels) st.pending ⊆ Pm)
    (hsite : ∀ x ∈ c.failureSites n, x ∈ cube (latticePoint z) (58 * T) →
      eBall x (c.bRad n) ⊆ Pm)
    (hseal : ∀ w, c.good n w → SealAt p (holes p st.labels) n st ω w)
    (hpos : ∀ x, 0 < st.fields.rho x)
    (hmeet : (D.carrier ∩ cube (latticePoint z) (56 * T)).Nonempty)
    (hdisj : Disjoint D.carrier Pm) : IsSelectedHole p n Pm st ω D := by
  have hT : 0 < T := by linarith only [hr, hrT]
  have hr0 : 0 < c.p.S.r n := by rw [hcp]; linarith only [hr]
  have hb : 0 < c.bRad n := bRad_pos c hd n hr0
  have hsb : Real.sqrt d * (1 / 2) < c.bRad n := by
    have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have h : (1 / 2 : ℝ) < 66 * c.p.S.r n := by rw [hcp]; linarith only [hr]
    unfold RepairCtx.bRad
    calc
      _ < Real.sqrt d * (66 * c.p.S.r n) := mul_lt_mul_of_pos_left h hs
      _ = _ := by ring
  -- the root lies in `z + 57T□₀`
  obtain ⟨u, huD, huz⟩ := hmeet
  have huz' : dist u (latticePoint z) < 56 * T / 2 :=
    (mem_cube_iff_dist (by linarith only [hT])).mp huz
  have hux : vecEuclideanNorm (u - D.rootCenter) < 1.01 * D.rootRadius := hout huD
  have hxz : dist D.rootCenter (latticePoint z) < 28 * T + 1.01 * (p.S.r n / 4) := by
    have htri := dist_triangle D.rootCenter u (latticePoint z)
    rw [dist_comm D.rootCenter u] at htri
    linarith only [htri, huz', hux, hrad, dist_le_euclidean u D.rootCenter]
  -- the nearest integer point is good
  let w : Fin d → ℤ := fun i => round (D.rootCenter i)
  have hw : dist (latticePoint w) D.rootCenter ≤ 1 / 2 := dist_round_le D.rootCenter
  have hgood : c.good n w := by
    by_contra hbad
    have hwsite : latticePoint w ∈ c.failureSites n := Or.inl ⟨w, rfl, hbad⟩
    have hwz : latticePoint w ∈ cube (latticePoint z) (58 * T) := by
      refine (mem_cube_iff_dist (by linarith only [hT])).mpr ?_
      have htri := dist_triangle (latticePoint w) D.rootCenter (latticePoint z)
      linarith only [htri, hw, hxz, hr, hrT]
    have hxw : D.rootCenter ∈ eBall (latticePoint w) (c.bRad n) := by
      change vecEuclideanNorm (D.rootCenter - latticePoint w) < c.bRad n
      refine (euclidean_le_sqrt_mul_dist _ _).trans_lt (lt_of_le_of_lt ?_ hsb)
      rw [dist_comm]
      exact mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)
    exact Set.disjoint_left.mp hdisj hin (hsite _ hwsite hwz hxw)
  have hDpend : Disjoint D.carrier (pendingMaterial (holes p st.labels) st.pending) :=
    hdisj.mono_right hpend
  -- the root is not a failure site
  have hρ : ∀ y ∈ D.carrier, max (st.fields.rho y) (st.fields.rho y)⁻¹ ≤
      p.S.r n ^ p.K.delta1 p.α := by
    intro y hy
    by_contra! hlt
    have hDc : D ∈ c.holes n := by
      unfold RepairCtx.holes
      rwa [hcp, hcs]
    have hxsite : D.rootCenter ∈ c.failureSites n := by
      refine Or.inr ⟨D, hDc, rfl, ?_, y, hy, ?_⟩
      · unfold RepairCtx.holes
        rwa [hcp, hcs]
      · rw [hcp, hcs]
        exact hlt
    have hxc : D.rootCenter ∈ cube (latticePoint z) (58 * T) := by
      refine (mem_cube_iff_dist (by linarith only [hT])).mpr ?_
      linarith only [hxz, hr, hrT]
    exact Set.disjoint_left.mp hdisj hin (hsite _ hxsite hxc (mem_eBall_self hb))
  refine ⟨hD, hdisj, ?_, fun y hy => ?_⟩
  · have hsub : D.carrier ⊆ cube (latticePoint w) (32 * p.S.r n) ∩
        ((⋃ h ∈ holes p st.labels, h.carrier) \ pendingMaterial (holes p st.labels) st.pending) :=
      fun y hy => by
        refine ⟨?_, mem_iUnion₂.mpr ⟨D, hD, hy⟩, Set.disjoint_left.mp hDpend hy⟩
        have h2 := root_ball_subset_witness_cube hr hrad hw (hout hy)
        rw [mem_cube_iff_dist (by linarith only [hr])] at h2 ⊢
        linarith only [h2, hr]
    rw [ae_restrict_iff' hopen.measurableSet]
    filter_upwards [hseal w hgood] with y hy hyD
    exact hy (hsub hyD)
  · have hρy := hρ y hy
    have hr0' : 0 < p.S.r n := by linarith only [hr]
    refine ⟨?_, (le_max_left _ _).trans hρy⟩
    rw [Real.rpow_neg hr0'.le]
    exact inv_le_of_inv_le₀ (hpos y) ((le_max_right _ _).trans hρy)

end IsotropicDrift.Construction.UpdateRecords
