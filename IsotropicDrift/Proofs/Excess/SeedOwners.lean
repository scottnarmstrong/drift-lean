/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Excess.OwnerCount
import IsotropicDrift.Proofs.Excess.RecordEnclosure
import IsotropicDrift.Proofs.Merge.Enclosing

/-! # The owners of the pending regions meeting `Q̄` (Section 12)

The pending entries of `𝒫_n` and `𝒫_{n+1}` whose regions meet `Q̄`, `Q ⊆ z + 4T□₀`, are finitely
many; their owners are fewer than `9 N`, and each region lies in one ball about its owner. -/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The sizes of the candidates of step `m` that Step 2 uses (`e.rep.sizes` and consequence (c)),
needed only at the outputs with omissions. -/
@[expose] def CandidateFacts (c : RepairCtx d) (m : ℕ) (b ρ : ℝ) : Prop :=
  9 ≤ m + 1 → ∀ α ∈ c.candidates (c.activeAfter m) m,
    ρ ≤ α.radius ∧ cRad d * α.radius ≤ b ∧
      ∀ α' ∈ c.candidates (c.activeAfter m) m, α ≠ α' →
        c.p.K.rSep * (α.radius + α'.radius) < vecEuclideanNorm (α.center - α'.center)

private theorem finite_of_separated {S : Set (Vec d)} (hS : Bornology.IsBounded S) {δ : ℝ}
    (hδ : 0 < δ) (hsep : S.Pairwise fun x y => δ ≤ dist x y) : S.Finite := by
  have htb : TotallyBounded S :=
    hS.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp htb (δ / 2) (half_pos hδ)
  have hsub : S ⊆ ⋃ c ∈ t, S ∩ Metric.ball c (δ / 2) := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨c, hc, hx, hxc⟩
  refine (ht.biUnion fun c _ => ?_).subset hsub
  refine Subsingleton.finite fun x hx y hy => ?_
  by_contra hne
  have h1 := hsep hx.1 hy.1 hne
  have h2 := dist_triangle_right x y c
  have h3 := Metric.mem_ball.mp hx.2
  have h4 := Metric.mem_ball.mp hy.2
  linarith only [h1, h2, h3, h4]

private theorem finite_candidates_in {c : RepairCtx d} {m : ℕ} {b ρ : ℝ}
    (h : CandidateFacts c m b ρ) (h9 : 9 ≤ m + 1) (hρ : 0 < ρ) {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) :
    {α ∈ c.candidates (c.activeAfter m) m | α.center ∈ U}.Finite := by
  have hrs : 0 < c.p.K.rSep := by
    have hc : 0 < cRad d := by unfold cRad; positivity
    exact (mul_pos (by norm_num) hc).trans_le c.p.K.rSep_ge
  have hsep : ∀ α ∈ c.candidates (c.activeAfter m) m,
      ∀ α' ∈ c.candidates (c.activeAfter m) m, α ≠ α' →
        0 < vecEuclideanNorm (α.center - α'.center) ∧
        c.p.K.rSep * (2 * ρ) ≤ vecEuclideanNorm (α.center - α'.center) := by
    intro α hα α' hα' hne
    have h1 := (h h9 α hα).2.2 α' hα' hne
    have h2 : c.p.K.rSep * (2 * ρ) ≤ c.p.K.rSep * (α.radius + α'.radius) :=
      mul_le_mul_of_nonneg_left
        (by linarith only [(h h9 α hα).1, (h h9 α' hα').1]) hrs.le
    exact ⟨(mul_pos hrs (mul_pos two_pos hρ)).trans_le (h2.trans h1.le), h2.trans h1.le⟩
  have hinj : InjOn (fun α : CandBall d => α.center)
      {α ∈ c.candidates (c.activeAfter m) m | α.center ∈ U} := by
    intro α hα α' hα' he
    by_contra hne
    have h0 := (hsep α hα.1 α' hα'.1 hne).1
    change α.center = α'.center at he
    rw [he, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at h0
    exact h0.false
  refine Finite.of_finite_image ?_ hinj
  have hd0 : 0 < d + 1 := Nat.succ_pos d
  refine finite_of_separated (δ := c.p.K.rSep * (2 * ρ) / (Real.sqrt d + 1))
    (hU.subset ?_) (div_pos (mul_pos hrs (mul_pos two_pos hρ)) (by positivity)) ?_
  · rintro _ ⟨α, hα, rfl⟩
    exact hα.2
  rintro _ ⟨α, hα, rfl⟩ _ ⟨α', hα', rfl⟩ hne
  have hne' : α ≠ α' := fun he => hne (he ▸ rfl)
  have h1 := (hsep α hα.1 α' hα'.1 hne').2
  have h2 := vecEuclideanNorm_le_sqrt_natCast_mul_norm (α.center - α'.center)
  rw [← dist_eq_norm] at h2
  refine (div_le_iff₀ (by positivity)).mpr (h1.trans (h2.trans ?_))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only []) dist_nonneg

private theorem finite_continuing_of_owner (c : RepairCtx d) (m : ℕ) (hb : ∀ h, 0 < c.bRad h)
    (hrec : ∀ e ∈ c.continuing m, c.IsRecord e.owner) {O : Set (Record d)} (hO : O.Finite) :
    {e ∈ c.continuing m | e.owner ∈ O}.Finite := by
  have hinj : InjOn PendingEntry.owner (c.continuing m) := by
    intro e he e' he' ho
    have hR := hrec e he
    obtain ⟨q, _, y, r, hball, rfl⟩ := he
    obtain ⟨q', _, y', r', hball', rfl⟩ := he'
    change q = q' at ho
    subst q'
    change c.IsRecord q at hR
    obtain ⟨x, _, hs⟩ := hR.1
    have hx : x ∈ (q.sites : Set (Vec d)) := hs.symm ▸ Relation.ReflTransGen.refl
    have hxc : x ∈ c.cluster q := by
      refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
      change vecEuclideanNorm (x - x) < c.bRad q.date
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hb _
    have hbd : Bornology.IsBounded (c.cluster q) := by
      refine (Metric.isBounded_closedBall (x := x) (r := c.aRad q.date)).subset fun u hu => ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans (hR.2 u hu x hxc)
    have huniq := (minEnclosingBall_existsUnique (c.cluster q) ⟨x, hxc⟩ hbd).unique hball hball'
    rw [Prod.mk.injEq] at huniq
    obtain ⟨rfl, rfl⟩ := huniq
    rfl
  refine Finite.of_finite_image (hO.subset ?_) (hinj.mono (sep_subset _ _))
  rintro _ ⟨e, he, rfl⟩
  exact he.2

/-- The entries of `𝒫_{m+1}` with owners in a finite set and base centers in a bounded set which,
for omissions, are finitely many. -/
theorem finite_pendingNext_of_owner (c : RepairCtx d) (m : ℕ) {b ρ : ℝ} (hρ : 0 < ρ)
    (hcand : CandidateFacts c m b ρ) (hb : ∀ h, 0 < c.bRad h)
    (hrec : ∀ e ∈ c.pendingNext m, c.IsRecord e.owner) {O : Set (Record d)} (hO : O.Finite)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    {e ∈ c.pendingNext m | e.owner ∈ O ∧ (e.kind = PendingKind.omit → e.baseCenter ∈ U)}.Finite := by
  have hcont := finite_continuing_of_owner c m hb (fun e he => hrec e (Or.inl he)) hO
  have homit : {e ∈ c.omissions m | e.owner ∈ O ∧ e.baseCenter ∈ U}.Finite := by
    by_cases h9 : 9 ≤ m + 1
    swap
    · refine finite_empty.subset fun e he => ?_
      exact (h9 he.1.1).elim
    have hA := finite_candidates_in hcand h9 hρ hU
    refine ((hO.prod hA).image fun z => (⟨PendingKind.omit, z.1, z.2.center,
      6 * (cRad d * z.2.radius)⟩ : PendingEntry d)).subset ?_
    rintro e ⟨⟨_, α, hα, _, q, _, rfl⟩, hq, hc⟩
    exact ⟨(q, α), ⟨hq, hα, hc⟩, rfl⟩
  refine (hcont.union homit).subset ?_
  rintro e ⟨he | he, ho, hcen⟩
  · exact Or.inl ⟨he, ho⟩
  · refine Or.inr ⟨he, ho, hcen ?_⟩
    obtain ⟨_, α, _, _, q, _, rfl⟩ := he
    rfl

/-- The base center of an omission lies in its region. -/
theorem baseCenter_mem_region_of_omit (c : RepairCtx d) (m : ℕ) {b ρ : ℝ} (hρ : 0 < ρ)
    (hcand : CandidateFacts c m b ρ) {e : PendingEntry d} (he : e ∈ c.pendingNext m)
    (hk : e.kind = PendingKind.omit) (D : Set (Hole d)) :
    e.baseCenter ∈ region D (eBall e.baseCenter e.baseRadius) := by
  rcases he with ⟨q, _, y, r, _, rfl⟩ | ⟨h9, α, hα, _, q, _, rfl⟩
  · cases hk
  refine Or.inl ?_
  change vecEuclideanNorm (α.center - α.center) < 6 * (cRad d * α.radius)
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  have hc : 0 < cRad d := by unfold cRad; positivity
  exact mul_pos (by norm_num) (mul_pos hc (hρ.trans_le (hcand h9 α hα).1))

/-- One entry of `𝒫_{m+1}` whose region meets `Q̄`: its owner is a record with a failure site near
`z`, and the region lies in one ball about the owner (Section 12). -/
theorem owner_data_of_meets (c : RepairCtx d) (m : ℕ) {b T : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ h, 0 < c.bRad h)
    (hD : ∀ s ∈ ({m, m + 1} : Set ℕ), ∀ D ∈ c.holes s,
      D.rootRadius ≤ 3 * b ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hCand : 9 ≤ m + 1 → ∀ α ∈ c.candidates (c.activeAfter m) m, cRad d * α.radius ≤ b)
    {e : PendingEntry d} (he : e ∈ c.pendingNext m) {z : Fin d → ℤ}
    (hsmall : 3.2 * c.aRad e.owner.date + 40 * b + 1 / 2 ≤ 27 * T)
    {Q : Set (Vec d)} (hQ : Q ⊆ cube (latticePoint z) (4 * T))
    (hmeet : (region (c.holes (m + 1)) (eBall e.baseCenter e.baseRadius) ∩ closure Q).Nonempty) :
    c.IsRecord e.owner ∧ e.owner.date ≤ m ∧ m + 1 < e.owner.date + 9 ∧
      (∃ x ∈ e.owner.sites, ∃ w : Fin d → ℤ, (∀ i, |x i - (w i : ℝ)| ≤ 1 / 2) ∧
        latticePoint w ∈ cube (latticePoint z) (59 * T)) ∧
      ∃ (y : Vec d) (r : ℝ), c.IsLeastBallOf e.owner y r ∧
        region (c.holes (m + 1)) (eBall e.baseCenter e.baseRadius) ⊆
          closedEBall y (2.2 * c.aRad e.owner.date + 40 * b) := by
  obtain ⟨hrec, hdate, hage, y, r, hball, hr, hrA, hsub⟩ :=
    pending_region_subset_owner_ball c m hb0 hb hD hCand he
  have hsub' : region (c.holes (m + 1)) (eBall e.baseCenter e.baseRadius) ⊆
      closedEBall y (2.2 * c.aRad e.owner.date + 40 * b) := by
    intro u hu
    have h : vecEuclideanNorm (u - y) < 2.2 * r + 40 * b := hsub hu
    change vecEuclideanNorm (u - y) ≤ 2.2 * c.aRad e.owner.date + 40 * b
    linarith only [h, hrA]
  refine ⟨hrec, hdate, hage, ?_, y, r, hball, hsub'⟩
  obtain ⟨x₀, _, hs⟩ := hrec.1
  have hx : x₀ ∈ (e.owner.sites : Set (Vec d)) := hs.symm ▸ Relation.ReflTransGen.refl
  have hxc : x₀ ∈ c.cluster e.owner := by
    refine mem_iUnion₂.mpr ⟨x₀, hx, ?_⟩
    change vecEuclideanNorm (x₀ - x₀) < c.bRad e.owner.date
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hb _
  have hxy : vecEuclideanNorm (x₀ - y) ≤ r := hball.1 hxc
  refine ⟨x₀, hx, fun i => round (x₀ i), fun i => abs_sub_round (x₀ i), fun i _ => ?_⟩
  obtain ⟨v, hv, hvQ⟩ := hmeet
  have hvy : vecEuclideanNorm (v - y) < 2.2 * r + 40 * b := hsub hv
  have hvz : |v i - (z i : ℝ)| ≤ 4 * T / 2 := by
    have hcl : closure Q ⊆ {u : Vec d | |u i - (z i : ℝ)| ≤ 4 * T / 2} := by
      refine closure_minimal (fun u hu => ?_)
        (isClosed_le (((continuous_apply i).sub continuous_const).abs) continuous_const)
      have h := hQ hu i (mem_univ i)
      change u i ∈ Ioo ((z i : ℝ) - 4 * T / 2) ((z i : ℝ) + 4 * T / 2) at h
      obtain ⟨h1, h2⟩ := mem_Ioo.mp h
      change |u i - (z i : ℝ)| ≤ 4 * T / 2
      rw [abs_le]
      constructor <;> linarith only [h1, h2]
    exact hcl hvQ
  have hco (u u' : Vec d) : |u i - u' i| ≤ vecEuclideanNorm (u - u') := by
    have h1 := norm_le_pi_norm (u - u') i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (norm_le_vecEuclideanNorm _)
  have h1 := hco v y
  have h2 := hco x₀ y
  have h3 := abs_sub_round (x₀ i)
  have t1 := abs_sub_le (round (x₀ i) : ℝ) (x₀ i) (z i : ℝ)
  have t2 := abs_sub_le (x₀ i) (y i) (z i : ℝ)
  have t3 := abs_sub_le (y i) (v i) (z i : ℝ)
  rw [abs_sub_comm (round (x₀ i) : ℝ) (x₀ i)] at t1
  rw [abs_sub_comm (y i) (v i)] at t3
  have hfin : |(round (x₀ i) : ℝ) - (z i : ℝ)| < 59 * T / 2 := by
    linarith only [t1, t2, t3, h1, h2, h3, hvy, hvz, hxy, hrA, hsmall, hr, hb0]
  have h4 := abs_lt.mp hfin
  change (round (x₀ i) : ℝ) ∈ Ioo ((z i : ℝ) - 59 * T / 2) ((z i : ℝ) + 59 * T / 2)
  exact ⟨by linarith only [h4.1], by linarith only [h4.2]⟩

end IsotropicDrift.Construction

end
