/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RunUnique.AEEq
public import IsotropicDrift.Construction.StepRel

/-!
# The mask, admission and pending family are blind to null changes of weak gradients

Step `n` reads the earlier states only through values, labels and pending families, and the
updated pair only through values and through integral and a.e. conditions on its residual
(Section 13). The prefix arguments extend those of `Foundations/RunObligations/Prefix`
(equal coordinates) to coordinates which agree up to a.e. equality of weak gradients.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Two histories agree through stage `n`: states through `n` and updated pairs before `n`,
both up to a.e. equality of the weak gradients (Section 6, Section 13). -/
structure RepairCtx.PrefixAEEq (n : ℕ) (c c' : RepairCtx d) : Prop where
  p : c.p = c'.p
  ω : c.ω = c'.ω
  st : ∀ j ≤ n, (c.st j).AEEq (c'.st j)
  good : ∀ j ≤ n, c.good j = c'.good j
  upd : ∀ j < n, (c.upd j).AEEq (c'.upd j)

theorem RepairCtx.PrefixAEEq.mono {m n : ℕ} {c c' : RepairCtx d} (h : c.PrefixAEEq n c')
    (hmn : m ≤ n) : c.PrefixAEEq m c' :=
  ⟨h.p, h.ω, fun j hj => h.st j (hj.trans hmn), fun j hj => h.good j (hj.trans hmn),
    fun j hj => h.upd j (hj.trans_le hmn)⟩

private theorem recordsOfDate_exact {c c' : RepairCtx d} (hp : c.p = c'.p)
    {j : ℕ} (hl : (c.st j).labels = (c'.st j).labels)
    (hpe : (c.st j).pending = (c'.st j).pending)
    (hρ : (c.st j).fields.rho = (c'.st j).fields.rho) (hg : c.good j = c'.good j) :
    c.recordsOfDate j = c'.recordsOfDate j := by
  ext q
  change (q.date = j ∧ c.IsRecord q) ↔ (q.date = j ∧ c'.IsRecord q)
  by_cases hj : q.date = j
  · simp only [RepairCtx.IsRecord, RepairCtx.IsRawSites, RepairCtx.failureSites,
      RepairCtx.cluster, RepairCtx.clusterSet, RepairCtx.bRad, RepairCtx.aRad,
      RepairCtx.holes, hj, hp, hl, hpe, hρ, hg]; cases c; cases c'; cases hp; rfl
  · simp only [hj, false_and]

private theorem coresAfter_exact {c c' : RepairCtx d} (hp : c.p = c'.p)
    {n : ℕ} (hl : (c.st n).labels = (c'.st n).labels) (A : Set (Record d)) (i : ℕ) :
    c.coresAfter A n i = c'.coresAfter A n i := by
  induction i with
  | zero =>
    simp only [RepairCtx.coresAfter, RepairCtx.coreInputs, RepairCtx.IsLeastBallOf,
      RepairCtx.cluster, RepairCtx.clusterSet, RepairCtx.bRad, hp]; cases c; cases c'; cases hp; rfl
  | succ i ih =>
    simp only [RepairCtx.coresAfter, RepairCtx.absorb, ih, hp, hl]

private theorem theta_exact {c c' : RepairCtx d} (hp : c.p = c'.p) {n : ℕ}
    (hl : (c.st n).labels = (c'.st n).labels) (γ : GroupBall d) :
    c.theta n γ = c'.theta n γ := by
  funext x
  simp only [RepairCtx.theta, RepairCtx.phi, hl, hp]

/-- The cut-off residual of the updated pair is determined a.e. -/
private theorem theta_smul_eNew_ae {c c' : RepairCtx d} (hp : c.p = c'.p) (hω : c.ω = c'.ω)
    {n : ℕ} (hl : (c.st n).labels = (c'.st n).labels) (hu : (c.upd n).AEEq (c'.upd n))
    (γ : GroupBall d) :
    (fun x => c.theta n γ x • c.eNew n x) =ᵐ[volume]
      fun x => c'.theta n γ x • c'.eNew n x := by
  have he : c.eNew n =ᵐ[volume] c'.eNew n := by
    unfold RepairCtx.eNew
    rw [hp, hω]
    exact hu.residual c'.ω _
  filter_upwards [he] with x hx
  rw [theta_exact hp hl γ, hx]

private theorem T2_iff {c c' : RepairCtx d} (hp : c.p = c'.p) (hω : c.ω = c'.ω)
    {n : ℕ} (hl : (c.st n).labels = (c'.st n).labels) (hu : (c.upd n).AEEq (c'.upd n))
    (γ : GroupBall d) :
    c.T2 n γ ↔ c'.T2 n γ := by
  have h : eLpNorm (fun x => PDE.vecEuclideanNorm (c.theta n γ x • c.eNew n x)) (2 * d : ℕ)
        (volume.restrict (coreExterior γ)) =
      eLpNorm (fun x => PDE.vecEuclideanNorm (c'.theta n γ x • c'.eNew n x)) (2 * d : ℕ)
        (volume.restrict (coreExterior γ)) :=
    eLpNorm_congr_ae ((ae_restrict_of_ae (theta_smul_eNew_ae hp hω hl hu γ)).mono
      fun _ hx => congrArg PDE.vecEuclideanNorm hx)
  unfold RepairCtx.T2
  rw [h, hp]

private theorem T3_iff {c c' : RepairCtx d} (hp : c.p = c'.p) (hω : c.ω = c'.ω)
    {n : ℕ} (hl : (c.st n).labels = (c'.st n).labels) (hu : (c.upd n).AEEq (c'.upd n))
    (γ : GroupBall d) :
    c.T3 n γ ↔ c'.T3 n γ := by
  unfold RepairCtx.T3
  rw [hp, hl]
  refine and_congr (eventually_congr ?_) Iff.rfl
  exact (ae_restrict_of_ae (theta_smul_eNew_ae hp hω hl hu γ)).mono fun x hx => by
    rw [show c.theta n γ x • c.eNew n x = c'.theta n γ x • c'.eNew n x from hx]

private theorem admittedWith_exact {c c' : RepairCtx d} (hp : c.p = c'.p)
    (hω : c.ω = c'.ω) {n : ℕ} (hs : ∀ j ≤ n, (c.st j).AEEq (c'.st j))
    (hg : ∀ j ≤ n, c.good j = c'.good j) (hu : (c.upd n).AEEq (c'.upd n))
    (A : Set (Record d)) : c.admittedWith A n = c'.admittedWith A n := by
  have hl := (hs n le_rfl).labels
  have hdate : ∀ j ≤ n, c.recordsOfDate j = c'.recordsOfDate j := fun j hj =>
    recordsOfDate_exact hp (hs j hj).labels (hs j hj).pending (hs j hj).fields.rho (hg j hj)
  have hT1 (γ : GroupBall d) : c.T1 n γ ↔ c'.T1 n γ := by
    unfold RepairCtx.T1
    constructor <;> intro h j hlo hhi
    · have hj := h j hlo hhi
      simp only [hdate j (by omega)] at hj
      cases c; cases c'; cases hp
      exact hj
    · have hj := h j hlo hhi
      simp only [hdate j (by omega)]
      cases c; cases c'; cases hp
      exact hj
  have hT2 (γ : GroupBall d) := T2_iff hp hω hl hu γ
  have hT3 (γ : GroupBall d) := T3_iff hp hω hl hu γ
  have hgroups : c.groups A n = c'.groups A n := by
    simp only [RepairCtx.groups, RepairCtx.groupInputs,
      RepairCtx.candidates, RepairCtx.candInputs, RepairCtx.cores, RepairCtx.Vetoes,
      RepairCtx.IsBase, RepairCtx.IsLeastBallOf, RepairCtx.cluster, RepairCtx.clusterSet,
      RepairCtx.bRad, RepairCtx.regionAt, RepairCtx.holes,
      coresAfter_exact hp hl, hp, hl]
    cases c; cases c'; cases hp; rfl
  ext γ
  simp only [RepairCtx.admittedWith, mem_ofPred_eq, hgroups, hT1, hT2, hT3]

/-- The active records after output `n` are determined by the prefix (Section 13). -/
theorem RepairCtx.PrefixAEEq.activeAfter_eq {n : ℕ} {c c' : RepairCtx d}
    (h : c.PrefixAEEq n c') : c.activeAfter n = c'.activeAfter n := by
  have hrec : ∀ j ≤ n, c.recordsOfDate j = c'.recordsOfDate j := fun j hj =>
    recordsOfDate_exact h.p (h.st j hj).labels (h.st j hj).pending (h.st j hj).fields.rho
      (h.good j hj)
  induction n with
  | zero => exact hrec 0 le_rfl
  | succ n ih =>
    have h' := h.mono n.le_succ
    have hA := ih h' (fun j hj => hrec j (hj.trans n.le_succ))
    have hAdm := admittedWith_exact h.p h.ω h'.st h'.good (h.upd n n.lt_succ_self)
      (c.activeAfter n)
    rw [RepairCtx.activeAfter, RepairCtx.activeAfter, hrec _ le_rfl, hAdm, hA]

/-- The mask `𝒫_n^-` is determined by the prefix (Section 13). -/
theorem RepairCtx.PrefixAEEq.mask_eq {n : ℕ} {c c' : RepairCtx d}
    (h : c.PrefixAEEq n c') : c.mask n = c'.mask n := by
  simp only [RepairCtx.mask, h.activeAfter_eq, RepairCtx.IsBase,
    RepairCtx.IsLeastBallOf, RepairCtx.cluster, RepairCtx.clusterSet, RepairCtx.bRad,
    RepairCtx.regionAt, RepairCtx.holes, h.p, (h.st n le_rfl).labels]
  have hp := h.p
  cases c; cases c'; cases hp; rfl

/-- The admitted groups are determined by the prefix and the update (Section 13). -/
theorem RepairCtx.PrefixAEEq.admitted_eq {n : ℕ} {c c' : RepairCtx d}
    (h : c.PrefixAEEq n c') (hu : (c.upd n).AEEq (c'.upd n)) :
    c.admitted n = c'.admitted n := by
  unfold RepairCtx.admitted
  rw [← h.activeAfter_eq]
  exact admittedWith_exact h.p h.ω h.st h.good hu _

/-- The new labels are determined by the prefix and the update (Section 13). -/
theorem RepairCtx.PrefixAEEq.newLabels_eq {n : ℕ} {c c' : RepairCtx d}
    (h : c.PrefixAEEq n c') (hu : (c.upd n).AEEq (c'.upd n)) :
    c.newLabels n = c'.newLabels n := by
  simp only [RepairCtx.newLabels, h.admitted_eq hu]

/-- The pending family is determined by the prefix and the update (Section 13). -/
theorem RepairCtx.PrefixAEEq.pendingNext_eq {n : ℕ} {c c' : RepairCtx d}
    (h : c.PrefixAEEq n c') (hu : (c.upd n).AEEq (c'.upd n)) :
    c.pendingNext n = c'.pendingNext n := by
  have hl := (h.st n le_rfl).labels
  simp only [RepairCtx.pendingNext, RepairCtx.continuing, RepairCtx.stays,
    RepairCtx.omissions, RepairCtx.candidates, RepairCtx.candInputs, RepairCtx.cores,
    RepairCtx.Vetoes, RepairCtx.IsBase, RepairCtx.IsLeastBallOf, RepairCtx.cluster,
    RepairCtx.clusterSet, RepairCtx.bRad, RepairCtx.regionAt, RepairCtx.holes,
    coresAfter_exact h.p hl, h.activeAfter_eq, h.admitted_eq hu, hl, h.p]
  have hp := h.p
  cases c; cases c'; cases hp; rfl

end IsotropicDrift.Construction

end
