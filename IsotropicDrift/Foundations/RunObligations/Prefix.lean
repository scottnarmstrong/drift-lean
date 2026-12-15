/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Events

/-! # Prefix dependence of the repair mask (Section 6, Section 13) -/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem recordsOfDate_congr {c c' : RepairCtx d} (hp : c.p = c'.p)
    {j : ℕ} (hs : c.st j = c'.st j) (hg : c.good j = c'.good j) :
    c.recordsOfDate j = c'.recordsOfDate j := by
  ext q
  change (q.date = j ∧ c.IsRecord q) ↔ (q.date = j ∧ c'.IsRecord q)
  by_cases hj : q.date = j
  · simp only [RepairCtx.IsRecord, RepairCtx.IsRawSites, RepairCtx.failureSites,
      RepairCtx.cluster, RepairCtx.clusterSet, RepairCtx.bRad, RepairCtx.aRad,
      RepairCtx.holes, hj, hp, hs, hg]; cases c; cases c'; cases hp; rfl
  · simp only [hj, false_and]

private theorem coresAfter_congr {c c' : RepairCtx d} (hp : c.p = c'.p)
    {n : ℕ} (hs : c.st n = c'.st n) (A : Set (Record d)) (i : ℕ) :
    c.coresAfter A n i = c'.coresAfter A n i := by
  induction i with
  | zero =>
    simp only [RepairCtx.coresAfter, RepairCtx.coreInputs, RepairCtx.IsLeastBallOf,
      RepairCtx.cluster, RepairCtx.clusterSet, RepairCtx.bRad, hp]; cases c; cases c'; cases hp; rfl
  | succ i ih =>
    simp only [RepairCtx.coresAfter, RepairCtx.absorb, ih, hp, hs]

private theorem admittedWith_congr {c c' : RepairCtx d} (hp : c.p = c'.p)
    (hω : c.ω = c'.ω) {n : ℕ} (hs : ∀ j ≤ n, c.st j = c'.st j)
    (hg : ∀ j ≤ n, c.good j = c'.good j) (hu : c.upd n = c'.upd n)
    (A : Set (Record d)) : c.admittedWith A n = c'.admittedWith A n := by
  have hdate : ∀ j ≤ n, c.recordsOfDate j = c'.recordsOfDate j :=
    fun j hj => recordsOfDate_congr hp (hs j hj) (hg j hj)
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
  simp only [RepairCtx.admittedWith, RepairCtx.groups, RepairCtx.groupInputs,
    RepairCtx.candidates, RepairCtx.candInputs, RepairCtx.cores, RepairCtx.Vetoes,
    RepairCtx.IsBase, RepairCtx.IsLeastBallOf, RepairCtx.cluster, RepairCtx.clusterSet,
    RepairCtx.bRad, RepairCtx.regionAt, RepairCtx.holes, RepairCtx.T2, RepairCtx.T3,
    RepairCtx.theta, RepairCtx.phi, RepairCtx.eNew, coresAfter_congr hp (hs n le_rfl),
    hT1, hp, hω, hs n le_rfl, hu]; cases c; cases c'; cases hp; rfl

private theorem activeAfter_congr {c c' : RepairCtx d} (hp : c.p = c'.p)
    (hω : c.ω = c'.ω) {n : ℕ} (hs : ∀ j ≤ n, c.st j = c'.st j)
    (hg : ∀ j ≤ n, c.good j = c'.good j) (hu : ∀ j < n, c.upd j = c'.upd j) :
    c.activeAfter n = c'.activeAfter n := by
  induction n with
  | zero =>
    exact recordsOfDate_congr hp (hs 0 le_rfl) (hg 0 le_rfl)
  | succ n ih =>
    have hA := ih (fun j hj => hs j (by omega)) (fun j hj => hg j (by omega))
      (fun j hj => hu j (by omega))
    have hAdm := admittedWith_congr hp hω (n := n) (fun j hj => hs j (by omega))
      (fun j hj => hg j (by omega)) (hu n (by omega)) (c.activeAfter n)
    rw [RepairCtx.activeAfter, RepairCtx.activeAfter,
      recordsOfDate_congr hp (hs _ le_rfl) (hg _ le_rfl), hAdm, hA]

/-- The mask reads states and events through stage n and updates strictly before n (Section 13). -/
theorem RepairCtx.mask_congr_prefix {c c' : RepairCtx d} (hp : c.p = c'.p)
    (hω : c.ω = c'.ω) {n : ℕ} (hs : ∀ j ≤ n, c.st j = c'.st j)
    (hg : ∀ j ≤ n, c.good j = c'.good j) (hu : ∀ j < n, c.upd j = c'.upd j) :
    c.mask n = c'.mask n := by
  simp only [RepairCtx.mask, activeAfter_congr hp hω hs hg hu, RepairCtx.IsBase,
    RepairCtx.IsLeastBallOf, RepairCtx.cluster, RepairCtx.clusterSet, RepairCtx.bRad,
    RepairCtx.regionAt, RepairCtx.holes, hp, hs n le_rfl]; cases c; cases c'; cases hp; rfl

private theorem good_succ_congr (p : ConstructionParams d) (kit : Kit d) {r r' : Run d}
    (k : ℕ) (hσ : r.sigma k = r'.sigma k) (hσ' : r.sigma (k + 1) = r'.sigma (k + 1))
    (hs : ∀ j ≤ k, r.state j = r'.state j) (hu : ∀ j < k, r.upd j = r'.upd j)
    (hf : r.subResid k = r'.subResid k) (hG : ∀ j ≤ k, good p kit r j = good p kit r' j)
    (z : Fin d → ℤ) (ω : Realization d) :
    good p kit r (k + 1) z ω ↔ good p kit r' (k + 1) z ω := by
  rw [good_succ, good_succ]
  have hC : contrTest p r k (good p kit r k) z ω ↔
      contrTest p r' k (good p kit r' k) z ω := by
    simp only [contrTest, IsStopped, failure, hσ, hσ', hs k le_rfl, hG k le_rfl]
  have hsub (ν : ℕ) :
      substepAt p kit r k ν (fun j _ => good p kit r j) z ω ↔
      substepAt p kit r' k ν (fun j _ => good p kit r' j) z ω := by
    unfold substepAt
    have hm := RepairCtx.mask_congr_prefix
      (c := RepairCtx.ofRun p (fun j w x => if _h : j ≤ k then good p kit r j w x else False) r ω)
      (c' := RepairCtx.ofRun p (fun j w x => if _h : j ≤ k then good p kit r' j w x else False) r' ω)
      (n := k) rfl rfl
      (fun j h => congrFun (hs j (by omega)) ω)
      (fun j h => by simp only [RepairCtx.ofRun, dite_eq_left h, hG j h])
      (fun j h => congrFun (hu j (by omega)) ω)
    rw [hm, hs k le_rfl, hf]
  have hcap : capEvent p r (k + 1) (fun j _ => good p kit r j) z ω ↔
      capEvent p r' (k + 1) (fun j _ => good p kit r' j) z ω := by
    unfold capEvent
    constructor <;> intro h j hjk hage
    · simpa only [failure, hs j (by omega), hG j (by omega)] using h j hjk hage
    · simpa only [failure, hs j (by omega), hG j (by omega)] using h j hjk hage
  simp only [stageTest, hC, hsub, hcap]

/-- The good events through stage n read only the completed coordinates (Section 6). -/
theorem good_congr_prefix (p : ConstructionParams d) (kit : Kit d) {r r' : Run d} {n : ℕ}
    (hσ : ∀ j ≤ n, r.sigma j = r'.sigma j)
    (hs : ∀ j ≤ n, r.state j = r'.state j)
    (hu : ∀ j < n, r.upd j = r'.upd j)
    (hf : ∀ j < n, r.subResid j = r'.subResid j) :
    ∀ j ≤ n, good p kit r j = good p kit r' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero =>
      rw [good_zero, good_zero]
      funext z ω
      simp only [stageZeroGood, hσ 0 hj]
    | succ k =>
      have hk : k ≤ n := by omega
      have hkn : k < n := by omega
      have hG : ∀ j ≤ k, good p kit r j = good p kit r' j :=
        fun j h => ih j (by omega) (by omega)
      funext z ω
      exact propext (good_succ_congr p kit k (hσ k hk) (hσ (k + 1) hj)
        (fun j h => hs j (by omega)) (fun j h => hu j (by omega)) (hf k hkn) hG z ω)

private theorem pendingNext_congr {c c' : RepairCtx d} (hp : c.p = c'.p) {n : ℕ}
    (hstn : c.st n = c'.st n) (hA : c.activeAfter n = c'.activeAfter n)
    (hAdm : c.admitted n = c'.admitted n) : c.pendingNext n = c'.pendingNext n := by
    simp only [RepairCtx.pendingNext, RepairCtx.continuing, RepairCtx.stays,
      RepairCtx.omissions, RepairCtx.candidates, RepairCtx.candInputs, RepairCtx.cores,
      RepairCtx.Vetoes, RepairCtx.IsBase, RepairCtx.IsLeastBallOf, RepairCtx.cluster,
      RepairCtx.clusterSet, RepairCtx.bRad, RepairCtx.regionAt, RepairCtx.holes,
      coresAfter_congr (c := c) (c' := c') hp hstn, hA, hAdm, hstn, hp]
    cases c; cases c'; cases hp; rfl

private theorem installRel_congr {c c' : RepairCtx d} (hp : c.p = c'.p) (hω : c.ω = c'.ω)
    {n : ℕ} (hstn : c.st n = c'.st n) (hup : c.upd n = c'.upd n)
    (hAdm : c.admitted n = c'.admitted n) (hlabels : c.newLabels n = c'.newLabels n)
    (kit : Kit d) (F : FieldPair d) : c.InstallRel kit n F ↔ c'.InstallRel kit n F := by
  have hz (γ : GroupBall d) : c.zeta n γ = c'.zeta n γ := by
    funext x
    simp only [RepairCtx.zeta, hstn]
    cases c; cases c'; cases hp; cases hω; rfl
  have hc (γ : GroupBall d) (w : InstallWitness d) : c.current n γ w = c'.current n γ w := by
    funext x
    simp only [RepairCtx.current, RepairCtx.aNew, RepairCtx.eNew, RepairCtx.theta, RepairCtx.phi, hstn, hup]
    cases c; cases c'; cases hp; cases hω; rfl
  simp only [RepairCtx.InstallRel, RepairCtx.IsWitness, RepairCtx.IsUnitSolution,
      RepairCtx.aNew, RepairCtx.eNew, RepairCtx.theta, RepairCtx.phi, hz,
      RepairCtx.gAll, RepairCtx.hAddAll, RepairCtx.gGroup, RepairCtx.haddGroup,
      RepairCtx.pGroup, hc, RepairCtx.nextLabels, hstn, hup, hAdm, hlabels]
  cases c; cases c'; cases hp; cases hω; rfl

private theorem stepRel_congr_of_good (p : ConstructionParams d) (kit : Kit d) {r r' : Run d}
    {G G' : ℕ → (Fin d → ℤ) → Realization d → Prop} {n : ℕ}
    (hσ : r.sigma n = r'.sigma n)
    (hs : ∀ j ≤ n, r.state j = r'.state j) (hs' : r.state (n + 1) = r'.state (n + 1))
    (hu : ∀ j ≤ n, r.upd j = r'.upd j) (hf : r.subResid n = r'.subResid n)
    (hgood : ∀ j ≤ n, G j = G' j) (ω : Realization d) :
    stepRel p kit G r n ω ↔ stepRel p kit G' r' n ω := by
  let c := RepairCtx.ofRun p G r ω
  let c' := RepairCtx.ofRun p G' r' ω
  have hst : ∀ j ≤ n, c.st j = c'.st j := fun j hj => congrFun (hs j hj) ω
  have hG : ∀ j ≤ n, c.good j = c'.good j := fun j hj =>
    congrArg (fun g => fun w => g w ω) (hgood j hj)
  have hup : c.upd n = c'.upd n := congrFun (hu n le_rfl) ω
  have hold : ∀ j < n, c.upd j = c'.upd j := fun j hj => congrFun (hu j hj.le) ω
  have hA := activeAfter_congr (c := c) (c' := c') rfl rfl hst hG hold
  have hAdm : c.admitted n = c'.admitted n := by
    unfold RepairCtx.admitted
    rw [admittedWith_congr (c := c) (c' := c') rfl rfl hst hG hup, hA]
  have hstn := hst n le_rfl
  have hnext := congrFun hs' ω
  have hmask := RepairCtx.mask_congr_prefix (c := c) (c' := c') rfl rfl hst hG hold
  have hlabels : c.newLabels n = c'.newLabels n := by
    simp only [RepairCtx.newLabels, hAdm]
  have hpend := pendingNext_congr (c := c) (c' := c') rfl hstn hA hAdm
  have hi := installRel_congr (c := c) (c' := c') rfl rfl hstn hup hAdm hlabels kit
  change (UpdateRel p kit n (r.sigma n) (c.mask n) (r.state n ω) ω (r.upd n ω)
      (r.subResid n ω) ∧ (r.state (n + 1) ω).labels = (r.state n ω).labels ∪ c.newLabels n ∧
      (r.state (n + 1) ω).pending = c.pendingNext n ∧
      c.InstallRel kit n (r.state (n + 1) ω).fields) ↔
    (UpdateRel p kit n (r'.sigma n) (c'.mask n) (r'.state n ω) ω (r'.upd n ω)
      (r'.subResid n ω) ∧ (r'.state (n + 1) ω).labels = (r'.state n ω).labels ∪ c'.newLabels n ∧
      (r'.state (n + 1) ω).pending = c'.pendingNext n ∧
      c'.InstallRel kit n (r'.state (n + 1) ω).fields)
  rw [hσ, hmask, hs n le_rfl, hu n le_rfl, hf, hnext, hlabels, hpend, hi]

/-- Agreement through stage N preserves each completed step n < N (Section 6, Section 13). -/
theorem stepRel_congr_prefix (p : ConstructionParams d) (kit : Kit d) {r r' : Run d}
    {N n : ℕ} (hn : n < N)
    (hσ : ∀ j ≤ N, r.sigma j = r'.sigma j)
    (hs : ∀ j ≤ N, r.state j = r'.state j)
    (hu : ∀ j < N, r.upd j = r'.upd j)
    (hf : ∀ j < N, r.subResid j = r'.subResid j) (ω : Realization d) :
    stepRel p kit (good p kit r) r n ω ↔ stepRel p kit (good p kit r') r' n ω :=
  stepRel_congr_of_good p kit (hσ n hn.le)
    (fun j hj => hs j (hj.trans hn.le)) (hs (n + 1) hn)
    (fun j hj => hu j (hj.trans_lt hn)) (hf n hn)
    (fun j hj => good_congr_prefix p kit hσ hs hu hf j (hj.trans hn.le)) ω

end IsotropicDrift.Construction

end
