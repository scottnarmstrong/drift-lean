/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StageGeometry
import IsotropicDrift.Proofs.Excess.OwnerCount
import IsotropicDrift.Proofs.Excess.MarkedDistance
import IsotropicDrift.Proofs.Excess.RecordEnclosure
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.Data.Set.Card.Arithmetic
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # The owners, the seed and the volume of `F` at one step (Section 12) -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B cNext : ℝ}

/-- The scale conditions of the seed construction. -/
structure SeedConstants (p : ConstructionParams d) (A : ℝ) : Prop where
  twenty : 120 ≤ A
  owner : 3.2 * 262 * Real.sqrt d * capConst p ^ 1 ≤ A

theorem bRad_pos (hd : 3 ≤ d) (h : ℕ) :
    0 < (RepairCtx.ofRun p (good p kit run) run ω).bRad h := by
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  exact mul_pos (mul_pos (by norm_num) hs) (scale_r_pos p.S h)

theorem rBar_pos (p : ConstructionParams d) (n : ℕ) : 0 < rBar p n :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos (scale_r_pos p.S n) _)

/-- Every pending entry of `𝒫_s`, `s ∈ {n, n+1}`, is an entry of step `s - 1`. -/
theorem StageData.pending_step (D : StageData p kit P X run ω n z Cu CI) {s : ℕ}
    (hs : s = n ∨ s = n + 1) {e : PendingEntry d} (he : e ∈ (run.state s ω).pending) :
    ∃ m, s = m + 1 ∧ (m = n ∨ m + 1 = n) ∧
      e ∈ (RepairCtx.ofRun p (good p kit run) run ω).pendingNext m := by
  rcases hs with rfl | rfl
  swap
  · exact ⟨n, rfl, Or.inl rfl, D.step_pending le_rfl ▸ he⟩
  cases s with
  | zero =>
    rw [D.isRun.state_zero ω] at he
    exact he.elim
  | succ m => exact ⟨m, rfl, Or.inr rfl, D.step_pending (Nat.le_succ m) ▸ he⟩

/-- The data of an entry of `𝒫_s` whose region meets `Q̄`. -/
theorem StageData.entry_data (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hA : SeedConstants p A) {Q : Set (Vec d)}
    (hQ : Q ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    {s : ℕ} (hs : s = n ∨ s = n + 1) {e : PendingEntry d} (he : e ∈ (run.state s ω).pending)
    (hmeet : (region (holes p (run.state s ω).labels) (eBall e.baseCenter e.baseRadius) ∩
      closure Q).Nonempty) :
    (RepairCtx.ofRun p (good p kit run) run ω).IsRecord e.owner ∧ e.owner.date < s ∧
      s < e.owner.date + 9 ∧
      (∃ x ∈ e.owner.sites, ∃ w : Fin d → ℤ, (∀ i, |x i - (w i : ℝ)| ≤ 1 / 2) ∧
        latticePoint w ∈ cube (latticePoint z) (59 * p.S.r (n + 1))) ∧
      ∃ (y : Vec d) (r : ℝ),
        (RepairCtx.ofRun p (good p kit run) run ω).IsLeastBallOf e.owner y r ∧
        region (holes p (run.state s ω).labels) (eBall e.baseCenter e.baseRadius) ⊆
          closedEBall y (2.2 * (RepairCtx.ofRun p (good p kit run) run ω).aRad e.owner.date +
            40 * rBar p n) := by
  obtain ⟨m, rfl, hm, hem⟩ := D.pending_step hs he
  have hmn : m ≤ n := by omega
  obtain ⟨ρ, _, hcand⟩ := D.candidates m hm
  have hdate : e.owner.date ≤ m := by
    have h : (RepairCtx.ofRun p (good p kit run) run ω).IsRecord e.owner ∧
        e.owner.date ≤ m ∧ m + 1 < e.owner.date + 9 ∧ _ :=
      pending_region_subset_owner_ball _ m (b := rBar p n) (rBar_pos p n).le
        (fun h => bRad_pos hd h) (fun s' hs' h' hh' => by
          have hsle : s' ≤ n + 1 := by
            rcases hs' with rfl | rfl <;> omega
          exact D.hole_bounds hS hG hsle hh')
        (fun h9 α hα => (hcand h9 α hα).2.1) hem
    exact h.2.1
  have hsmall := scale_owner_room hd hS hA.twenty hA.owner (h := e.owner.date) (n := n)
    (by omega)
  obtain ⟨h1, h2, h3, h4, y, r, h5, h6⟩ := owner_data_of_meets
    (RepairCtx.ofRun p (good p kit run) run ω) m (b := rBar p n) (T := p.S.r (n + 1))
    (rBar_pos p n).le (fun h => bRad_pos hd h) (fun s' hs' h' hh' => by
      have hsle : s' ≤ n + 1 := by
        rcases hs' with rfl | rfl <;> omega
      exact D.hole_bounds hS hG hsle hh')
    (fun h9 α hα => (hcand h9 α hα).2.1) hem (z := z) hsmall hQ hmeet
  exact ⟨h1, Nat.lt_succ_of_le h2, h3, h4, y, r, h5, h6⟩

/-- Step 1(d): the owners of the entries meeting `Q̄` are at most `9 N`. -/
theorem StageData.exists_owners (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hA : SeedConstants p A) {Q : Set (Vec d)}
    (hQ : Q ⊆ cube (latticePoint z) (4 * p.S.r (n + 1))) :
    ∃ (O : Finset (Record d)) (c : Record d → Vec d), O.card ≤ 9 * p.S.capN (n + 8) ∧
      ∀ s : ℕ, (s = n ∨ s = n + 1) → ∀ e ∈ (run.state s ω).pending,
        (region (holes p (run.state s ω).labels) (eBall e.baseCenter e.baseRadius) ∩
          closure Q).Nonempty →
        e.owner ∈ O ∧ e.owner.date < s ∧ s < e.owner.date + 9 ∧
          closure (region (holes p (run.state s ω).labels)
              (eBall e.baseCenter e.baseRadius)) ⊆
            closedEBall (c e.owner) (2.2 *
              (RepairCtx.ofRun p (good p kit run) run ω).aRad e.owner.date +
                40 * rBar p n) := by
  classical
  let Q' : Set (Record d) := {q | ∃ s : ℕ, (s = n ∨ s = n + 1) ∧
    ∃ e ∈ (run.state s ω).pending,
      (region (holes p (run.state s ω).labels) (eBall e.baseCenter e.baseRadius) ∩
        closure Q).Nonempty ∧ e.owner = q}
  have hA20 : 20 ≤ A := by linarith only [hA.twenty]
  have hcard : Q'.encard ≤ ((9 * p.S.capN (n + 8) : ℕ) : ℕ∞) := by
    have hcap := ((good_succ p kit run n z ω).mp D.good_next).2.2
    refine encard_owners_le (by omega) (excess_scale_m_mono p.S) hcap
      (fun h hh h' hh' => D.hole_small hd hG hS hA20 (Nat.le_succ_of_le hh) hh') ?_
    rintro q ⟨s, hs, e, he, hmeet, rfl⟩
    obtain ⟨h1, h2, h3, h4, _⟩ := D.entry_data hd hG hS hA hQ hs he hmeet
    have hle : e.owner.date ≤ n := by omega
    refine ⟨hle, ?_, h1.1, h4⟩
    by_cases h : n + 1 ≤ e.owner.date + 9
    · exact h
    · omega
  have hfin : Q'.Finite := finite_of_encard_le_coe hcard
  have hcenter : ∀ q : Record d, ∃ y : Vec d, q ∈ Q' → ∀ (y' : Vec d) (r : ℝ),
      (RepairCtx.ofRun p (good p kit run) run ω).IsLeastBallOf q y' r → y' = y := by
    intro q
    by_cases hq : q ∈ Q'
    swap
    · exact ⟨0, fun h => (hq h).elim⟩
    obtain ⟨s, hs, e, he, hmeet, rfl⟩ := hq
    obtain ⟨h1, _, _, _, y, r, h5, _⟩ := D.entry_data hd hG hS hA hQ hs he hmeet
    refine ⟨y, fun _ y' r' h' => ?_⟩
    obtain ⟨x, _, hsites⟩ := h1.1
    have hx : x ∈ (e.owner.sites : Set (Vec d)) := hsites.symm ▸ Relation.ReflTransGen.refl
    have hxc : x ∈ (RepairCtx.ofRun p (good p kit run) run ω).cluster e.owner := by
      refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
      change vecEuclideanNorm (x - x) <
        (RepairCtx.ofRun p (good p kit run) run ω).bRad e.owner.date
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact bRad_pos hd _
    have hbd : Bornology.IsBounded
        ((RepairCtx.ofRun p (good p kit run) run ω).cluster e.owner) := by
      refine (Metric.isBounded_closedBall (x := x)
        (r := (RepairCtx.ofRun p (good p kit run) run ω).aRad e.owner.date)).subset
        fun u hu => ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans (h1.2 u hu x hxc)
    have huniq := (minEnclosingBall_existsUnique _ ⟨x, hxc⟩ hbd).unique h' h5
    exact congrArg Prod.fst huniq
  choose c hc using hcenter
  refine ⟨hfin.toFinset, c, ?_, fun s hs e he hmeet => ?_⟩
  · rw [hfin.encard_eq_coe_toFinset_card] at hcard
    exact_mod_cast hcard
  have hq : e.owner ∈ Q' := ⟨s, hs, e, he, hmeet, rfl⟩
  obtain ⟨_, h2, h3, _, y, r, h5, h6⟩ := D.entry_data hd hG hS hA hQ hs he hmeet
  refine ⟨hfin.mem_toFinset.mpr hq, h2, h3, ?_⟩
  rw [← hc e.owner hq y r h5]
  exact closure_minimal h6 (isClosed_Iic.preimage
    (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)))

/-- Section 12: only finitely many entries of `𝒫_s` have regions meeting `Q̄`. -/
theorem StageData.finite_meeting (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hA : SeedConstants p A) {Q : Set (Vec d)} (hQb : Bornology.IsBounded Q)
    (hQ : Q ⊆ cube (latticePoint z) (4 * p.S.r (n + 1))) {s : ℕ} (hs : s = n ∨ s = n + 1) :
    {e ∈ (run.state s ω).pending |
      (region (holes p (run.state s ω).labels) (eBall e.baseCenter e.baseRadius) ∩
        closure Q).Nonempty}.Finite := by
  classical
  obtain ⟨O, c, _, hO⟩ := D.exists_owners hd hG hS hA hQ
  cases s with
  | zero =>
    refine finite_empty.subset fun e he => ?_
    have h := he.1
    rw [D.isRun.state_zero ω] at h
    exact h.elim
  | succ m =>
    have hm : m = n ∨ m + 1 = n := by omega
    have hmn : m ≤ n := by omega
    obtain ⟨ρ, hρ, hcand⟩ := D.candidates m hm
    let R := fun q : Record d => 2.2 *
      (RepairCtx.ofRun p (good p kit run) run ω).aRad q.date + 40 * rBar p n
    obtain ⟨M, hM⟩ := hQb.closure.subset_closedBall (0 : Vec d)
    let U : Set (Vec d) := ⋃ q ∈ O, Metric.closedBall (0 : Vec d) (M + 2 * R q)
    have hU : Bornology.IsBounded U :=
      (Bornology.isBounded_biUnion O.finite_toSet).mpr fun _ _ => Metric.isBounded_closedBall
    have hrec : ∀ e ∈ (RepairCtx.ofRun p (good p kit run) run ω).pendingNext m,
        (RepairCtx.ofRun p (good p kit run) run ω).IsRecord e.owner := by
      intro e he
      exact (pending_region_subset_owner_ball _ m (b := rBar p n) (rBar_pos p n).le
        (fun h => bRad_pos hd h) (fun s' hs' h' hh' => by
          have hsle : s' ≤ n + 1 := by
            rcases hs' with rfl | rfl <;> omega
          exact D.hole_bounds hS hG hsle hh')
        (fun h9 α hα => (hcand h9 α hα).2.1) he).1
    refine (finite_pendingNext_of_owner (RepairCtx.ofRun p (good p kit run) run ω) m hρ
      hcand (fun h => bRad_pos hd h) hrec O.finite_toSet hU).subset ?_
    rintro e ⟨he, hmeet⟩
    have hem : e ∈ (RepairCtx.ofRun p (good p kit run) run ω).pendingNext m :=
      D.step_pending hmn ▸ he
    obtain ⟨hown, _, _, hsub⟩ := hO (m + 1) hs e he hmeet
    refine ⟨hem, hown, fun hk => mem_iUnion₂.mpr ⟨e.owner, hown, ?_⟩⟩
    have hbase := baseCenter_mem_region_of_omit _ m hρ hcand hem hk
      (holes p (run.state (m + 1) ω).labels)
    obtain ⟨v, hv, hvQ⟩ := hmeet
    have h1 : vecEuclideanNorm (e.baseCenter - c e.owner) ≤ R e.owner :=
      hsub (subset_closure hbase)
    have h2 : vecEuclideanNorm (v - c e.owner) ≤ R e.owner := hsub (subset_closure hv)
    have h3 : dist e.baseCenter (c e.owner) ≤ R e.owner := by
      rw [dist_eq_norm]; exact (norm_le_vecEuclideanNorm _).trans h1
    have h4 : dist v (c e.owner) ≤ R e.owner := by
      rw [dist_eq_norm]; exact (norm_le_vecEuclideanNorm _).trans h2
    have h5 := Metric.mem_closedBall.mp (hM hvQ)
    have h6 := dist_triangle e.baseCenter (c e.owner) 0
    have h7 := dist_triangle (c e.owner) v 0
    rw [dist_comm (c e.owner) v] at h7
    exact Metric.mem_closedBall.mpr (by linarith only [h3, h4, h5, h6, h7])

/-- The seed of Step 2 is closed. -/
theorem StageData.isClosed_stepSeed (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hA : SeedConstants p A) {Q : Set (Vec d)} (hQb : Bornology.IsBounded Q)
    (hQ : Q ⊆ cube (latticePoint z) (4 * p.S.r (n + 1))) (w : ℝ) :
    IsClosed (stepSeed p n Q w (run.state n ω) (run.state (n + 1) ω)) := by
  refine (((isClosed_seedStrip Q w).union (isClosed_seedRegions _ _ _
    (D.finite_meeting hd hG hS hA hQb hQ (Or.inl rfl)))).union (isClosed_seedRegions _ _ _
    (D.finite_meeting hd hG hS hA hQb hQ (Or.inr rfl)))).union ?_
  refine isClosed_seedLabelBalls (M := 12 * rBar p n) D.admissible.1.2 fun β hβ _ => ?_
  exact mul_le_mul_of_nonneg_left (D.radius_le hS hβ).2 (by norm_num)

private theorem finite_new_labels (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (y : Vec d) :
    let T := p.S.r (n + 1)
    ∃ Bf : Finset (Label d), Bf.card ≤ 3 ^ d * (105 * p.S.capN (n + 8)) ∧
      ∀ β ∈ (run.state (n + 1) ω).labels, β.generation = n + 1 → β.center ∈ cube y (2 * T) →
        β ∈ Bf := by
  intro T
  have hT : 0 < T := scale_r_pos p.S _
  classical
  let J : Finset (Fin d → Fin 3) := Finset.univ
  let yj (j : Fin d → Fin 3) : Vec d := fun i => y i + (((j i : ℕ) : ℝ) - 1) * (2 * T / 3)
  let U (j : Fin d → Fin 3) : Set (Label d) :=
    {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1 ∧ β.center ∈ cube (yj j) T}
  have hU (j : Fin d → Fin 3) :
      (U j).encard ≤ ((5 * (20 + p.S.capN (n + 1 + 3)) : ℕ) : ℕ∞) := D.count (n + 1) (yj j)
  have hUfin (j : Fin d → Fin 3) : (U j).Finite := finite_of_encard_le_coe (hU j)
  have hfin : (⋃ j, U j).Finite := finite_iUnion hUfin
  refine ⟨hfin.toFinset, ?_, fun β hβ hg hc => ?_⟩
  · have hN : 1 ≤ p.S.capN (n + 8) := capN_pos hd p.S (n + 8)
    have hmono : p.S.capN (n + 1 + 3) ≤ p.S.capN (n + 8) :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left
        (by exact_mod_cast excess_scale_m_mono p.S (show n + 1 + 3 + 1 ≤ n + 8 + 1 by omega))
        (cSharp_nonneg p))
    have h1 : (⋃ j, U j).encard ≤ ((3 ^ d * (105 * p.S.capN (n + 8)) : ℕ) : ℕ∞) := by
      have h2 : (⋃ j, U j) = ⋃ j ∈ J, U j := by simp only [J, Finset.mem_univ, iUnion_true]
      rw [h2]
      refine (J.set_encard_biUnion_le U).trans ?_
      refine (Finset.sum_le_sum fun j _ => (hU j).trans
        (show ((5 * (20 + p.S.capN (n + 1 + 3)) : ℕ) : ℕ∞) ≤
          ((105 * p.S.capN (n + 8) : ℕ) : ℕ∞) by exact_mod_cast (by omega))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [J, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
        le_refl]
    rw [hfin.encard_eq_coe_toFinset_card] at h1
    exact_mod_cast h1
  · refine hfin.mem_toFinset.mpr ?_
    have hj : ∀ i, ∃ j : Fin 3, β.center i ∈ Ioo (y i + (((j : ℕ) : ℝ) - 1) * (2 * T / 3) - T / 2)
        (y i + (((j : ℕ) : ℝ) - 1) * (2 * T / 3) + T / 2) := by
      intro i
      have h := hc i (mem_univ i)
      change β.center i ∈ Ioo (y i - 2 * T / 2) (y i + 2 * T / 2) at h
      by_cases h1 : β.center i < y i - T / 3
      · refine ⟨0, ?_⟩
        norm_num
        constructor <;> linarith only [h.1, h1, hT]
      by_cases h2 : β.center i < y i + T / 3
      · refine ⟨1, ?_⟩
        norm_num
        constructor <;> linarith only [h1, h2, hT]
      · refine ⟨2, ?_⟩
        norm_num
        constructor <;> linarith only [h.2, h2, hT]
    choose j hj using hj
    exact mem_iUnion.mpr ⟨j, hβ, hg, fun i _ => hj i⟩

/-- Section 12: the volume of `F = F(Σ) ∩ Q̄`, given that each pending entry meeting `Q̄`
either stays near the boundary or belongs to one of the owners in `O` with a region in a ball of
radius `R`. -/
theorem StageData.volume_marked_le (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hS : StageScales p.S A B p.E.cDepth cNext) (hmk : 216 ≤ A) (hw114 : 114 ≤ A)
    {y : Vec d} {ℓ R : ℝ} (hℓ : 0 < ℓ) (hℓT : ℓ ≤ p.S.r (n + 1)) (hR : 0 ≤ R)
    (h5 : 5 * stripW p n ≤ ℓ) {ι : Type*} (O : Finset ι) (c : ι → Vec d)
    (hcover : ∀ s : ℕ, (s = n ∨ s = n + 1) → ∀ e ∈ (run.state s ω).pending,
      (region (holes p (run.state s ω).labels) (eBall e.baseCenter e.baseRadius) ∩
        closure (cube y ℓ)).Nonempty →
      ∀ u ∈ closure (region (holes p (run.state s ω).labels)
          (eBall e.baseCenter e.baseRadius)),
        (∃ x ∈ closure (cube y ℓ), vecEuclideanNorm (x - u) ≤ 38 * rBar p n) →
        eucInfDist u (frontier (cube y ℓ)) ≤ ENNReal.ofReal (stripW p n) ∨
          ∃ i ∈ O, vecEuclideanNorm (u - c i) ≤ R) :
    volume (markedClosure (run.state (n + 1) ω).labels (n + 1)
          (stepSeed p n (cube y ℓ) (stripW p n) (run.state n ω) (run.state (n + 1) ω)) ∩
        closure (cube y ℓ)) ≤
      ENNReal.ofReal ((5 * d * stripW p n / ℓ + O.card * (2 * (R + 38 * rBar p n) / ℓ) ^ d +
        (3 ^ d * (105 * p.S.capN (n + 8)) : ℕ) * (100 * rBar p n / ℓ) ^ d) * ℓ ^ d) := by
  classical
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hτm : p.K.tau p.α ≤ 1 / 128 := (p.K.tau_bounds (α := p.α)).1
  have hb := rBar_pos p n
  have hr0 := scale_r_pos p.S n
  have hw : 0 < stripW p n := Real.rpow_pos_of_pos hr0 _
  have hbw : 38 * rBar p n ≤ stripW p n := by
    have h114 : 114 ≤ p.S.r n ^ (0.01 * p.K.tau p.α) :=
      scale_const_le hS n hw114 (tau_div_le hd hτ.le (by linarith only [hτ]))
    have h := mul_le_mul_of_nonneg_right h114
      (Real.rpow_nonneg hr0.le (1 - 1.75 * p.K.tau p.α))
    rw [← Real.rpow_add hr0, show 0.01 * p.K.tau p.α + (1 - 1.75 * p.K.tau p.α) =
      1 - 1.74 * p.K.tau p.α by ring] at h
    unfold rBar stripW
    linarith only [h]
  have hbase : 216 ≤ p.S.r 0 ^ (p.K.tau p.α / 4) :=
    scale_const_le hS 0 hmk (tau_div_le hd hτ.le (by linarith only [hτ]))
  have hT : 100 * rBar p n < p.S.r (n + 1) := by
    have h1 := h5.trans hℓT
    linarith only [h1, hbw, hb]
  obtain ⟨Bf, hBcard, hBmem⟩ := finite_new_labels D hd y
  have h := volume_le_of_near_seed y hℓ hw h5 hb.le hR hbw O c Bf
    (F := markedClosure (run.state (n + 1) ω).labels (n + 1)
        (stepSeed p n (cube y ℓ) (stripW p n) (run.state n ω) (run.state (n + 1) ω)) ∩
      closure (cube y ℓ)) inter_subset_right ?_
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hℓ.le _)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hBcard) ?_)
    exact pow_nonneg (div_nonneg (by linarith only [hb]) hℓ.le) _
  rintro x ⟨hxF, hxQ⟩
  obtain ⟨u, hu, hxu⟩ := exists_seed_near_markedClosure hS.base hbase D.admissible _ hxF hb
  have hxu' : vecEuclideanNorm (x - u) ≤ 38 * rBar p n := by
    change vecEuclideanNorm (x - u) < 37 * rBar p n + rBar p n at hxu
    linarith only [hxu]
  refine ⟨u, hxu', ?_⟩
  have hreg : ∀ s : ℕ, (s = n ∨ s = n + 1) →
      u ∈ seedRegions (holes p (run.state s ω).labels) (run.state s ω).pending (cube y ℓ) →
      eucInfDist u (frontier (cube y ℓ)) ≤ ENNReal.ofReal (stripW p n) ∨
        ∃ i ∈ O, vecEuclideanNorm (u - c i) ≤ R := by
    intro s hs h
    obtain ⟨e, h⟩ := mem_iUnion.mp h
    obtain ⟨he, h⟩ := mem_iUnion.mp h
    obtain ⟨hmeet, h⟩ := mem_iUnion.mp h
    exact hcover s hs e he hmeet u h ⟨x, hxQ, hxu'⟩
  rcases hu with ((hu | hu) | hu) | hu
  · exact Or.inl hu.2
  · exact (hreg n (Or.inl rfl) hu).imp id Or.inl
  · exact (hreg (n + 1) (Or.inr rfl) hu).imp id Or.inl
  · obtain ⟨β, hu⟩ := mem_iUnion.mp hu
    obtain ⟨⟨hβ, hg⟩, hu⟩ := mem_iUnion.mp hu
    have h12 : vecEuclideanNorm (u - β.center) ≤ 12 * rBar p n :=
      hu.trans (mul_le_mul_of_nonneg_left (D.radius_le hS hβ).2 (by norm_num))
    refine Or.inr (Or.inr ⟨β, hBmem β hβ hg fun i _ => ?_, h12⟩)
    have hco (a a' : Vec d) : |a i - a' i| ≤ vecEuclideanNorm (a - a') := by
      have h1 := norm_le_pi_norm (a - a') i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (norm_le_vecEuclideanNorm _)
    have hxy : |x i - y i| ≤ ℓ / 2 := by
      have hcl : closure (cube y ℓ) ⊆ {a : Vec d | |a i - y i| ≤ ℓ / 2} := by
        refine closure_minimal (fun a ha => ?_)
          (isClosed_le (((continuous_apply i).sub continuous_const).abs) continuous_const)
        obtain ⟨h1, h2⟩ := mem_Ioo.mp (ha i (mem_univ i))
        change |a i - y i| ≤ ℓ / 2
        rw [abs_le]
        constructor <;> linarith only [h1, h2]
      exact hcl hxQ
    have h1 := (hco x u).trans hxu'
    have h2 := (hco u β.center).trans h12
    have t2 := abs_sub_le (β.center i) (u i) (y i)
    have t3 := abs_sub_le (u i) (x i) (y i)
    rw [abs_sub_comm (β.center i) (u i)] at t2
    rw [abs_sub_comm (u i) (x i)] at t3
    have hfin : |β.center i - y i| < 2 * p.S.r (n + 1) / 2 := by
      linarith only [t2, t3, h1, h2, hxy, hT, hℓT]
    obtain ⟨k1, k2⟩ := abs_lt.mp hfin
    exact mem_Ioo.mpr ⟨by linarith only [k1], by linarith only [k2]⟩

end IsotropicDrift.Construction

end
