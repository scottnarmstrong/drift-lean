/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Excess.ContinuingGeometry
import IsotropicDrift.Proofs.Excess.FailureCover
import IsotropicDrift.Proofs.Excess.StageInput
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Basic

/-! # The stage-`n` input for part (ii) of the excess proposition (Section 12) -/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem side_le_stage (p : ConstructionParams d) {n k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ 2) : p.rShifted (n + 3 - k) ≤ p.S.r n := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · rw [show n + 3 - 1 = n + 2 by omega]
    exact le_rfl
  cases n with
  | zero =>
    change (3 : ℝ) ^ p.S.mShifted 1 ≤ 3 ^ p.S.mShifted 2
    rw [mShifted_eq_exponent, mShifted_eq_exponent]
    exact pow_le_pow_right₀ (by norm_num)
      ((Scales.exponent_strictMono (hierarchy_tau_pos p.S.one_lt_alpha)
        p.S.one_le_mBase).monotone (by decide))
  | succ m =>
    rw [show m + 1 + 3 - 2 = m + 2 by omega]
    exact holeScale_radius_mono p.S (Nat.le_succ m)

private theorem cube_subset_failure_ball (c : RepairCtx d) (hd : 0 < d)
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hRle : R ≤ c.p.S.r n) (y : Vec d) :
    cube y R ⊆ eBall y (c.bRad n) := by
  intro x hx
  rw [Foundations.PoincareForms.cube_eq_metric_ball y hR, Metric.mem_ball, dist_eq_norm] at hx
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hr : 0 < c.p.S.r n := by unfold ScaleParameters.r; positivity
  change vecEuclideanNorm (x - y) < 66 * Real.sqrt (d : ℝ) * c.p.S.r n
  calc
    _ ≤ Real.sqrt (d : ℝ) * ‖x - y‖ := vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    _ < Real.sqrt (d : ℝ) * (R / 2) := mul_lt_mul_of_pos_left hx hs
    _ ≤ Real.sqrt (d : ℝ) * (c.p.S.r n / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRle (by norm_num)) hs.le
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_assoc]
      exact div_le_self (mul_nonneg hs.le hr.le) (by norm_num) |>.trans
        (le_mul_of_one_le_left (mul_nonneg hs.le hr.le) (by norm_num))

private theorem mem_continuingMaterial_of_base_mem {D : Set (Hole d)}
    {Pend : Set (PendingEntry d)} {j : ℤ} {e : PendingEntry d} (he : e ∈ Pend)
    (hc : e.kind = PendingKind.cont) (hd : j ≤ (e.owner.date : ℤ))
    {x : Vec d} (hx : x ∈ eBall e.baseCenter e.baseRadius) :
    x ∈ continuingMaterial D Pend j :=
  mem_iUnion₂.mpr ⟨e, he, mem_iUnion.mpr ⟨⟨hc, hd⟩, Or.inl hx⟩⟩

/-- Step 5's stage-`n` input, with the local diameter estimate of `p.records`(ii)
and the old-hole radius estimate of Step 1(a),(c). -/
theorem previous_side_excess_of_disjoint {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    {run : Run d} {n k : ℕ} (hd : 0 < d) (hRun : IsRunUpTo p kit P X run (n + 1))
    (hInd : InductionHypothesis p kit P X run n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2)
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) {y : Fin d → ℤ}
    (hroot : ∀ D ∈ holes p (run.state n ω).labels,
      ∃ β ∈ (run.state n ω).labels, D.rootCenter = β.center)
    (hdiam : ∀ S : Set (Vec d), (RepairCtx.ofRun p (good p kit run) run ω).IsRawSites n S →
      latticePoint y ∈ S → ∀ u ∈ (RepairCtx.ofRun p (good p kit run) run ω).clusterSet n S,
        ∀ v ∈ (RepairCtx.ofRun p (good p kit run) run ω).clusterSet n S,
          vecEuclideanNorm (u - v) ≤ (RepairCtx.ofRun p (good p kit run) run ω).aRad n)
    (hM : ∃ M : ℝ, 0 ≤ M ∧
      2.86 * M ≤ 0.01 * (RepairCtx.ofRun p (good p kit run) run ω).bRad (n - 1) ∧
      ∀ D ∈ holes p (run.state n ω).labels, D.rootRadius ≤ M ∧
        D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hdisj : Disjoint (cube (latticePoint y) (p.rShifted (n + 3 - k)))
      (continuingMaterial (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω).pending
        (((n + 1 : ℕ) : ℤ) - k))) :
    ExcessAtMost (cube (latticePoint y) (p.rShifted (n + 3 - k)))
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
        (cube (latticePoint y) (p.rShifted (n + 3 - k))))
      (run.sigma n) (p.epsLadder n (k - 1)) := by
  let c := RepairCtx.ofRun p (good p kit run) run ω
  let R := p.rShifted (n + 3 - k)
  let Q := cube (latticePoint y) R
  let j : ℤ := ((n + 1 : ℕ) : ℤ) - k
  have hR : 0 < R := by unfold R ConstructionParams.rShifted; positivity
  have hb (m : ℕ) : 0 < c.bRad m := by
    have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
    unfold RepairCtx.bRad ScaleParameters.r
    positivity
  have hnew : (run.state (n + 1) ω).pending = c.pendingNext n :=
    (hRun.step n (Nat.lt_succ_self n) ω hω).2.2.1
  have hy : good p kit run n y ω := by
    by_contra hy
    have hf : latticePoint y ∈ c.failureSites n := Or.inl ⟨y, rfl, hy⟩
    obtain ⟨e, he, hc, hedate, hbase⟩ :=
      exists_continuing_base_of_failure c hd (hInd.h2 ω hω).1 hroot (hb n) hf hdiam
    have hQ : Q ⊆ eBall e.baseCenter e.baseRadius :=
      (cube_subset_failure_ball c hd hR (side_le_stage p hk₁ hk₂) _).trans hbase
    have hdate : j ≤ (e.owner.date : ℤ) := by dsimp [j]; omega
    have hmem : latticePoint y ∈ Q := Foundations.PoincareForms.center_mem_cube _ hR
    have he' : e ∈ (run.state (n + 1) ω).pending := hnew.symm ▸ Or.inl he
    exact (Set.disjoint_left.mp hdisj) hmem
      (mem_continuingMaterial_of_base_mem he' hc hdate (hQ hmem))
  apply previous_side_excess_of_good hInd hk₁ hk₂ hω hy
  by_cases hk : k = 1
  · exact Or.inl hk
  right
  have hk' : k = 2 := by omega
  rw [Set.disjoint_left]
  intro x hx hpend
  obtain ⟨e, he, h⟩ := mem_iUnion₂.mp hpend
  obtain ⟨⟨hcont, hdate⟩, hxreg⟩ := mem_iUnion.mp h
  cases n with
  | zero =>
    rw [hRun.state_zero ω] at he
    exact he
  | succ m =>
    have hold : (run.state (m + 1) ω).pending = c.pendingNext m :=
      (hRun.step m (by omega) ω hω).2.2.1
    have heold : e ∈ c.continuing m := by
      rw [hold] at he
      rcases he with he' | he'
      · exact he'
      · obtain ⟨_, α, _, _, q, _, rfl⟩ := he'
        cases hcont
    have hdm : m ≤ e.owner.date := by omega
    obtain ⟨M, hM, hroom, hholes⟩ := hM
    have hroom' : 2.86 * M ≤ 0.01 * c.bRad m := by
      simpa only [Nat.succ_sub_one] using hroom
    obtain ⟨e', he', hc', howner, hsub⟩ :=
      exists_continuing_base_superset_of_previous c hd m heold hdm hM hroom' (hb m) hholes
    have hdate' : j ≤ (e'.owner.date : ℤ) := by rw [howner]; exact hdate
    have hem : e' ∈ (run.state (m + 1 + 1) ω).pending := hnew.symm ▸ Or.inl he'
    exact (Set.disjoint_left.mp hdisj) hx
      (mem_continuingMaterial_of_base_mem hem hc' hdate' (hsub hxreg))

end IsotropicDrift.Construction

end
