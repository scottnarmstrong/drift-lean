/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StepNext
import IsotropicDrift.Proofs.Excess.ContinuingGeometry
import IsotropicDrift.Proofs.Excess.ScaleGeometry
import IsotropicDrift.Proofs.Excess.RecordSurvival
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Exponents

/-! # Step 5: the volume of `F` on the smaller cubes (Section 12) -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B cNext CE CG : ℝ}

private theorem rShifted_pos (p : ConstructionParams d) (i : ℕ) : 0 < p.rShifted i := by
  unfold ConstructionParams.rShifted
  positivity

private theorem one_le_rShifted (p : ConstructionParams d) (i : ℕ) : 1 ≤ p.rShifted i := by
  unfold ConstructionParams.rShifted
  exact one_le_pow₀ (by norm_num)

private theorem rShifted_mono (p : ConstructionParams d) : Monotone p.rShifted := by
  intro i j hij
  unfold ConstructionParams.rShifted
  rw [mShifted_eq_exponent, mShifted_eq_exponent]
  exact pow_le_pow_right₀ (by norm_num)
    ((Scales.exponent_strictMono (p.K.tau_pos p.S.one_lt_alpha) p.S.one_le_mBase).monotone hij)

private theorem rShifted_succ_bounds (p : ConstructionParams d) (hm : 40 ≤ p.S.mBase)
    (i : ℕ) :
    p.rShifted i ^ (p.K.tau p.α / 2) * p.rShifted i ≤ p.rShifted (i + 1) ∧
      p.rShifted (i + 1) ≤ 3 * p.rShifted i ^ (p.K.tau p.α / 2) * p.rShifted i := by
  have ht := p.K.tau_pos p.S.one_lt_alpha
  have hi := (Scales.entrance_a ht p.K.tau_bounds.1 hm).1 i
  have hle := (Scales.exponent_strictMono ht p.S.one_le_mBase).monotone (Nat.le_succ i)
  have hr : ∀ j, Scales.radius (p.K.tau p.α) p.S.mBase j = p.rShifted j := fun j => by
    simp only [Scales.radius, ConstructionParams.rShifted, mShifted_eq_exponent]
  have hs : Scales.scaleRatio (p.K.tau p.α) p.S.mBase i =
      p.rShifted (i + 1) / p.rShifted i := by
    rw [Scales.scaleRatio, pow_sub₀ (3 : ℝ) (by norm_num) hle, ← div_eq_mul_inv]
    simp only [ConstructionParams.rShifted, mShifted_eq_exponent, Nat.succ_eq_add_one]
  rw [hr, hs] at hi
  exact ⟨(le_div_iff₀ (rShifted_pos p i)).mp hi.1,
    (div_le_iff₀ (rShifted_pos p i)).mp hi.2⟩

/-- `r_{j-1} ≥ r_j^{1 - τ/2} / 3` along the shifted scales. -/
private theorem rShifted_prev_lower (p : ConstructionParams d) (hm : 40 ≤ p.S.mBase)
    (i : ℕ) :
    p.rShifted (i + 1) ^ (1 - p.K.tau p.α / 2) / 3 ≤ p.rShifted i := by
  have ht := p.K.tau_pos p.S.one_lt_alpha
  have hi := rShifted_pos p i
  have hj := rShifted_pos p (i + 1)
  have hup := (rShifted_succ_bounds p hm i).2
  have hle := rShifted_mono p (Nat.le_succ i)
  have h1 : p.rShifted (i + 1) ≤
      3 * p.rShifted (i + 1) ^ (p.K.tau p.α / 2) * p.rShifted i := by
    refine hup.trans (mul_le_mul_of_nonneg_right ?_ hi.le)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi.le hle (by positivity)) (by norm_num)
  have h2 : p.rShifted (i + 1) ^ (1 - p.K.tau p.α / 2) *
      p.rShifted (i + 1) ^ (p.K.tau p.α / 2) = p.rShifted (i + 1) := by
    rw [← Real.rpow_add hj, sub_add_cancel, Real.rpow_one]
  have h3 : p.rShifted (i + 1) ^ (1 - p.K.tau p.α / 2) *
      p.rShifted (i + 1) ^ (p.K.tau p.α / 2) ≤
      (3 * p.rShifted i) * p.rShifted (i + 1) ^ (p.K.tau p.α / 2) := by
    rw [h2]
    exact h1.trans_eq (by ring)
  have h4 := le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hj _)
  linarith only [h4]

/-- The sides `r_j`, `j ∈ {n, n-1}`: `r_n^{1 - τ/2} / 3 ≤ r_j ≤ r_n`. -/
theorem side_bounds (p : ConstructionParams d) (hm : 40 ≤ p.S.mBase) (n : ℕ) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
    p.S.r n ^ (1 - p.K.tau p.α / 2) / 3 ≤ p.rShifted (n + 3 - k) ∧
      p.rShifted (n + 3 - k) ≤ p.S.r n := by
  have hrn : p.S.r n = p.rShifted (n + 2) := rfl
  refine ⟨?_, by rw [hrn]; exact rShifted_mono p (by omega)⟩
  rw [hrn]
  exact (rShifted_prev_lower p hm (n + 1)).trans (rShifted_mono p (by omega))

/-- Section 12: for an owner of date `h ≤ n - k`, `r_{n-k} / r_j ≤ 3 r_n^{-0.49 τ}`. -/
theorem owner_scale_ratio (p : ConstructionParams d) (hm : 40 ≤ p.S.mBase) {n k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) (hk : k ≤ n) :
    p.S.r (n - k) / p.rShifted (n + 3 - k) ≤ 3 * p.S.r n ^ (-(0.49 * p.K.tau p.α)) := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hτm : p.K.tau p.α ≤ 1 / 128 := (p.K.tau_bounds (α := p.α)).1
  set τ := p.K.tau p.α with hτdef
  have hr : p.S.r (n - k) = p.rShifted (n + 2 - k) := by
    change p.rShifted (n - k + 2) = _
    congr 1
    omega
  have hrn : p.S.r n = p.rShifted (n + 2) := rfl
  set a := p.rShifted (n + 2 - k) with ha
  have ha0 : 0 < a := rShifted_pos p _
  have hr1 : 1 ≤ p.S.r n := scale_one_le_r p.S n
  have hr0 : 0 < p.S.r n := zero_lt_one.trans_le hr1
  have hstep : a ^ (τ / 2) * a ≤ p.rShifted (n + 3 - k) := by
    have h := (rShifted_succ_bounds p hm (n + 2 - k)).1
    rwa [show n + 2 - k + 1 = n + 3 - k by omega] at h
  have hlow : p.S.r n ^ (1 - τ) / 9 ≤ a := by
    have h0 : p.rShifted n ≤ a := rShifted_mono p (by omega)
    refine le_trans ?_ h0
    have h1 := rShifted_prev_lower p hm (n + 1)
    have h2 := rShifted_prev_lower p hm n
    rw [← hτdef, show n + 1 + 1 = n + 2 by omega, ← hrn] at h1
    rw [← hτdef] at h2
    have hbase : 0 ≤ p.S.r n ^ (1 - τ / 2) / 3 :=
      div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num)
    have h3 := Real.rpow_le_rpow hbase h1
      (show 0 ≤ 1 - τ / 2 by linarith only [hτm])
    rw [Real.div_rpow (Real.rpow_nonneg hr0.le _) (by norm_num),
      ← Real.rpow_mul hr0.le] at h3
    have h4 : (3 : ℝ) ^ (1 - τ / 2) ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one 3]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hτ])
    have h5 : p.S.r n ^ (1 - τ) ≤ p.S.r n ^ ((1 - τ / 2) * (1 - τ / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
      have h := sq_nonneg (τ / 2)
      linarith only [h, sq (τ / 2)]
    have h6 : p.S.r n ^ (1 - τ) / 3 ≤ p.rShifted (n + 1) ^ (1 - τ / 2) := by
      refine le_trans ?_ h3
      exact div_le_div₀ (Real.rpow_nonneg hr0.le _) h5
        (Real.rpow_pos_of_pos (by norm_num) _) h4
    linarith only [h6, h2]
  have hpow : p.S.r n ^ (0.49 * τ) / 3 ≤ a ^ (τ / 2) := by
    have h1 := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num))
      hlow (show 0 ≤ τ / 2 by linarith only [hτ])
    rw [Real.div_rpow (Real.rpow_nonneg hr0.le _) (by norm_num),
      ← Real.rpow_mul hr0.le] at h1
    have h2 : (9 : ℝ) ^ (τ / 2) ≤ 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      conv_rhs => rw [← Real.rpow_one 3]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hτm])
    have h3 : p.S.r n ^ (0.49 * τ) ≤ p.S.r n ^ ((1 - τ) * (τ / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
      have h := mul_le_mul_of_nonneg_left hτm hτ.le
      linarith only [h, hτ]
    refine le_trans ?_ h1
    exact div_le_div₀ (Real.rpow_nonneg hr0.le _) h3
      (Real.rpow_pos_of_pos (by norm_num) _) h2
  have hj : 0 < p.rShifted (n + 3 - k) := rShifted_pos p _
  rw [hr, div_le_iff₀ hj, Real.rpow_neg hr0.le]
  have hP : 0 < p.S.r n ^ (0.49 * τ) := Real.rpow_pos_of_pos hr0 _
  have h : p.S.r n ^ (0.49 * τ) / 3 * a ≤ p.rShifted (n + 3 - k) :=
    (mul_le_mul_of_nonneg_right hpow ha0.le).trans hstep
  have h' : p.S.r n ^ (0.49 * τ) * a ≤ 3 * p.rShifted (n + 3 - k) := by linarith only [h]
  rw [mul_comm 3, mul_assoc, inv_mul_eq_div, le_div_iff₀ hP]
  linarith only [h']

/-- A segment from a point of `Q̄` to a point outside the open cube meets `∂Q`. -/
private theorem exists_frontier_between {y : Vec d} {ℓ : ℝ} {x v : Vec d}
    (hx : x ∈ closure (cube y ℓ)) (hv : v ∉ cube y ℓ) :
    ∃ f ∈ frontier (cube y ℓ), vecEuclideanNorm (x - f) ≤ vecEuclideanNorm (x - v) := by
  have hQ : IsOpen (cube y ℓ) := Foundations.PoincareForms.isOpen_cube y ℓ
  by_cases hxQ : x ∈ cube y ℓ
  swap
  · refine ⟨x, ?_, ?_⟩
    · rw [hQ.frontier_eq]
      exact ⟨hx, hxQ⟩
    · rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact vecEuclideanNorm_nonneg _
  by_contra! hne
  let γ : ℝ → Vec d := fun t => x + t • (v - x)
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hsub : γ '' Icc (0 : ℝ) 1 ⊆ cube y ℓ := by
    refine (isPreconnected_Icc.image γ hγ.continuousOn).subset_of_closure_inter_subset hQ
      ⟨x, ⟨0, left_mem_Icc.mpr zero_le_one, by simp only [γ, zero_smul, add_zero]⟩, hxQ⟩ ?_
    rintro u ⟨hucl, t, ht, rfl⟩
    by_contra hu
    have hf : γ t ∈ frontier (cube y ℓ) := by
      rw [hQ.frontier_eq]
      exact ⟨hucl, hu⟩
    have h := hne _ hf
    have heq : x - γ t = t • (x - v) := by
      simp only [γ]
      rw [sub_add_cancel_left, ← smul_neg, neg_sub]
    rw [heq, vecEuclideanNorm_smul, abs_of_nonneg ht.1] at h
    exact absurd h (not_lt.mpr (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) ht.2))
  refine hv (hsub ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩)
  simp only [γ, one_smul, add_sub_cancel]

private theorem near_of_mem_region {D : Set (Hole d)} {B : Set (Vec d)} {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ h ∈ D, h.rootRadius ≤ C ∧ h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius))
    {x : Vec d} (hx : x ∈ region D B) : ∃ v ∈ B, vecEuclideanNorm (x - v) ≤ 2.86 * C := by
  rcases hx with hx | hx
  · exact ⟨x, hx, by rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; positivity⟩
  obtain ⟨D', hD', hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨⟨v, hv, hvB⟩, hx⟩ := mem_iUnion.mp hx
  have hu : vecEuclideanNorm (x - D'.rootCenter) < 1.01 * D'.rootRadius := (hD D' hD').2 hx
  have ht : vecEuclideanNorm (v - D'.rootCenter) < 1.85 * D'.rootRadius := hv
  have hnorm := vecEuclideanNorm_add_le (x - D'.rootCenter) (D'.rootCenter - v)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm D'.rootCenter v] at hnorm
  exact ⟨v, hvB, by linarith only [hu, ht, hnorm, (hD D' hD').1]⟩

/-- Section 12: a point of the closed region of an omitted candidate is within `40 r̄` of the base of
the vetoing record. -/
private theorem near_base_of_veto {D₀ D₁ : Set (Hole d)} {b : ℝ} (hb : 0 ≤ b)
    (hD₀ : ∀ h ∈ D₀, h.rootRadius ≤ 3 * b ∧
      h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius))
    (hD₁ : ∀ h ∈ D₁, h.rootRadius ≤ 3 * b ∧
      h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius))
    {B : Set (Vec d)} {c : Vec d} {ρ : ℝ} (hρ : ρ ≤ 6 * b)
    (hmeet : (region D₀ B ∩ region D₀ (eBall c ρ)).Nonempty) {u : Vec d}
    (hu : u ∈ closure (region D₁ (eBall c ρ))) :
    ∃ v ∈ B, vecEuclideanNorm (u - v) ≤ 40 * b := by
  have h3b : 0 ≤ 3 * b := by linarith only [hb]
  have huc : vecEuclideanNorm (u - c) ≤ ρ + 2.86 * (3 * b) := by
    have hcl : closure (region D₁ (eBall c ρ)) ⊆ closedEBall c (ρ + 2.86 * (3 * b)) := by
      refine closure_minimal (fun x hx => ?_) (isClosed_Iic.preimage
        (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)))
      obtain ⟨v, hv, hdist⟩ := near_of_mem_region h3b hD₁ hx
      have hvc : vecEuclideanNorm (v - c) < ρ := hv
      have ht := vecEuclideanNorm_add_le (x - v) (v - c)
      rw [sub_add_sub_cancel] at ht
      change vecEuclideanNorm (x - c) ≤ ρ + 2.86 * (3 * b)
      linarith only [ht, hvc, hdist]
    exact hcl hu
  obtain ⟨v0, hv0B, hv0α⟩ := hmeet
  obtain ⟨v1, hv1, h1⟩ := near_of_mem_region h3b hD₀ hv0B
  obtain ⟨a1, ha1, h2⟩ := near_of_mem_region h3b hD₀ hv0α
  have ha : vecEuclideanNorm (a1 - c) < ρ := ha1
  refine ⟨v1, hv1, ?_⟩
  have t1 := vecEuclideanNorm_add_le (u - c) (c - a1)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c a1] at t1
  have t2 := vecEuclideanNorm_add_le (u - a1) (a1 - v0)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm a1 v0] at t2
  have t3 := vecEuclideanNorm_add_le (u - v0) (v0 - v1)
  rw [sub_add_sub_cancel] at t3
  linarith only [t1, t2, t3, huc, ha, h1, h2, hρ, hb]

private theorem notMem_cube_of_closure_region {U : Set (Vec d)} {y : Vec d} {ℓ : ℝ}
    (hdisj : Disjoint (cube y ℓ) U) {u : Vec d} (hu : u ∈ closure U) : u ∉ cube y ℓ := by
  intro h
  obtain ⟨v, hvQ, hvU⟩ := mem_closure_iff.mp hu _
    (Foundations.PoincareForms.isOpen_cube y ℓ) h
  exact Set.disjoint_left.mp hdisj hvQ hvU

/-- Section 12: under the proviso of part (ii), the closed regions of the owners of date at least
`n + 1 - k` are within `40 r̄` of the complement of `Q`. -/
theorem StageData.exists_outside_near (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hC : CubeConstants p A Cu CI) {k : ℕ} (hk₂ : k ≤ 2) {y : Vec d} {ℓ : ℝ}
    (hdisj : Disjoint (cube y ℓ)
      (continuingMaterial (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω).pending
        (((n + 1 : ℕ) : ℤ) - k)))
    {s : ℕ} (hs : s = n ∨ s = n + 1) {e : PendingEntry d} (he : e ∈ (run.state s ω).pending)
    (hdate : n + 1 ≤ e.owner.date + k)
    (hmeet : (region (holes p (run.state s ω).labels) (eBall e.baseCenter e.baseRadius) ∩
      closure (cube y ℓ)).Nonempty)
    {u : Vec d} (hu : u ∈ closure (region (holes p (run.state s ω).labels)
      (eBall e.baseCenter e.baseRadius))) :
    ∃ v ∉ cube y ℓ, vecEuclideanNorm (u - v) ≤ 40 * rBar p n := by
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hb := rBar_pos p n
  have hself : ∀ v : Vec d, vecEuclideanNorm (v - v) ≤ 40 * rBar p n := fun v => by
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    linarith only [hb]
  have hholes : ∀ s' ≤ n + 1, ∀ h ∈ holes p (run.state s' ω).labels,
      h.rootRadius ≤ 3 * rBar p n ∧
        h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius) :=
    fun s' hs' h hh => D.hole_bounds hS hG hs' hh
  have hnext : (run.state (n + 1) ω).pending = c.pendingNext n := D.step_pending le_rfl
  -- a continuing entry of the new family with a recent owner misses `Q`
  have hmiss : ∀ e' ∈ c.continuing n, e'.kind = PendingKind.cont →
      n + 1 ≤ e'.owner.date + k →
      Disjoint (cube y ℓ) (region (holes p (run.state (n + 1) ω).labels)
        (eBall e'.baseCenter e'.baseRadius)) := by
    intro e' he' hkind hd'
    refine hdisj.mono_right fun x hx => ?_
    refine mem_iUnion₂.mpr ⟨e', ?_, mem_iUnion.mpr ⟨⟨hkind, ?_⟩, hx⟩⟩
    · rw [hnext]
      exact Or.inl he'
    · omega
  have hveto : ∀ (m : ℕ) (q : Record d) (α : CandBall d), c.Vetoes (c.activeAfter m) m q α →
      m ≤ q.date + 1 → ∃ e' ∈ c.continuing m, e'.kind = PendingKind.cont ∧ e'.owner = q ∧
        (c.regionAt m (eBall e'.baseCenter e'.baseRadius) ∩
          c.regionAt m (eBall α.center (6 * (cRad d * α.radius)))).Nonempty := by
    intro m q α hv hq
    obtain ⟨hactive, _, Bs, ⟨yq, rq, hball, rfl⟩, hmeet'⟩ := hv
    refine ⟨_, mem_continuing_of_recent_record c hactive hq hball, rfl, rfl, ?_⟩
    exact hmeet'
  have hcand : ∀ m : ℕ, (m = n ∨ m + 1 = n) → 9 ≤ m + 1 →
      ∀ α ∈ c.candidates (c.activeAfter m) m, 6 * (cRad d * α.radius) ≤ 6 * rBar p n := by
    intro m hm h9 α hα
    obtain ⟨ρ, _, h⟩ := D.candidates m hm
    exact mul_le_mul_of_nonneg_left (h h9 α hα).2.1 (by norm_num)
  rcases hs with rfl | rfl
  swap
  · -- entries of the new family
    have hem : e ∈ c.pendingNext n := hnext ▸ he
    rcases hem with hcont | homit
    · have hkind : e.kind = PendingKind.cont := by
        obtain ⟨q, _, yq, rq, _, rfl⟩ := hcont
        rfl
      have h := hmiss e hcont hkind hdate
      exact ⟨u, notMem_cube_of_closure_region h hu, hself u⟩
    · obtain ⟨h9, α, hα, _, q, hv, rfl⟩ := homit
      change n + 1 ≤ q.date + k at hdate
      obtain ⟨e', he', hkind, howner, hmeet'⟩ := hveto n q α hv (by omega)
      have h := hmiss e' he' hkind (by rw [howner]; exact hdate)
      obtain ⟨v, hv', hdist⟩ := near_base_of_veto hb.le
        (hholes n (Nat.le_succ n)) (hholes (n + 1) le_rfl)
        (hcand n (Or.inl rfl) h9 α hα) hmeet' hu
      exact ⟨v, fun hvQ => Set.disjoint_left.mp h hvQ (Or.inl hv'), hdist⟩
  · -- entries of the previous family
    cases s with
    | zero =>
      rw [D.isRun.state_zero ω] at he
      exact he.elim
    | succ m =>
      have hem : e ∈ c.pendingNext m := D.step_pending (Nat.le_succ m) ▸ he
      have hadm := D.admissible_at (show m + 1 ≤ m + 1 + 1 by omega)
      have hlarge : 40 ≤ p.S.r m ^ (1.75 * p.K.tau p.α) :=
        scale_const_le hS m (le_trans (by norm_num) hC.seed.twenty)
          (tau_div_le hd hτ.le (by linarith only [hτ]))
      obtain ⟨M, hM, hroom, hMholes⟩ := previous_holes_have_room c (by omega : 0 < d)
        hS.base m hlarge hadm (fun h hh => by
          obtain ⟨⟨β, hβ, _, hr⟩, hsub⟩ := hG.roots (m + 1) _ hadm h hh
          exact ⟨⟨β, hβ, hr⟩, hsub⟩)
      have hsup : ∀ e' ∈ c.continuing m, m ≤ e'.owner.date →
          ∃ e'' ∈ c.continuing (m + 1), e''.kind = PendingKind.cont ∧ e''.owner = e'.owner ∧
            region (c.holes (m + 1)) (eBall e'.baseCenter e'.baseRadius) ⊆
              eBall e''.baseCenter e''.baseRadius :=
        fun e' he' hd' => exists_continuing_base_superset_of_previous c (by omega : 0 < d) m
          he' hd' hM hroom (bRad_pos (by omega) m) hMholes
      rcases hem with hcont | homit
      · have hdm : m ≤ e.owner.date := by omega
        obtain ⟨e'', he'', hkind, howner, hsub⟩ := hsup e hcont hdm
        have h := hmiss e'' he'' hkind (by rw [howner]; exact hdate)
        have hbase : Disjoint (cube y ℓ) (eBall e''.baseCenter e''.baseRadius) :=
          h.mono_right subset_union_left
        exact ⟨u, notMem_cube_of_closure_region hbase (closure_mono hsub hu), hself u⟩
      · obtain ⟨h9, α, hα, _, q, hv, rfl⟩ := homit
        change m + 1 + 1 ≤ q.date + k at hdate
        obtain ⟨e', he', hkind, howner, hmeet'⟩ := hveto m q α hv (by omega)
        obtain ⟨e'', he'', hkind'', howner'', hsub⟩ := hsup e' he' (by rw [howner]; omega)
        have h := hmiss e'' he'' hkind'' (by rw [howner'', howner]; exact hdate)
        obtain ⟨v, hv', hdist⟩ := near_base_of_veto hb.le
          (hholes m (by omega)) (hholes (m + 1) (by omega))
          (hcand m (Or.inr rfl) h9 α hα) hmeet' hu
        refine ⟨v, fun hvQ => Set.disjoint_left.mp h hvQ (Or.inl (hsub (Or.inl hv'))), hdist⟩

/-- Section 12: the volume fraction of `F` on a cube of side `r_j` satisfying the proviso of part (ii)
is at most `r^{-1.23 τ}`. -/
theorem StageData.volume_prev (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hC : CubeConstants p A Cu CI) (hV : VolumeConstants p A CE CG) (hfar : 348 ≤ A)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) (y : Vec d)
    (hQ : cube y (p.rShifted (n + 3 - k)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hdisj : Disjoint (cube y (p.rShifted (n + 3 - k)))
      (continuingMaterial (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω).pending
        (((n + 1 : ℕ) : ℤ) - k))) :
    ∃ Xv : ℝ, 0 ≤ Xv ∧ Xv ≤ p.S.r n ^ (-(1.23 * p.K.tau p.α)) ∧
      volume (stageF p run ω n (cube y (p.rShifted (n + 3 - k)))) ≤
        ENNReal.ofReal (Xv * p.rShifted (n + 3 - k) ^ d) := by
  set ℓ := p.rShifted (n + 3 - k) with hℓ
  set r := p.S.r n with hr
  set τ := p.K.tau p.α with hτdef
  have hτ : 0 < τ := p.K.tau_pos p.S.one_lt_alpha
  have hτm : τ ≤ 1 / 128 := (p.K.tau_bounds (α := p.α)).1
  have hr1 : 1 ≤ r := scale_one_le_r p.S n
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hℓ0 : 0 < ℓ := rShifted_pos p _
  obtain ⟨hℓlow, hℓr⟩ := side_bounds p hS.base n hk₁ hk₂
  rw [← hℓ, ← hr, ← hτdef] at hℓlow
  rw [← hℓ, ← hr] at hℓr
  have hℓT : ℓ ≤ p.S.r (n + 1) := hℓr.trans (scale_r_mono p.S (Nat.le_succ n))
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdiv {a e : ℝ} (ha : 0 ≤ a) (h : a ≤ r ^ e) :
      a / ℓ ≤ 3 * r ^ (e - (1 - τ / 2)) := by
    rw [Real.rpow_sub hr0]
    have h1 : a / ℓ ≤ a / (r ^ (1 - τ / 2) / 3) :=
      div_le_div_of_nonneg_left ha (div_pos (Real.rpow_pos_of_pos hr0 _) (by norm_num)) hℓlow
    refine h1.trans ?_
    rw [div_div_eq_mul_div, mul_comm a 3, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h (Real.rpow_nonneg hr0.le _)) (by norm_num)
  have hw0 : 0 < stripW p n := Real.rpow_pos_of_pos hr0 _
  have hb := rBar_pos p n
  have hwℓ : stripW p n / ℓ ≤ 3 * r ^ (-(1.24 * τ)) := by
    unfold stripW
    rw [← hr, ← hτdef]
    refine (hdiv (Real.rpow_nonneg hr0.le _) le_rfl).trans_eq ?_
    congr 2
    ring
  have hbℓ : rBar p n / ℓ ≤ 9 * r ^ (-(1.25 * τ)) := by
    unfold rBar
    rw [← hr, ← hτdef, mul_div_assoc]
    have h := hdiv (Real.rpow_nonneg hr0.le (1 - 1.75 * τ)) le_rfl
    rw [show 1 - 1.75 * τ - (1 - τ / 2) = -(1.25 * τ) by ring] at h
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h']
  have h5 : 5 * stripW p n ≤ ℓ := by
    have h1 : 15 ≤ r ^ (1.24 * τ) :=
      scale_const_le hS n (le_trans (by linarith only [hd']) hV.strip)
        (tau_div_le hd hτ.le (by linarith only [hτ]))
    have h2 : 15 * r ^ (-(1.24 * τ)) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr0.le (-(1.24 * τ)))
      rwa [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero] at h
    have h3 : stripW p n / ℓ ≤ 1 / 5 := by linarith only [hwℓ, h2]
    have h4 := (div_le_iff₀ hℓ0).mp h3
    linarith only [h4]
  obtain ⟨O, c, hOcard, hO⟩ := D.exists_owners hd hG hS hC.seed hQ
  set N := p.S.capN (n + 8) with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast capN_pos hd p.S (n + 8)
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    rw [one_pow]
    exact_mod_cast (show 1 ≤ d by omega)
  set O' := O.filter (fun q => q.date + k ≤ n) with hO'
  set R := 2.2 * (262 * Real.sqrt d * (N : ℝ) * p.S.r (n - k)) + 40 * rBar p n with hR
  have haRad : ∀ h ≤ n - k, (RepairCtx.ofRun p (good p kit run) run ω).aRad h ≤
      262 * Real.sqrt d * (N : ℝ) * p.S.r (n - k) := by
    intro h hh
    have h1 : p.S.capN (h + 8) ≤ N :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left
        (by exact_mod_cast excess_scale_m_mono p.S (show h + 8 + 1 ≤ n + 8 + 1 by omega))
        (cSharp_nonneg p))
    change 262 * Real.sqrt d * (p.S.capN (h + 8) : ℝ) * p.S.r h ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by positivity))
      (scale_r_mono p.S hh) (scale_r_pos p.S h).le (by positivity)
  have hR0 : 0 ≤ R := by
    rw [hR]
    have h0 : 0 ≤ p.S.r (n - k) := (scale_r_pos p.S _).le
    have : 0 ≤ 262 * Real.sqrt d * (N : ℝ) * p.S.r (n - k) := by positivity
    linarith only [this, hb]
  have h216 : (216 : ℝ) ≤ A := le_trans (by norm_num) hfar
  have hvol := D.volume_marked_le (y := y) (ℓ := ℓ) (R := R) hd hS h216
    (le_trans (by norm_num) hC.seed.twenty) hℓ0 hℓT hR0 h5 O' c (by
      intro s hs' e he hmeet u hu ⟨x, hx, hxu⟩
      by_cases hcase : e.owner.date + k ≤ n
      · obtain ⟨hown, _, _, hsub⟩ := hO s hs' e he hmeet
        refine Or.inr ⟨e.owner, Finset.mem_filter.mpr ⟨hown, hcase⟩, ?_⟩
        refine (hsub hu).trans ?_
        rw [hR]
        exact add_le_add (mul_le_mul_of_nonneg_left (haRad _ (by omega)) (by norm_num))
          le_rfl
      refine Or.inl ?_
      obtain ⟨v, hv, hdist⟩ := D.exists_outside_near hd hG hS hC hk₂ hdisj hs' he
        (by omega) hmeet hu
      obtain ⟨f, hf, hxf⟩ := exists_frontier_between hx hv
      refine iInf₂_le_of_le f hf (ENNReal.ofReal_le_ofReal ?_)
      have t1 := vecEuclideanNorm_add_le (u - x) (x - f)
      rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm u x] at t1
      have t2 := vecEuclideanNorm_add_le (x - u) (u - v)
      rw [sub_add_sub_cancel] at t2
      have h116 : 116 * rBar p n ≤ stripW p n := by
        have h1 : 348 ≤ r ^ (0.01 * τ) :=
          scale_const_le hS n hfar (tau_div_le hd hτ.le (by linarith only [hτ]))
        have h := mul_le_mul_of_nonneg_right h1
          (Real.rpow_nonneg hr0.le (1 - 1.75 * τ))
        rw [← Real.rpow_add hr0, show 0.01 * τ + (1 - 1.75 * τ) =
          1 - 1.74 * τ by ring] at h
        unfold rBar stripW
        rw [← hr, ← hτdef]
        linarith only [h]
      linarith only [t1, t2, hxu, hxf, hdist, h116])
  refine ⟨_, ?_, ?_, hvol⟩
  · have h1 : 0 ≤ 5 * (d : ℝ) * stripW p n / ℓ :=
      div_nonneg (mul_nonneg (by positivity) hw0.le) hℓ0.le
    have h2 : 0 ≤ (R + 38 * rBar p n) := by linarith only [hR0, hb]
    positivity
  have hstrip : 5 * (d : ℝ) * stripW p n / ℓ ≤ r ^ (-(1.23 * τ)) / 3 := by
    have h2 : 45 * (d : ℝ) ≤ r ^ (0.01 * τ) :=
      scale_const_le hS n hV.strip (tau_div_le hd hτ.le (by linarith only [hτ]))
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le (-(1.24 * τ)))
    rw [← Real.rpow_add hr0, show 0.01 * τ + -(1.24 * τ) = -(1.23 * τ) by ring] at h3
    have h4 := mul_le_mul_of_nonneg_left hwℓ (show 0 ≤ 5 * (d : ℝ) by positivity)
    rw [mul_div_assoc]
    linarith only [h3, h4]
  have howners : (O'.card : ℝ) * (2 * (R + 38 * rBar p n) / ℓ) ^ d ≤
      r ^ (-(1.23 * τ)) / 3 := by
    rcases O'.eq_empty_or_nonempty with hemp | ⟨q, hq⟩
    · rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num)
    have hkn : k ≤ n := by
      have h := (Finset.mem_filter.mp hq).2
      omega
    set C := 4000 * Real.sqrt d + 4000 with hCdef
    have h1 : 2 * (R + 38 * rBar p n) / ℓ ≤ C * N * r ^ (-(0.49 * τ)) := by
      have hratio := owner_scale_ratio p hS.base hk₁ hk₂ hkn
      rw [← hℓ, ← hr, ← hτdef] at hratio
      have hb49 : rBar p n / ℓ ≤ 9 * r ^ (-(0.49 * τ)) :=
        hbℓ.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])) (by norm_num))
      have hsplit : 2 * (R + 38 * rBar p n) / ℓ =
          (1152.8 * Real.sqrt d * N) * (p.S.r (n - k) / ℓ) + 156 * (rBar p n / ℓ) := by
        rw [hR]
        ring
      rw [hsplit]
      have h2 := mul_le_mul_of_nonneg_left hratio
        (show 0 ≤ 1152.8 * Real.sqrt d * (N : ℝ) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hb49 (by norm_num : (0 : ℝ) ≤ 156)
      have hP := Real.rpow_nonneg hr0.le (-(0.49 * τ))
      have h4 : 1404 * r ^ (-(0.49 * τ)) ≤ 1404 * (N : ℝ) * r ^ (-(0.49 * τ)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hN1) hP
      have h5 : 0 ≤ Real.sqrt d * (N : ℝ) * r ^ (-(0.49 * τ)) :=
        mul_nonneg (by positivity) hP
      have h6 : 0 ≤ (N : ℝ) * r ^ (-(0.49 * τ)) := mul_nonneg (by positivity) hP
      rw [hCdef]
      linarith only [h2, h3, h4, h5, h6]
    have h0 : 0 ≤ 2 * (R + 38 * rBar p n) / ℓ :=
      div_nonneg (by linarith only [hR0, hb]) hℓ0.le
    have h2 : (2 * (R + 38 * rBar p n) / ℓ) ^ d ≤
        C ^ d * (N : ℝ) ^ d * r ^ (-(1.47 * τ)) := by
      refine (pow_le_pow_left₀ h0 h1 d).trans ?_
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hr0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
        (by positivity)
      have h := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 0.49 * τ by linarith only [hτ])
      linarith only [h]
    have h3 : 27 * C ^ d * (N : ℝ) ^ (d + 1) ≤ r ^ (0.24 * τ) := by
      refine (scale_capN_pow_le hS n (k := d + 1) (by omega) (c := 27 * C ^ d)
        (by positivity) hV.owners).trans (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
      exact tau_div_le hd hτ.le (s := 0.24 * τ) (by linarith only [hτ])
    have hOc : (O'.card : ℝ) ≤ 9 * N := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hOcard
    have h4 := mul_le_mul hOc h2 (pow_nonneg h0 d) (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr0.le (-(1.47 * τ)))
    rw [← Real.rpow_add hr0, show 0.24 * τ + -(1.47 * τ) = -(1.23 * τ) by ring] at h5
    have h6 : 9 * (N : ℝ) * (C ^ d * (N : ℝ) ^ d * r ^ (-(1.47 * τ))) =
        (27 * C ^ d * (N : ℝ) ^ (d + 1) * r ^ (-(1.47 * τ))) / 3 := by
      rw [pow_succ]
      ring
    rw [h6] at h4
    linarith only [h4, h5]
  have hlabels : ((3 ^ d * (105 * N) : ℕ) : ℝ) * (100 * rBar p n / ℓ) ^ d ≤
      r ^ (-(1.23 * τ)) / 3 := by
    have h1 : 100 * rBar p n / ℓ ≤ 1000 * r ^ (-(1.25 * τ)) := by
      rw [mul_div_assoc]
      have h := mul_le_mul_of_nonneg_left hbℓ (by norm_num : (0 : ℝ) ≤ 100)
      refine h.trans ?_
      have h0 := Real.rpow_nonneg hr0.le (-(1.25 * τ))
      linarith only [h0]
    have h0 : 0 ≤ 100 * rBar p n / ℓ := div_nonneg (by linarith only [hb]) hℓ0.le
    have h2 : (100 * rBar p n / ℓ) ^ d ≤ 1000 ^ d * r ^ (-(1.47 * τ)) := by
      refine (pow_le_pow_left₀ h0 h1 d).trans ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hr0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
        (by positivity)
      have h := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 1.25 * τ by linarith only [hτ])
      linarith only [h, hτ]
    have h3 : 945 * (3000 : ℝ) ^ d * (N : ℝ) ^ 1 ≤ r ^ (0.24 * τ) := by
      refine (scale_capN_pow_le hS n (k := 1) (by omega) (c := 945 * (3000 : ℝ) ^ d)
        (by positivity) hV.labels).trans (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
      exact tau_div_le hd hτ.le (s := 0.24 * τ) (by linarith only [hτ])
    rw [pow_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ ((3 ^ d * (105 * N) : ℕ) : ℝ) from Nat.cast_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr0.le (-(1.47 * τ)))
    rw [← Real.rpow_add hr0, show 0.24 * τ + -(1.47 * τ) = -(1.23 * τ) by ring] at h5
    have h6 : ((3 ^ d * (105 * N) : ℕ) : ℝ) * (1000 ^ d * r ^ (-(1.47 * τ))) =
        (315 * (3000 : ℝ) ^ d * (N : ℝ) * r ^ (-(1.47 * τ))) / 3 := by
      push_cast
      rw [show (3000 : ℝ) ^ d = 3 ^ d * 1000 ^ d by
        rw [← mul_pow]; norm_num]
      ring
    rw [h6] at h4
    have h7 : 0 ≤ 945 * (3000 : ℝ) ^ d * (N : ℝ) * r ^ (-(1.47 * τ)) := by positivity
    linarith only [h4, h5, h7]
  linarith only [hstrip, howners, hlabels]

end IsotropicDrift.Construction

end
