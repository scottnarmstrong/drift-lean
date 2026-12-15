/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StageData
public import IsotropicDrift.Proofs.Excess.GeometryFacts
public import IsotropicDrift.Proofs.Excess.SeedSet
import IsotropicDrift.Proofs.Excess.OwnerCount
import IsotropicDrift.Proofs.Excess.ScaleGeometry
import IsotropicDrift.Proofs.Excess.MarkedDistance
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Proofs.ContractionStep.Stopping

/-! # Sizes, owners and the seed at one step (Section 12) -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The constant `512 c_♯ + 1` which bounds `N_{n+8} / m_n`. -/
@[expose] noncomputable def capConst (p : ConstructionParams d) : ℝ :=
  512 * p.K.cSharp p.α + 1

theorem cSharp_nonneg (p : ConstructionParams d) : 0 ≤ p.K.cSharp p.α := by
  have hc : 0 ≤ cRad d := by unfold cRad; positivity
  have hτ := (p.K.tau_pos p.S.one_lt_alpha).le
  have h1 := p.K.two_le_cShell
  have h2 := p.K.rSep_ge
  have hlog : 0 ≤ Real.logb 3 (30 * (2 * p.K.cShell + 4 * p.K.rSep + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith only [h1, h2, hc])
  unfold DimensionalConstants.cSharp
  positivity

theorem one_le_capConst (p : ConstructionParams d) : 1 ≤ capConst p := by
  unfold capConst
  linarith only [cSharp_nonneg p]

private theorem m_succ_le (p : ConstructionParams d) (j : ℕ) :
    (p.S.m (j + 1) : ℝ) ≤ 2 * p.S.m j := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hτm : p.K.tau p.α ≤ 1 / 128 := (p.K.tau_bounds (α := p.α)).1
  have hm : 1 ≤ p.S.m j := by
    have h := excess_scale_m_mono p.S (Nat.zero_le j)
    have h0 : p.S.mBase ≤ p.S.m 0 := by
      simp only [ScaleParameters.m, mShifted_eq_exponent]
      exact (Nat.le_add_right _ _).trans
        (Scales.base_add_le_exponent hτ p.S.one_le_mBase 2)
    exact p.S.one_le_mBase.trans (h0.trans h)
  have hm' : (1 : ℝ) ≤ p.S.m j := by exact_mod_cast hm
  have he : p.S.m (j + 1) = ⌈(1 + p.K.tau p.α / 2) * (p.S.m j : ℝ)⌉₊ := rfl
  have h : ⌈(1 + p.K.tau p.α / 2) * (p.S.m j : ℝ)⌉₊ ≤ 2 * p.S.m j := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [hτm]) (Nat.cast_nonneg _)
  rw [he]
  exact_mod_cast h

/-- `N_{n+8} ≤ (512 c_♯ + 1) m_n`. -/
theorem capN_le_capConst_mul (p : ConstructionParams d) (n : ℕ) :
    (p.S.capN (n + 8) : ℝ) ≤ capConst p * p.S.m n := by
  have hiter : ∀ k, (p.S.m (n + k) : ℝ) ≤ 2 ^ k * p.S.m n := by
    intro k
    induction k with
    | zero => rw [add_zero, pow_zero, one_mul]
    | succ k ih =>
      rw [← add_assoc, pow_succ, mul_comm ((2 : ℝ) ^ k), mul_assoc]
      exact (m_succ_le p (n + k)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hm : (1 : ℝ) ≤ p.S.m n := by
    have h0 : p.S.mBase ≤ p.S.m 0 := by
      simp only [ScaleParameters.m, mShifted_eq_exponent]
      exact (Nat.le_add_right _ _).trans
        (Scales.base_add_le_exponent (p.K.tau_pos p.S.one_lt_alpha) p.S.one_le_mBase 2)
    exact_mod_cast p.S.one_le_mBase.trans (h0.trans (excess_scale_m_mono p.S (Nat.zero_le n)))
  have hc := cSharp_nonneg p
  have h9 := hiter 9
  have hceil := Nat.ceil_lt_add_one
    (mul_nonneg hc (Nat.cast_nonneg (p.S.m (n + 9))))
  have hN : (p.S.capN (n + 8) : ℝ) ≤ p.K.cSharp p.α * p.S.m (n + 9) + 1 := hceil.le
  have h := mul_le_mul_of_nonneg_left h9 hc
  norm_num at h
  unfold capConst
  linarith only [hN, h, hm]

section Scales

variable {p : ConstructionParams d} {A B cNext : ℝ}

/-- A constant below `A` is absorbed by any power `r^s`, `s ≥ τ / (10000 d)`. -/
theorem scale_const_le (hS : StageScales p.S A B p.E.cDepth cNext) (n : ℕ) {c s : ℝ}
    (hc : c ≤ A) (hs : p.K.tau p.α / (10000 * d) ≤ s) : c ≤ p.S.r n ^ s :=
  hc.trans ((hS.const n).trans
    (Real.rpow_le_rpow_of_exponent_le (scale_one_le_r p.S n) hs))

theorem tau_div_le {d : ℕ} (hd : 3 ≤ d) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : τ / 10000 ≤ s) :
    τ / (10000 * d) ≤ s := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine le_trans ?_ hs
  exact div_le_div_of_nonneg_left hτ (by norm_num)
    (le_mul_of_one_le_right (by norm_num) hd')

/-- Powers of `N_{n+8}` are absorbed. -/
theorem scale_capN_pow_le (hS : StageScales p.S A B p.E.cDepth cNext) (n : ℕ) {k : ℕ}
    (hk : k ≤ 10 * d + 10) {c : ℝ} (hc : 0 ≤ c) (hcA : c * capConst p ^ k ≤ A) :
    c * (p.S.capN (n + 8) : ℝ) ^ k ≤ p.S.r n ^ (p.K.tau p.α / (10000 * d)) := by
  have hm : (1 : ℝ) ≤ p.S.m n := by
    have h0 : p.S.mBase ≤ p.S.m 0 := by
      simp only [ScaleParameters.m, mShifted_eq_exponent]
      exact (Nat.le_add_right _ _).trans
        (Scales.base_add_le_exponent (p.K.tau_pos p.S.one_lt_alpha) p.S.one_le_mBase 2)
    exact_mod_cast p.S.one_le_mBase.trans (h0.trans (excess_scale_m_mono p.S (Nat.zero_le n)))
  have hC := zero_le_one.trans (one_le_capConst p)
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (capN_le_capConst_mul p n) k
  rw [mul_pow] at h1
  have h2 : (p.S.m n : ℝ) ^ k ≤ (p.S.m n : ℝ) ^ (10 * (d : ℝ) + 10) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hm ?_
    exact_mod_cast hk
  calc c * (p.S.capN (n + 8) : ℝ) ^ k
      ≤ c * (capConst p ^ k * (p.S.m n : ℝ) ^ k) := mul_le_mul_of_nonneg_left h1 hc
    _ = (c * capConst p ^ k) * (p.S.m n : ℝ) ^ k := (mul_assoc _ _ _).symm
    _ ≤ A * (p.S.m n : ℝ) ^ (10 * (d : ℝ) + 10) :=
      mul_le_mul hcA h2 (pow_nonneg (zero_le_one.trans hm) _)
        ((mul_nonneg hc (pow_nonneg hC _)).trans hcA)
    _ ≤ _ := hS.poly n

end Scales

section Geometry

variable {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B cNext : ℝ}

theorem StageData.step_labels (D : StageData p kit P X run ω n z Cu CI) {m : ℕ} (hm : m ≤ n) :
    (run.state (m + 1) ω).labels = (run.state m ω).labels ∪
      (RepairCtx.ofRun p (good p kit run) run ω).newLabels m :=
  (D.isRun.step m (Nat.lt_succ_of_le hm) ω D.realize).2.1

theorem StageData.step_pending (D : StageData p kit P X run ω n z Cu CI) {m : ℕ} (hm : m ≤ n) :
    (run.state (m + 1) ω).pending =
      (RepairCtx.ofRun p (good p kit run) run ω).pendingNext m :=
  (D.isRun.step m (Nat.lt_succ_of_le hm) ω D.realize).2.2.1

theorem StageData.labels_mono (D : StageData p kit P X run ω n z Cu CI) {s : ℕ}
    (hs : s ≤ n + 1) : (run.state s ω).labels ⊆ (run.state (n + 1) ω).labels := by
  have h : ∀ k, s + k ≤ n + 1 →
      (run.state s ω).labels ⊆ (run.state (s + k) ω).labels := by
    intro k
    induction k with
    | zero => exact fun _ => Subset.rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      rw [← add_assoc, D.step_labels (show s + k ≤ n by omega)]
      exact subset_union_left
  have := h (n + 1 - s) (by omega)
  rwa [Nat.add_sub_cancel' hs] at this

theorem StageData.admissible_at (D : StageData p kit P X run ω n z Cu CI) {s : ℕ}
    (hs : s ≤ n + 1) : IsAdmissibleHierarchy p.S s (run.state s ω).labels := by
  rcases hs.lt_or_eq with h | rfl
  · exact ((D.ind s (Nat.le_of_lt_succ h)).h2 ω D.realize).1
  · exact D.admissible

/-- Step 1(a): the expanded radii of the new hierarchy are at most `r̄`. -/
theorem StageData.radius_le (D : StageData p kit P X run ω n z Cu CI)
    (hS : StageScales p.S A B p.E.cDepth cNext) {β : Label d}
    (hβ : β ∈ (run.state (n + 1) ω).labels) :
    0 < β.radius ∧ cRad d * β.radius ≤ rBar p n :=
  ⟨(D.admissible.1.1 β hβ).1, label_expanded_radius_le p.S hS.base D.admissible hβ⟩

/-- Step 1(a): the holes of the stages up to `n + 1`. -/
theorem StageData.hole_bounds (D : StageData p kit P X run ω n z Cu CI)
    (hS : StageScales p.S A B p.E.cDepth cNext) (hG : GeometryFacts p.S) {s : ℕ}
    (hs : s ≤ n + 1) {h : Hole d} (hh : h ∈ holes p (run.state s ω).labels) :
    h.rootRadius ≤ 3 * rBar p n ∧ h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius) := by
  obtain ⟨⟨β, hβ, _, hr⟩, hsub⟩ := hG.roots s _ (D.admissible_at hs) h hh
  refine ⟨?_, hsub⟩
  rw [hr]
  exact mul_le_mul_of_nonneg_left (D.radius_le hS (D.labels_mono hs hβ)).2 (by norm_num)

/-- The root condition of the owner count (Section 12): `1.01 r_D + 1/2 < r_h`. -/
theorem StageData.hole_small (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext) (hA : 20 ≤ A)
    {s : ℕ} (hs : s ≤ n + 1) {h : Hole d} (hh : h ∈ holes p (run.state s ω).labels) :
    h.carrier ⊆ eBall h.rootCenter (1.01 * h.rootRadius) ∧
      1.01 * h.rootRadius + 1 / 2 < p.S.r s := by
  have hH := D.admissible_at hs
  obtain ⟨⟨β, hβ, _, hr⟩, hsub⟩ := hG.roots s _ hH h hh
  refine ⟨hsub, ?_⟩
  obtain ⟨_, h9, hgs⟩ := hH.1.1 β hβ
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have h1 : cRad d * β.radius ≤
      p.S.r (s - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r s :=
    (hH.2.2.1 β hβ).2.trans (oldRadius_mono p.S (by omega) hgs)
  have h20 : 20 ≤ p.S.r (s - 1) ^ (2.25 * p.K.tau p.α) :=
    scale_const_le hS (s - 1) hA (tau_div_le hd hτ.le (by linarith only [hτ]))
  have hr0 := scale_r_pos p.S (s - 1)
  have h2 : p.S.r (s - 1) ^ (-(2.25 * p.K.tau p.α)) ≤ 1 / 20 := by
    rw [Real.rpow_neg hr0.le, one_div]
    exact inv_anti₀ (by norm_num) h20
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (scale_r_pos p.S s).le)
  have h4 := scale_one_le_r p.S s
  rw [hr]
  linarith only [h3, h4]

/-- `r_{n+1}` against `r_n`. -/
theorem scale_T_bounds (hS : StageScales p.S A B p.E.cDepth cNext) (n : ℕ) :
    p.S.r n ^ (p.K.tau p.α / 2) * p.S.r n ≤ p.S.r (n + 1) ∧
      p.S.r (n + 1) ≤ 3 * p.S.r n ^ (p.K.tau p.α / 2) * p.S.r n :=
  radius_succ_bounds p.S hS.base n

/-- The numerical room for the owners (Section 12): `3.2 A_h + 40 r̄ + 1/2 ≤ 27 T`. -/
theorem scale_owner_room (hd : 3 ≤ d) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hA : 120 ≤ A) (hA' : 3.2 * 262 * Real.sqrt d * capConst p ^ 1 ≤ A) {h n : ℕ} (hh : h ≤ n) :
    3.2 * (262 * Real.sqrt d * (p.S.capN (h + 8) : ℝ) * p.S.r h) + 40 * rBar p n + 1 / 2 ≤
      27 * p.S.r (n + 1) := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hτm : p.K.tau p.α ≤ 1 / 128 := (p.K.tau_bounds (α := p.α)).1
  set r := p.S.r n with hr
  set τ := p.K.tau p.α with hτdef
  have hr1 : 1 ≤ r := scale_one_le_r p.S n
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hT := (scale_T_bounds hS n).1
  rw [← hr, ← hτdef] at hT
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hmono : (p.S.capN (h + 8) : ℝ) ≤ p.S.capN (n + 8) := by
    have h1 : p.S.capN (h + 8) ≤ p.S.capN (n + 8) :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left
        (by exact_mod_cast excess_scale_m_mono p.S (show h + 8 + 1 ≤ n + 8 + 1 by omega))
        (cSharp_nonneg p))
    exact_mod_cast h1
  have hN := scale_capN_pow_le hS n (k := 1) (by omega)
    (c := 3.2 * 262 * Real.sqrt d) (by positivity) hA'
  rw [pow_one] at hN
  have hsmall : r ^ (τ / (10000 * d)) ≤ r ^ (τ / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
    exact tau_div_le hd hτ.le (by linarith only [hτ])
  have h1 : 3.2 * (262 * Real.sqrt d * (p.S.capN (h + 8) : ℝ) * p.S.r h) ≤
      r ^ (τ / 2) * r := by
    have h2 : 3.2 * 262 * Real.sqrt d * (p.S.capN (h + 8) : ℝ) ≤ r ^ (τ / 2) :=
      (mul_le_mul_of_nonneg_left hmono (by positivity)).trans (hN.trans hsmall)
    have h3 := mul_le_mul h2 (scale_r_mono p.S hh) (scale_r_pos p.S h).le
      (Real.rpow_nonneg hr0.le _)
    refine le_trans (le_of_eq ?_) h3
    ring
  have h120 : 120 ≤ r ^ (1.75 * τ + τ / 2) :=
    scale_const_le hS n hA (tau_div_le hd hτ.le (by linarith only [hτ]))
  have h2 : 40 * rBar p n ≤ r ^ (τ / 2) * r := by
    unfold rBar
    rw [← hr, ← hτdef]
    have h3 := mul_le_mul_of_nonneg_right h120 (Real.rpow_nonneg hr0.le (1 - 1.75 * τ))
    have h4 : r ^ (1.75 * τ + τ / 2) * r ^ (1 - 1.75 * τ) = r ^ (τ / 2) * r := by
      conv_rhs => rhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      ring
    rw [h4] at h3
    linarith only [h3]
  have h3 : 1 ≤ p.S.r (n + 1) := scale_one_le_r p.S _
  linarith only [h1, h2, h3, hT]

end Geometry

end IsotropicDrift.Construction

end
