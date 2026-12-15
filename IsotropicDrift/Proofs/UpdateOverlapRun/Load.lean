/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateTrialCap.CubeBound
import IsotropicDrift.Proofs.UpdateTrialCap.Incoming
import IsotropicDrift.Proofs.UpdateCompetitor.Cells

/-!
# The load bound at a centre from `e.upd.incoming` (Section 11)

The incoming bound `s_ν ‖f_ν‖_{L̲^{2d}(Q)} ≤ d_ν` on the cubes `Q` of side `s_ν` in the cube of side
`R_{ν-1}` about `z` gives, for a centre `z_c` within sup-distance `R_ν/2 + 2.7 s_{ν+1}` of `z`,
`s_{ν+1} ‖f_ν‖_{L̲^{2d}(B_{6 s_{ν+1}}(z_c))} ≤ C₁ l_ν d_ν` with `C₁ = C₁(d)`: the ball is covered by
the cubes of side `s_ν` (`trialCap_ball_norm_of_cubes`), which lie in the cube of side `R_{ν-1}` by
`R_{ν-1} ≥ R_ν + 19 s_{ν+1}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapRun

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ}

/-- `s_{ν+1} = l_ν s_ν` with `l_ν = substepRatio` a natural number (Section 11). -/
theorem ovrun_substep_multiple (p : ConstructionParams d) (n ν : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ substepScale p n (ν + 1) = m * substepScale p n ν ∧
      substepRatio p n ν = m := by
  set Δ := p.S.m (n + 1) - p.S.m n with hΔ
  have hmono : ν * Δ / nSub d ≤ (ν + 1) * Δ / nSub d :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine ⟨3 ^ ((ν + 1) * Δ / nSub d - ν * Δ / nSub d), Nat.one_le_pow _ _ (by norm_num), ?_⟩
  have h : substepScale p n (ν + 1) =
      ((3 ^ ((ν + 1) * Δ / nSub d - ν * Δ / nSub d) : ℕ) : ℝ) * substepScale p n ν := by
    unfold substepScale
    rw [← hΔ]
    push_cast
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hmono]
  refine ⟨h, ?_⟩
  have hpos : 0 < substepScale p n ν := by
    unfold substepScale ScaleParameters.r
    positivity
  rw [substepRatio, h, mul_div_cancel_right₀ _ hpos.ne']

/-- `R_ν + 19 s_{ν+1} ≤ R_{ν-1}` for `ν < n_sub` (Section 11), with `R_{-1} = R_0 + 20 s_1`. -/
theorem ovrun_workSideBefore_margin (p : ConstructionParams d) {n ν : ℕ}
    (hm : p.S.m n ≤ p.S.m (n + 1)) (hν : ν < nSub d) :
    workSide p n ν + 19 * substepScale p n (ν + 1) ≤
      (if ν = 0 then workSide p n 0 + 20 * substepScale p n 1 else workSide p n (ν - 1)) := by
  by_cases hν0 : ν = 0
  · subst hν0
    simp only [ite_true]
    have : (0 : ℝ) ≤ substepScale p n 1 := by
      unfold substepScale ScaleParameters.r
      positivity
    linarith only [this]
  · simp only [hν0, ite_false]
    obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
    simpa using trialCap_workSide_margin p hm (by omega : ν' + 1 < nSub d)

/-- **The load bound at a centre** (Section 11): `S ‖f‖_{L̲^{2d}(B_{6S}(z_c))} ≤ C₁ l D` from the
cube bounds `s_ν ‖f‖_{L̲^{2d}(Q)} ≤ D` on the cubes `Q` of side `s_ν` in `z + R_{ν-1} □₀`. -/
theorem ovrun_load_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d) (n ν : ℕ), ν < nSub d →
      p.S.m n ≤ p.S.m (n + 1) → ∀ (z zc : Fin d → ℤ) (f : Vec d → Vec d) (D : ℝ), 0 ≤ D →
      (∀ (c : Vec d) (r : ℝ), VecMemLp (2 * d : ℕ) (Metric.closedBall c r) f) →
      (∀ i, |(zc i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * substepScale p n (ν + 1)) →
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z)
          (if ν = 0 then workSide p n 0 + 20 * substepScale p n 1
            else workSide p n (ν - 1)) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) f ≤ ENNReal.ofReal D) →
      ENNReal.ofReal (substepScale p n (ν + 1)) * vecAvgLpNorm (2 * d : ℕ)
          (eBall (latticePoint zc) (6 * substepScale p n (ν + 1))) f ≤
        ENNReal.ofReal (C * substepRatio p n ν * D) := by
  obtain ⟨C, hC, hcov⟩ := trialCap_ball_norm_of_cubes d
  refine ⟨C, hC, fun p n ν hν hm z zc f D hD hf hzc hinc => ?_⟩
  obtain ⟨m, hm1, hSm, hratio⟩ := ovrun_substep_multiple p n ν
  have hs : 0 < substepScale p n ν := by
    unfold substepScale ScaleParameters.r
    positivity
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmargin := ovrun_workSideBefore_margin p hm hν
  have hq1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 1 ≤ 2 * d)
  have hq : ((2 * d : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hball : ∀ c r, VecMemLp (2 * d : ℕ) (eBall c r) f := fun c r i =>
    (hf c r i).mono_measure (Measure.restrict_mono (fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact ((norm_le_vecEuclideanNorm (x - c)).trans_lt hx).le) le_rfl)
  have hcube : ∀ c s, VecMemLp (2 * d : ℕ) (cube c s) f := fun c s i =>
    (hf c (s / 2) i).mono_measure (Measure.restrict_mono (fun x hx => by
      rw [Metric.mem_closedBall, dist_pi_le_iff (by
        have := (UpdateCompetitor.cmp_mem_cube.mp hx) i
        have h0 := abs_nonneg (x i - c i)
        linarith only [this, h0])]
      intro i
      rw [Real.dist_eq]
      exact (UpdateCompetitor.cmp_mem_cube.mp hx i).le) le_rfl)
  have key := hcov (latticePoint zc) (substepScale p n ν) hs m hm1 (2 * d : ℕ) hq1 hq f
    (by rw [← hSm]; exact hball _ _) D hD (fun k hk => by
      refine ⟨hcube _ _, hinc _ (fun w hw => ?_)⟩
      refine UpdateCompetitor.cmp_mem_cube.mpr fun i => ?_
      have h1 := UpdateCompetitor.cmp_mem_cube.mp hw i
      have h2 := hzc i
      have h3 : |(latticePoint zc + (substepScale p n ν / 2) • fun i => (k i : ℝ)) i -
          latticePoint zc i| ≤ 6 * ((m : ℝ) * substepScale p n ν) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
          abs_of_pos (half_pos hs)]
        have hk' : |((k i : ℤ) : ℝ)| ≤ 12 * (m : ℝ) := by
          have := hk i
          rw [← Int.cast_abs]
          exact_mod_cast this
        calc substepScale p n ν / 2 * |((k i : ℤ) : ℝ)|
            ≤ substepScale p n ν / 2 * (12 * (m : ℝ)) := by gcongr
          _ = 6 * ((m : ℝ) * substepScale p n ν) := by ring
      have hmS : substepScale p n ν ≤ (m : ℝ) * substepScale p n ν := by nlinarith only [hmr, hs]
      have e : w i - latticePoint z i = (w i - (latticePoint zc +
          (substepScale p n ν / 2) • fun i => (k i : ℝ)) i) +
          ((latticePoint zc + (substepScale p n ν / 2) • fun i => (k i : ℝ)) i -
            latticePoint zc i) + (latticePoint zc i - latticePoint z i) := by ring
      rw [e]
      have a1 := abs_add_le (w i - (latticePoint zc +
          (substepScale p n ν / 2) • fun i => (k i : ℝ)) i + ((latticePoint zc +
          (substepScale p n ν / 2) • fun i => (k i : ℝ)) i - latticePoint zc i))
        (latticePoint zc i - latticePoint z i)
      have a2 := abs_add_le (w i - (latticePoint zc +
          (substepScale p n ν / 2) • fun i => (k i : ℝ)) i) ((latticePoint zc +
          (substepScale p n ν / 2) • fun i => (k i : ℝ)) i - latticePoint zc i)
      have hzc' : |latticePoint zc i - latticePoint z i| ≤
          workSide p n ν / 2 + 2.7 * substepScale p n (ν + 1) := h2
      rw [hSm] at hzc' hmargin
      linarith only [a1, a2, h1, h3, hzc', hmS, hmargin, hs])
  rw [hSm, hratio]
  exact key

end IsotropicDrift.UpdateOverlapRun

end
