/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.StageZero.CubeTail
public import IsotropicDrift.Frozen.Defs.ExcessAtMost
public import IsotropicDrift.Construction.ScaleFormulas
import IsotropicDrift.Foundations.GeomTopo.LatticeShells
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.RemainingRows
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # The excess clause of the stage-zero good event -/

public section

open MeasureTheory Matrix
open scoped ENNReal MatrixOrder

namespace IsotropicDrift.StageZero

open Foundations

private theorem base_le_shifted {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (j : ℕ) : S.mBase ≤ S.mShifted j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ScaleParameters.mShifted]
    apply ih.trans
    apply (Nat.cast_le (α := ℝ)).mp
    have ht := K.tau_pos S.one_lt_alpha
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [ht])).trans (Nat.le_ceil _)

private theorem center_mem_latticeBall {d R : ℕ} (z y : Fin d → ℤ) {r : ℝ}
    (hr : 0 < r) (h : cube (latticePoint y) r ⊆ cube (latticePoint z) (4 * (R : ℝ))) :
    y ∈ latticeBall z (2 * R) := by
  have hmem : latticePoint y ∈ cube (latticePoint y) r :=
    fun i _ => ⟨by linarith only [hr], by linarith only [hr]⟩
  rw [latticeBall, Fintype.mem_piFinset]
  intro i
  apply Finset.mem_Icc.mpr
  have h := h hmem i (Set.mem_univ i)
  change (z i : ℝ) - 4 * (R : ℝ) / 2 < y i ∧
    (y i : ℝ) < (z i : ℝ) + 4 * (R : ℝ) / 2 at h
  have hlo : (z i : ℝ) - 2 * (R : ℝ) ≤ y i := by linarith only [h.1]
  have hhi : (y i : ℝ) ≤ (z i : ℝ) + 2 * (R : ℝ) := by linarith only [h.2]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- The full excess failure bound in Section 10. Index j
represents the paper's j - 2. The tolerance ε at each of these scales is
at least ε_j, as required of the stage-zero ladder (Appendix A).
The only contraction input is the printed bound at Section 4. -/
theorem excess_failure {d : ℕ} (hd : 3 ≤ d) (K : DimensionalConstants d)
    (C : ℝ) (hC : 0 ≤ C) {α : ℝ} (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
        IsRandomEnvironment a bs → Stationarity P a bs →
        ∀ η : ℝ, ScaleDecomposition P 1 η α a bs →
        ∀ (hData : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R → ∀ ω, IsCGData (cube x R) (a ω)),
          (∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 1 ≤ PDE.symmPart (a ω x) ∧
            PDE.symmPart (a ω x) + (PDE.skewPart (a ω x))ᵀ * (PDE.symmPart (a ω x))⁻¹ *
              PDE.skewPart (a ω x) ≤ (1 + K.c0) • 1) →
          ∀ (z : Fin d → ℤ) (σ : ℝ) (ε : Fin 3 → ℝ), 1 ≤ σ → σ ≤ 1 + K.c0 →
          (∀ j : Fin 3, (1 / 10 ^ 4 : ℝ) * ((3 : ℝ) ^ S.mShifted j) ^ (-K.tau α) ≤ ε j) →
          (∀ j : Fin 3, matrixExcess (expectedMatrix (fun ω => coarseGrainedMatrix _ _
            (hData 0 (3 ^ (S.mShifted j / 2)) (by positivity) ω)) P) σ ≤
              C * (3 : ℝ) ^ (-K.gammaA * ((S.mShifted j / 2 : ℕ) : ℝ)) * Real.sqrt K.c0) →
          P {ω | ∃ (j : Fin 3) (y : Fin d → ℤ),
            cube (latticePoint y) ((3 : ℝ) ^ S.mShifted j) ⊆ cube (latticePoint z) (4 * S.r 0) ∧
            ¬ ExcessAtMost (cube (latticePoint y) ((3 : ℝ) ^ S.mShifted j)) (a ω) σ (ε j)} ≤
            ENNReal.ofReal ((1 / 2) * Real.exp (-(S.m 0 : ℝ) ^ 2)) := by
  classical
  obtain ⟨M₁, hM₁⟩ := cube_excess_tail hd K C hC hα
  obtain ⟨M₂, hM₂⟩ := ScaleParameters.eventually_stagezero_exponential K hd (α := α)
  refine ⟨max M₁ M₂, ?_⟩
  intro S hS Ω _ P _ a bs henv hstat η hscale hData ha z σ ε hσ hσu hε hcontr
  let R : ℕ := 3 ^ S.m 0
  let L := latticeBall z (2 * R)
  let ι := Fin 3 × {y // y ∈ L}
  let F (i : ι) := {ω | ε i.1 < matrixExcess (coarseGrainedMatrix _ _
    (hData (latticePoint i.2.1) (3 ^ S.mShifted i.1) (by positivity) ω)) σ}
  let T := 2 * (3 : ℝ) ^ d * (2 * (d : ℝ)) ^ 2 *
    Real.exp (-2 * ((3 : ℝ) ^ S.mBase) ^ (1 / 2 : ℝ))
  have hT (i : ι) : P (F i) ≤ ENNReal.ofReal T :=
    hM₁ S.mBase (S.mShifted i.1) ((le_max_left _ _).trans hS) (base_le_shifted S i.1)
      P a bs henv hstat η hscale hData ha i.2.1 σ (ε i.1) hσ hσu (hε i.1) (hcontr i.1)
  have hr : S.r 0 = (R : ℝ) := by simp [ScaleParameters.r, R]
  refine (measure_mono (t := ⋃ i, F i) ?_).trans ((measure_iUnion_le F).trans ?_)
  · intro ω hω
    obtain ⟨j, y, hsub, hfail⟩ := hω
    have hp : 0 < (3 : ℝ) ^ S.mShifted j := by positivity
    have hy := center_mem_latticeBall z y hp (hr ▸ hsub)
    let i : ι := (j, ⟨y, hy⟩)
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hD := hData (latticePoint y) ((3 : ℝ) ^ S.mShifted j) hp ω
    exact lt_of_not_ge fun he => hfail ⟨hD, coarseGrainedMatrix _ _ hD,
      (coarseGrainedMatrix_spec hD).1, he⟩
  · rw [tsum_fintype]
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hT i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hR : (1 : ℝ) ≤ R := by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (3 : ℕ)) (n := S.m 0))
    have hcount : (Fintype.card ι : ℝ) ≤ 3 * (5 * S.r 0) ^ d := by
      have he : (Fintype.card ι : ℝ) = 3 * (4 * (R : ℝ) + 1) ^ d := by
        dsimp [ι, L]
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_latticeBall]
        push_cast
        ring
      rw [he, hr]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hR]) _) (by norm_num)
    refine (mul_le_mul_of_nonneg_right hcount (by dsimp [T]; positivity)).trans ?_
    convert hM₂ S ((le_max_right _ _).trans hS) 0 using 1
    dsimp [T]
    ring

end IsotropicDrift.StageZero
