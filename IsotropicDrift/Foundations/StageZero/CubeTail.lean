/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.StageZero.Stationary
public import IsotropicDrift.Foundations.StageZero.Scales
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.StageZero.ClassAverage
import IsotropicDrift.Foundations.StageZero.CoarseBounds
import IsotropicDrift.Foundations.StageZero.TilingBound
import IsotropicDrift.Foundations.StageZero.Concentration
import IsotropicDrift.Foundations.StageZero.Excess
import IsotropicDrift.Foundations.CoarseGrainedMeas.FrozenMatrix
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # A stage-zero excess tail for one cube -/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal MatrixOrder

namespace IsotropicDrift.StageZero

open Foundations DriftLimit

private theorem translate_cube {d : ℕ} (z : PDE.Vec d) (r : ℝ) :
    PDE.translateSet z (cube 0 r) = cube z r := by
  ext x
  rw [PDE.mem_translateSet_iff_sub_mem]
  constructor <;> intro h i hi
  · have hh := h i hi
    change (0 : ℝ) - r / 2 < x i - z i ∧ x i - z i < 0 + r / 2 at hh
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  · have hh := h i hi
    change z i - r / 2 < x i ∧ x i < z i + r / 2 at hh
    change (0 : ℝ) - r / 2 < x i - z i ∧ x i - z i < 0 + r / 2
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

private theorem cube_has_center {d : ℕ} (x : PDE.Vec d) {r : ℝ} (hr : 0 < r) :
    x ∈ cube x r := fun i _ => ⟨by linarith only [hr], by linarith only [hr]⟩

private theorem coarseGrained_congr {d : ℕ} {U V : Set (PDE.Vec d)}
    {a : PDE.Vec d → PDE.Mat d} (e : U = V) (hU : IsCGData U a) (hV : IsCGData V a) :
    coarseGrainedMatrix U a hU = coarseGrainedMatrix V a hV := by
  subst V
  rfl

/-- The probability estimate for one integer-centered cube in Section 10.
The displayed mean-excess hypothesis is t.contraction (Section 4)
at m = floor(m_j/2), with reference scalar σ at m₀. -/
theorem cube_excess_tail {d : ℕ} (hd : 3 ≤ d) (K : DimensionalConstants d)
    (C : ℝ) (hC : 0 ≤ C) {α : ℝ} (hα : 1 < α) :
    ∃ M : ℕ, ∀ mBase mj : ℕ, M ≤ mBase → mBase ≤ mj →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
        IsRandomEnvironment a bs → Stationarity P a bs →
        ∀ η : ℝ, ScaleDecomposition P 1 η α a bs →
        ∀ (hData : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R → ∀ ω, IsCGData (cube x R) (a ω)),
          (∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 1 ≤ PDE.symmPart (a ω x) ∧
            PDE.symmPart (a ω x) + (PDE.skewPart (a ω x))ᵀ * (PDE.symmPart (a ω x))⁻¹ *
              PDE.skewPart (a ω x) ≤ (1 + K.c0) • 1) →
          ∀ (z : Fin d → ℤ) (σ ε : ℝ), 1 ≤ σ → σ ≤ 1 + K.c0 →
          (1 / 10 ^ 4 : ℝ) * ((3 : ℝ) ^ mj) ^ (-K.tau α) ≤ ε →
          matrixExcess (expectedMatrix (fun ω => coarseGrainedMatrix _ _
            (hData 0 (3 ^ (mj / 2)) (by positivity) ω)) P) σ ≤
            C * (3 : ℝ) ^ (-K.gammaA * ((mj / 2 : ℕ) : ℝ)) * Real.sqrt K.c0 →
          P {ω | ε < matrixExcess (coarseGrainedMatrix _ _
            (hData (latticePoint z) (3 ^ mj) (by positivity) ω)) σ} ≤
            ENNReal.ofReal (2 * (3 : ℝ) ^ d * (2 * (d : ℝ)) ^ 2 *
              Real.exp (-2 * ((3 : ℝ) ^ mBase) ^ (1 / 2 : ℝ))) := by
  classical
  obtain ⟨M₁, hM₁⟩ := mean_excess_le_quarter K C hC hα
  obtain ⟨M₂, hM₂⟩ := class_exponent_lower d hd
  refine ⟨max 1 (max M₁ M₂), ?_⟩
  intro mBase mj hbase hj Ω _ P _ a bs henv hstat η hscale hData ha z σ ε hσ hσu hε hcontr
  let m := mj / 2
  let N : ℕ := 3 ^ (mj - m - 1)
  have hN : 0 < N := pow_pos (by decide) _
  let q : ℕ := (N * 3 - 1) / 2
  have hodd : Odd N := (by decide : Odd (3 : ℕ)).pow
  have hq : N * 3 = 2 * q + 1 := by
    obtain ⟨u, hu⟩ := hodd
    dsimp [q]
    omega
  have hmj : 1 ≤ mj := ((le_max_left _ _).trans hbase).trans hj
  have hpow : (↑(2 * q + 1 : ℕ) : ℝ) * (3 : ℝ) ^ m = 3 ^ mj := by
    rw [← hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    change (3 : ℝ) ^ (mj - m - 1) * 3 * 3 ^ m = 3 ^ mj
    rw [← pow_succ, ← pow_add, show mj - m - 1 + 1 + m = mj by dsimp [m]; omega]
  let H : ℝ := 3 ^ m
  have hH : 0 < H := by dsimp [H]; positivity
  let U := cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * H)
  let I := Fin d → Fin (2 * q + 1)
  let w (i : I) := tileCenter z m q i
  let V (i : I) := cube (latticePoint (w i)) H
  let hU (ω : Ω) : IsCGData U (a ω) := hData _ _ (by positivity) ω
  let hV (i : I) (ω : Ω) : IsCGData (V i) (a ω) := hData _ _ hH ω
  let X := expectedMatrix (fun ω => coarseGrainedMatrix _ _ (hData 0 H hH ω)) P
  let A (ω : Ω) := coarseGrainedMatrix U (a ω) (hU ω)
  let B (i : I) (ω : Ω) := coarseGrainedMatrix (V i) (a ω) (hV i ω)
  let Y (i : I) (ω : Ω) := B i ω - X
  let s : ℝ := ε / (16 * d)
  have hεp : 0 ≤ ε := (by positivity : 0 ≤ (1 / 10 ^ 4 : ℝ) *
    ((3 : ℝ) ^ mj) ^ (-K.tau α)).trans hε
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hσ₂ : σ ≤ 2 := hσu.trans (by linarith only [K.c0_le])
  have hqMean : matrixExcess X σ ≤ ε / 4 :=
    hM₁ mj (((le_max_left M₁ M₂).trans (le_max_right 1 _)).trans (hbase.trans hj))
      X σ ε hcontr hε
  have hmean (i : I) : expectedMatrix (B i) P = X := by
    let hT (ω : Ω) : IsCGData (PDE.translateSet (latticePoint (w i)) (cube 0 H)) (a ω) :=
      (translate_cube _ _).symm ▸ hV i ω
    have h := expected_coarseGrained_translate P henv hstat (cube 0 H) (w i)
      (hData 0 H hH) hT
    have heq : (fun ω => coarseGrainedMatrix _ _ (hT ω)) = B i := by
      funext ω
      exact coarseGrained_congr (translate_cube _ _) (hT ω) (hV i ω)
    rwa [heq] at h
  have hBlocal (i : I) : Measurable[fieldSigma a bs 0 (V i)] (B i) :=
    measurable_coarseGrainedMatrix_fieldSigma 0 (isOpen_cube _ _)
      (hV i (Classical.choice (nonempty_of_isProbabilityMeasure P))).2.1 (hV i)
  have hBmeas (i : I) : Measurable (B i) :=
    (hBlocal i).mono (fieldSigma_le henv 0 (V i)) le_rfl
  have hYb (i : I) : ∀ᵐ ω ∂P, ∀ l k, |Y i ω l k| ≤ 6 * Real.sqrt K.c0 := by
    have hh := centered_entries P (hV i) ⟨_, cube_has_center _ hH⟩ K.c0_pos.le
      (K.c0_le.trans (by norm_num))
      (ha.mono fun _ h => h.filter_mono (ae_mono Measure.restrict_le_self))
      (fun l k => ((hBmeas i).eval_matrix (i := l) (j := k)).aestronglyMeasurable)
    change ∀ᵐ ω ∂P, ∀ l k, |(B i ω - expectedMatrix (B i) P) l k| ≤ _ at hh
    rwa [hmean i] at hh
  have hYmeas (i : I) (l k : Fin d ⊕ Fin d) : Measurable (fun ω => Y i ω l k) := by
    exact ((hBmeas i).eval_matrix (i := l) (j := k)).sub measurable_const
  have hYcenter (i : I) (l k : Fin d ⊕ Fin d) : (∫ ω, Y i ω l k ∂P) = 0 := by
    have hInt : Integrable (fun ω => Y i ω l k) P :=
      Integrable.of_bound (hYmeas i l k).aestronglyMeasurable _ ((hYb i).mono fun ω h =>
        (Real.norm_eq_abs _).symm ▸ h l k)
    have hIntB : Integrable (fun ω => B i ω l k) P := by
      convert hInt.add (integrable_const (X l k)) using 1
      funext ω
      exact (sub_add_cancel (B i ω l k) (X l k)).symm
    have hh := congrFun (congrFun (hmean i) l) k
    change (∫ ω, B i ω l k ∂P) = X l k at hh
    change (∫ ω, B i ω l k - X l k ∂P) = 0
    rw [integral_sub hIntB (integrable_const _), integral_const, probReal_univ, one_smul, hh, sub_self]
  let J := Fin d → Fin N
  let κ := Fin d → Fin 3
  let β := (Fin d ⊕ Fin d)
  let E (p : κ × β × β) := {ω | s <
    |(∑ j : J, Y (tileClassEquiv hq (p.1, j)) ω p.2.1 p.2.2) / ((N : ℝ) ^ d)|}
  let L := Real.exp (-2 * ((3 : ℝ) ^ mBase) ^ (1 / 2 : ℝ))
  have ht (p : κ × β × β) : P (E p) ≤ ENNReal.ofReal (2 * L) := by
    let f (j : J) (ω : Ω) := Y (tileClassEquiv hq (p.1, j)) ω p.2.1 p.2.2
    have hInd : iIndepFun f P :=
      tileClass_independent hq z m p.1 P hscale fun j => by
        have hf : Measurable (fun x : ℝ => x - X p.2.1 p.2.2) :=
          measurable_id.sub measurable_const
        let : MeasurableSpace Ω := fieldSigma a bs 0 (V (tileClassEquiv hq (p.1, j)))
        exact hf.comp ((hBlocal (tileClassEquiv hq (p.1, j))).eval_matrix
          (i := p.2.1) (j := p.2.2))
    have he : (Fintype.card J : ℝ) = (N : ℝ) ^ d := by simp [J]
    have hcard : (3 : ℝ) ^ (-(d : ℝ)) * ((3 : ℝ) ^ mj) ^ ((d : ℝ) / 2) ≤
        Fintype.card J := by
      rw [he]
      simpa only [N, Nat.cast_pow, Nat.cast_ofNat, m] using class_card_lower d mj
    let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have h := class_average_tail P f K.c0_pos hs hcard hInd
      (fun j => (hYmeas _ _ _).aemeasurable) (fun j => (hYb _).mono fun _ h => h _ _)
      (fun j => hYcenter _ _ _)
    rw [he] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
    have hExp := hM₂ K α mBase mj
      (((le_max_right M₁ M₂).trans (le_max_right 1 _)).trans hbase) hj ε hε
    simpa only [L, s, neg_div, neg_mul] using neg_le_neg hExp
  have hbad : {ω | ε < matrixExcess (A ω) σ} ⊆ ⋃ p, E p := by
    intro ω hω
    by_contra hnot
    have htest (p : κ × β × β) : ω ∉ E p :=
      fun hp => hnot (Set.mem_iUnion.mpr ⟨p, hp⟩)
    have hYnorm := opNormLE_tile_average hq (fun i => Y i ω)
      (fun k l j => le_of_not_gt (htest (k, l, j)))
    let c : ℝ := (((2 * q + 1 : ℕ) : ℝ) ^ d)⁻¹
    let D := c • ∑ i, Y i ω
    have hXsym : X.IsSymm := by
      ext i j
      simp only [X, expectedMatrix, transpose_apply, Matrix.of_apply]
      congr 1
      funext ω'
      exact (coarseGrainedMatrix_spec (hData 0 H hH ω')).1.1.apply _ _
    have hDsym : D.IsSymm := by
      unfold D Matrix.IsSymm
      rw [transpose_smul, transpose_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ =>
        ((coarseGrainedMatrix_spec (hV i ω)).1.1.sub hXsym).eq
    have hEq : X + D = c • ∑ i, B i ω := by
      have hc : c * Fintype.card I = (1 : ℝ) := by
        have hcard : (Fintype.card I : ℝ) = (((2 * q + 1 : ℕ) : ℝ) ^ d) := by simp [I]
        rw [hcard]
        exact inv_mul_cancel₀ (by positivity)
      simp only [D, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hc, one_smul]
      abel
    have hsub : A ω ≤ X + D := by
      rw [hEq]
      exact coarse_le_tile_average z m q (a ω) (hU ω) (fun i => hV i ω)
    have hnorm : OpNormLE D (ε / 8) := by
      convert hYnorm using 1
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      dsimp [s]
      field_simp
      ring
    have hEx := excess_le_quarter_add_two (coarseGrainedMatrix_spec (hU ω)).1.1 hXsym hDsym
      hσ hσ₂ hεp (by positivity) hsub hqMean hnorm
    exact (not_lt_of_ge (hEx.trans (by linarith only [hεp]))) hω
  have hUnion := (measure_mono (μ := P) hbad).trans (measure_iUnion_le E)
  rw [tsum_fintype] at hUnion
  have hSum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => ht p)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hSum
  have hFinal := hUnion.trans hSum
  rw [show A = (fun ω => coarseGrainedMatrix _ _
      (hData (latticePoint z) (3 ^ mj) (by positivity) ω)) by
    funext ω
    exact coarseGrained_congr (congrArg (cube (latticePoint z)) hpow) _ _] at hFinal
  convert hFinal using 2
  simp only [κ, β, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, L]
  ring

end IsotropicDrift.StageZero
