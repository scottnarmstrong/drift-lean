/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import IsotropicDrift.Foundations.LABlocks.OpNorm
public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
import IsotropicDrift.Foundations.StageZero.BlockBound
import IsotropicDrift.Foundations.LABlocks.Quadratic
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # The two-sided coarse-grained bound at stage zero -/

public section

open Matrix MeasureTheory
open scoped MatrixOrder

namespace IsotropicDrift.StageZero

open Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {a : PDE.Vec d → PDE.Mat d}

/-- The constant trial in e.cg.def (Section 6), used in
Section 10. -/
theorem coarse_quadratic_le_of_ae_le {μ M b : ℝ} {A : Mat2 d}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hne : U.Nonempty)
    (hell : EllipticOn U a μ M) (hA : IsCoarseGrained U a A) (X : Vec2 d)
    (hb : ∀ᵐ x ∂volume.restrict U, X ⬝ᵥ (blockMatrix (a x) *ᵥ X) ≤ b) :
    X ⬝ᵥ (A *ᵥ X) ≤ b := by
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  obtain ⟨p, q, rfl⟩ : ∃ p q : PDE.Vec d, X = Sum.elim p q :=
    ⟨X ∘ Sum.inl, X ∘ Sum.inr, (Sum.elim_comp_inl_inr X).symm⟩
  let X : Vec2 d := Sum.elim p q
  let f := fun x => (1 / 2 : ℝ) * (X ⬝ᵥ (blockMatrix (a x) *ᵥ X))
  obtain ⟨φ, hφ⟩ := exists_h10_zero hU
  have hmem : (⨍ x in U, f x) ∈ cgEnergies U a p q := by
    refine ⟨φ, fun _ => 0, ⟨fun _ => memLp_const 0, fun ψ => by simp [PDE.vecDot]⟩, ?_⟩
    simp only [f, X, hφ, add_zero]
  have hf : Integrable f (volume.restrict U) :=
    (hell.integrable_pairing (fun i => memLp_const (X i))
      (fun i => memLp_const (X i))).const_mul _
  have hle : (⨍ x in U, f x) ≤ ⨍ _x in U, (1 / 2 : ℝ) * b := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_ae hf (integrable_const _) (hb.mono fun x hx =>
        mul_le_mul_of_nonneg_left hx (by norm_num))) (inv_nonneg.mpr ENNReal.toReal_nonneg)
  rw [setAverage_const (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne] at hle
  have htrial := (hA.2 p q).2 hmem
  linarith only [htrial.trans hle]

/-- Stage-zero two-sided order and operator-norm bounds in Section 10,
using l.cg(c) (Section 6) for the lower bound. -/
theorem coarse_bounds {c₀ : ℝ} (h : IsCGData U a) (hne : U.Nonempty)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (ha : ∀ᵐ x ∂volume.restrict U, 1 ≤ PDE.symmPart (a x) ∧
      PDE.symmPart (a x) + (PDE.skewPart (a x))ᵀ * (PDE.symmPart (a x))⁻¹ *
        PDE.skewPart (a x) ≤ (1 + c₀) • 1) :
    coarseGrainedMatrix U a h ≤ (1 + 3 * Real.sqrt c₀) • 1 ∧
    (1 + 3 * Real.sqrt c₀)⁻¹ • 1 ≤ coarseGrainedMatrix U a h ∧
    OpNormLE (coarseGrainedMatrix U a h - 1) (3 * Real.sqrt c₀) := by
  obtain ⟨hU, hUb, μ, M, hell⟩ := isCGData_iff_exists_ellipticOn.mp h
  let A := coarseGrainedMatrix U a h
  let x := 3 * Real.sqrt c₀
  have hx : 0 ≤ x := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hA : IsCoarseGrained U a A :=
    (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec h).1
  have hHerm := Matrix.isHermitian_iff_isSymm.mpr hA.1
  have hu : A ≤ (1 + x) • 1 := le_smul_one_of_dot_mulVec_le hHerm fun X =>
    coarse_quadratic_le_of_ae_le hU hUb hne hell hA X
      (ha.mono fun _ hax => block_quadratic_le hc₀ hc₁ hax.1 hax.2 X)
  have hB : bSigma (d := d) 1 = 1 := by
    simp [bSigma, Matrix.fromBlocks_one]
  have hB' : bSigmaInvSqrt (d := d) 1 = 1 := by
    simp [bSigmaInvSqrt, Matrix.fromBlocks_one]
  have he := (matrixExcess_le_iff hA.1 one_pos hx).2
    (by rw [hB]; exact Matrix.le_iff.mp hu)
  have hl : (1 + x)⁻¹ • 1 ≤ A := by
    apply Matrix.le_iff.mpr
    simpa only [hB', Matrix.one_mul, Matrix.mul_one] using
      (coarseGrained_conj_inversion hU hUb hne hell hA one_pos).2 x he
  refine ⟨hu, hl, opNormLE_sub_one_of_loewner hHerm hx (?_ : (1 - x) • 1 ≤ A) hu⟩
  refine le_trans ?_ hl
  rw [Matrix.le_iff, ← sub_smul]
  apply PosSemidef.one.smul
  apply sub_nonneg.mpr
  rw [← one_div, le_div_iff₀ (by linarith only [hx] : 0 < 1 + x)]
  have hsq := sq_nonneg x
  nlinarith only [hsq]

/-- The centered entry bound at Section 10, in the almost-sure
form supplied by (A2). -/
theorem centered_entries {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d} {c₀ : ℝ}
    (h : ∀ ω, IsCGData U (a ω)) (hne : U.Nonempty)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (ha : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict U, 1 ≤ PDE.symmPart (a ω x) ∧
      PDE.symmPart (a ω x) + (PDE.skewPart (a ω x))ᵀ * (PDE.symmPart (a ω x))⁻¹ *
        PDE.skewPart (a ω x) ≤ (1 + c₀) • 1)
    (hm : ∀ i j, AEStronglyMeasurable (fun ω => coarseGrainedMatrix U (a ω) (h ω) i j) P) :
    ∀ᵐ ω ∂P, ∀ i j, |(coarseGrainedMatrix U (a ω) (h ω) -
      expectedMatrix (fun ω => coarseGrainedMatrix U (a ω) (h ω)) P) i j| ≤
      6 * Real.sqrt c₀ := by
  let A := fun ω => coarseGrainedMatrix U (a ω) (h ω)
  let c := 3 * Real.sqrt c₀
  have hb : ∀ᵐ ω ∂P, ∀ i j, |(A ω - 1) i j| ≤ c :=
    ha.mono fun ω hω i j =>
      abs_apply_le_of_opNormLE (coarse_bounds (h ω) hne hc₀ hc₁ hω).2.2 i j
  have hmean (i j : Fin d ⊕ Fin d) :
      |(expectedMatrix A P - 1) i j| ≤ c := by
    let f := fun ω => (A ω - 1) i j
    have hf : Integrable f P := by
      apply Integrable.of_bound ((hm i j).sub aestronglyMeasurable_const) c
      filter_upwards [hb] with ω hω
      exact (Real.norm_eq_abs _).symm ▸ hω i j
    have hmean_eq : (expectedMatrix A P - 1) i j = ∫ ω, f ω ∂P := by
      have hEq : (fun ω => A ω i j) = fun ω => f ω + (1 : Mat2 d) i j := by
        funext ω
        simp only [f, Matrix.sub_apply, sub_add_cancel]
      have hAi : Integrable (fun ω => A ω i j) P := hEq ▸ hf.add (integrable_const _)
      simp only [expectedMatrix, Matrix.sub_apply, Matrix.of_apply, f]
      rw [integral_sub hAi (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hmean_eq]
    have hmabs : ∫ ω, |f ω| ∂P ≤ ∫ _ω : Ω, c ∂P :=
      integral_mono_ae hf.abs (integrable_const _) (hb.mono fun ω hω => hω i j)
    rw [integral_const, probReal_univ, one_smul] at hmabs
    exact abs_integral_le_integral_abs.trans hmabs
  filter_upwards [hb] with ω hω i j
  have heq : (A ω - expectedMatrix A P) i j =
      (A ω - 1) i j - (expectedMatrix A P - 1) i j := by
    simp only [Matrix.sub_apply, sub_sub_sub_cancel_right]
  rw [heq]
  calc
    _ ≤ |(A ω - 1) i j| + |(expectedMatrix A P - 1) i j| := abs_sub _ _
    _ ≤ c + c := add_le_add (hω i j) (hmean i j)
    _ = _ := by dsimp [c]; ring

end IsotropicDrift.StageZero
