/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Contraction.MeanProperties
public import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
public import IsotropicDrift.Frozen.Defs.Stationarity
import IsotropicDrift.Proofs.Contraction.ChildLaws
import IsotropicDrift.Foundations.StageZero.TilingBound
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.LABlocks.Quadratic
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # Monotonicity of the triadic mean

Stationarity gives a common expectation on the children. Averaging the
deterministic subadditivity inequality then gives Section 10.
-/

public section

open PDE Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

namespace IsotropicDrift.Proofs.Contraction

open Foundations
open Foundations.ContractionClaim

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {c : Ω → CoeffField d} {c₀ : ℝ}

/-- The child-grid centers at the triadic scales are native lattice points. -/
theorem childCenter_zero_pow (m q : ℕ) (i : Fin d → Fin (2 * q + 1)) :
    childCenter 0 ((3 : ℝ) ^ m) q i = latticePoint (DriftLimit.tileCenter 0 m q i) := by
  ext j
  rw [childCenter_apply]
  simp only [Pi.zero_apply, latticePoint, DriftLimit.tileCenter, Pi.zero_apply, zero_add,
    Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  exact mul_comm _ _

/-- The expected coarse-grained matrix on a translated triadic cube agrees
with the mean at the origin. -/
theorem expected_tile_eq_center (hm : Measurable (Function.uncurry c))
    (hstat : Stationarity P c (fun _ _ _ => 0))
    (z : Fin d → ℤ) {R : ℝ} (hR : 0 < R)
    (hz : ∀ ω, IsCGData (cube (latticePoint z) R) (c ω))
    (h₀ : ∀ ω, IsCGData (cube 0 R) (c ω)) :
    expectedMatrix (fun ω => coarseGrainedMatrix _ _ (hz ω)) P =
      expectedMatrix (fun ω => coarseGrainedMatrix _ _ (h₀ ω)) P := by
  have he := identDistrib_coarseGrainedMatrix_of_centered_law hR hz h₀
    (identDistrib_centeredCoefficientDatum hm hstat z R)
  ext i j
  exact (he.comp (measurable_id.eval_matrix (i := i) (j := j))).integral_eq

/-- The expected coarse-grained matrix decreases with the triadic index. -/
theorem expected_triadic_antitone [IsProbabilityMeasure P]
    (hm : Measurable (Function.uncurry c)) (hstat : Stationarity P c (fun _ _ _ => 0))
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (he : ∀ ω, ∀ᵐ x ∂(volume : Measure (Vec d)), IsEllipticMatrix 1 (1 + c₀) (c ω x)) :
    Antitone (fun j => expectedMatrix (fun ω =>
      coarseGrainedMatrix (triadicCube d j) (c ω) (cube_cgData hm he 0 (3 ^ j) ω)) P) := by
  apply antitone_nat_of_succ_le
  intro j
  let R : ℝ := 3 ^ j
  have hR : 0 < R := by positivity
  let U := triadicCube d (j + 1)
  let A (ω : Ω) := coarseGrainedMatrix U (c ω) (cube_cgData hm he 0 (3 ^ (j + 1)) ω)
  let A₀ (ω : Ω) := coarseGrainedMatrix (triadicCube d j) (c ω) (cube_cgData hm he 0 R ω)
  let ι := Fin d → Fin (2 * 1 + 1)
  let z (i : ι) := DriftLimit.tileCenter 0 j 1 i
  let B (i : ι) (ω : Ω) := coarseGrainedMatrix (cube (latticePoint (z i)) R)
    (c ω) (cube_cgData hm he (latticePoint (z i)) R ω)
  let C : ℝ := ((3 : ℝ) ^ d)⁻¹
  have hz : latticePoint (0 : Fin d → ℤ) = 0 := by
    funext i
    exact Int.cast_zero
  have hU : cube (latticePoint (0 : Fin d → ℤ)) (((2 * 1 + 1 : ℕ) : ℝ) * R) = U := by
    change cube (latticePoint (0 : Fin d → ℤ)) (((2 * 1 + 1 : ℕ) : ℝ) * R) =
      cube 0 ((3 : ℝ) ^ (j + 1))
    rw [hz, pow_succ']
    rfl
  have hdet (ω : Ω) : A ω ≤ C • ∑ i, B i ω := by
    have hh := StageZero.coarse_le_tile_average (d := d) 0 j 1 (c ω)
      (hU.symm ▸ cube_cgData hm he 0 (3 ^ (j + 1)) ω)
      (fun i => cube_cgData hm he (latticePoint (z i)) R ω)
    change coarseGrainedMatrix (cube (latticePoint (0 : Fin d → ℤ))
      (((2 * 1 + 1 : ℕ) : ℝ) * R)) (c ω) _ ≤
        C • ∑ i, B i ω at hh
    convert hh using 1
    have congr_dom {V W : Set (Vec d)} (e : V = W)
        (hV : IsCGData V (c ω)) (hW : IsCGData W (c ω)) :
        coarseGrainedMatrix V (c ω) hV = coarseGrainedMatrix W (c ω) hW := by
      subst W
      rfl
    exact congr_dom hU.symm _ _
  have hI := integrable_coarseGrainedMatrix_cube (P := P) hm hc₀ hc₁ he
    0 (by positivity : 0 < (3 : ℝ) ^ (j + 1)) (cube_cgData hm he 0 _)
  have hIB (i : ι) (α β) : Integrable (fun ω => B i ω α β) P :=
    integrable_coarseGrainedMatrix_cube (P := P) hm hc₀ hc₁ he
      (latticePoint (z i)) hR (cube_cgData hm he (latticePoint (z i)) R) α β
  have hmean (i : ι) : expectedMatrix (B i) P = expectedMatrix A₀ P :=
    expected_tile_eq_center hm hstat (z i) hR (cube_cgData hm he _ _)
      (cube_cgData hm he 0 R)
  let S : Ω → Mat2 d := fun ω => C • ∑ i, B i ω
  have hIS (i j : Fin d ⊕ Fin d) : Integrable (fun ω => S ω i j) P := by
    simp only [S, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    exact (integrable_finsetSum _ (fun t _ => hIB t i j)).const_mul _
  have hS : expectedMatrix S P = expectedMatrix A₀ P := by
    ext i j
    simp only [expectedMatrix, of_apply, S, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, integral_const_mul]
    rw [integral_finsetSum _ (fun t _ => hIB t i j)]
    have hentry (t : ι) : (∫ ω, B t ω i j ∂P) = ∫ ω, A₀ ω i j ∂P :=
      congrArg (fun M : Mat2 d => M i j) (hmean t)
    have hcard : (Fintype.card ι : ℝ) = 3 ^ d := by
      dsimp only [ι]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        show 2 * 1 + 1 = 3 by decide]
    simp only [hentry, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C, hcard]
    rw [← mul_assoc, inv_mul_cancel₀ (show (3 : ℝ) ^ d ≠ 0 by positivity), one_mul]
  have hSymA : (expectedMatrix A P).IsHermitian := by
    have h (ω : Ω) := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp
      (IsotropicDrift.coarseGrainedMatrix_spec (cube_cgData hm he 0 (3 ^ (j + 1)) ω)).1
    apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (h ω).1.apply i j)
  have hSym₀ : (expectedMatrix A₀ P).IsHermitian := by
    have h (ω : Ω) := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp
      (IsotropicDrift.coarseGrainedMatrix_spec (cube_cgData hm he 0 R ω)).1
    apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (h ω).1.apply i j)
  change expectedMatrix A P ≤ expectedMatrix A₀ P
  apply le_of_dot_mulVec_le (hSym₀.sub hSymA)
  intro x
  rw [← hS, quadratic_expectedMatrix A hI, quadratic_expectedMatrix S hIS]
  have hint {F : Ω → Mat2 d} (hF : ∀ i j, Integrable (fun ω => F ω i j) P) :
      Integrable (fun ω => x ⬝ᵥ F ω *ᵥ x) P := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun k _ => ((hF i k).mul_const (x k)).const_mul (x i)
  exact integral_mono (hint hI) (hint hIS) (fun ω => dot_mulVec_le_of_le (hdet ω) x)

end IsotropicDrift.Proofs.Contraction

end
