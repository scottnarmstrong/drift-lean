/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.IsDriftLimit

/-!
# Non-vacuity of the standing assumptions: the deterministic environment

The standing premises of Theorems A, A (explicit) and B, namely `IsRandomEnvironment`,
`Stationarity` (A1), `Ellipticity` (A2), `ScaleDecomposition` (A3), `SignedPermutationSymmetry`
(A4) and `IsDriftLimit`, are jointly satisfiable for every `d` and all `lam ≤ Lam`, `η`, `α`.
The environment is `Ω = PUnit` with the Dirac measure, `a ≡ lam • 1`, `bs ≡ 0`, `b ≡ 0`.
No premise forces randomness or a nonzero drift; ellipticity forces `a = lam • 1` only in that
the constant `lam` must lie in `[lam, Lam]`, so `a ≡ 1` is replaced by `a ≡ lam • 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u

namespace IsotropicDrift.NonVacuity

variable {d : ℕ}

/-- The deterministic coefficient field `lam • 1`. -/
noncomputable def constA (d : ℕ) (lam : ℝ) : PUnit.{u + 1} → PDE.Vec d → PDE.Mat d :=
  fun _ _ => lam • (1 : PDE.Mat d)

/-- The vanishing drift sequence. -/
def zeroBs (d : ℕ) : ℕ → PUnit.{u + 1} → PDE.Vec d → PDE.Vec d := fun _ _ _ => 0

private theorem matVecMul_smul_one (c : ℝ) (ξ : PDE.Vec d) :
    PDE.matVecMul (c • (1 : PDE.Mat d)) ξ = c • ξ := by
  ext i
  simp [PDE.matVecMul, Matrix.smul_apply, Matrix.one_apply, Finset.sum_ite_eq]

private theorem isRandomEnvironment (lam : ℝ) :
    IsRandomEnvironment (constA.{u} d lam) (zeroBs.{u} d) :=
  ⟨measurable_const, fun _ => measurable_const⟩

private theorem stationarity (lam : ℝ) :
    Stationarity (Measure.dirac PUnit.unit.{u + 1}) (constA.{u} d lam) (zeroBs.{u} d) := by
  intro z
  rfl

private theorem ellipticity {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) :
    Ellipticity (Measure.dirac PUnit.unit.{u + 1}) lam Lam (constA.{u} d lam) := by
  have hL : 0 < Lam := hlam.trans_le hle
  refine Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun x ξ => ?_
  have hinv : (lam • (1 : PDE.Mat d))⁻¹ = lam⁻¹ • (1 : PDE.Mat d) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  have hq : PDE.vecDot ξ (lam • ξ) = lam * PDE.vecNormSq ξ := by
    simp only [PDE.vecNormSq, PDE.vecDot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq' : PDE.vecDot ξ (lam⁻¹ • ξ) = lam⁻¹ * PDE.vecNormSq ξ := by
    simp only [PDE.vecNormSq, PDE.vecDot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [constA, matVecMul_smul_one, hinv, hq, hq']
  refine ⟨le_rfl, ?_⟩
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hlam hle) (PDE.vecNormSq_nonneg ξ)

private theorem eq_empty_or_univ (t : Set PUnit.{u + 1}) : t = ∅ ∨ t = Set.univ := by
  rcases t.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr (Set.eq_univ_of_forall fun y => by rwa [Subsingleton.elim y x])

private theorem increment_zero (m : ℕ) (ω : PUnit.{u + 1}) :
    (fun x => PDE.vecEuclideanNorm (increment (zeroBs.{u} d) m ω x)) = 0 := by
  ext x
  cases m <;> simp [increment, zeroBs, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]

private theorem scaleDecomposition (lam η α : ℝ) :
    ScaleDecomposition (Measure.dirac PUnit.unit.{u + 1}) lam η α (constA.{u} d lam)
      (zeroBs.{u} d) := by
  intro m
  refine ⟨fun _ _ _ _ _ => by
    rw [Indep_iff]
    intro t₁ t₂ _ _
    rcases eq_empty_or_univ t₁ with rfl | rfl <;> simp, fun z t _ => ?_⟩
  have h0 : ∀ ω : PUnit.{u + 1}, avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ m))
      (fun x => PDE.vecEuclideanNorm (increment (zeroBs.{u} d) m ω x)) = 0 := fun ω => by
    rw [increment_zero, avgLpNorm]
    exact eLpNorm_zero
  have hempty : {ω : PUnit.{u + 1} | ENNReal.ofReal (t * (η * lam * (3 : ℝ) ^ (-(α * m)))) <
      avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ m))
        (fun x => PDE.vecEuclideanNorm (increment (zeroBs.{u} d) m ω x))} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    rw [Set.mem_ofPred_eq, h0 ω] at hω
    exact not_lt_zero hω
  rw [hempty]
  simp

private theorem symmetry (lam : ℝ) :
    SignedPermutationSymmetry (Measure.dirac PUnit.unit.{u + 1}) (constA.{u} d lam)
      (zeroBs.{u} d) := by
  intro R hR
  have h1 : R.transpose * R = 1 := hR.transpose_mul_self
  have h2 : ∀ x : PDE.Vec d, R.transpose * constA.{u} d lam PUnit.unit x * R =
      constA.{u} d lam PUnit.unit x := by
    intro x
    simp only [constA, Matrix.mul_smul, Matrix.smul_mul, mul_one, h1]
  have h3 : PDE.matVecMul R.transpose (0 : PDE.Vec d) = 0 := by
    ext i
    simp [PDE.matVecMul]
  congr 1
  funext ω
  have e1 : (fun x => R.transpose * constA.{u} d lam ω (PDE.matVecMul R x) * R) =
      constA.{u} d lam ω := funext fun x => h2 x
  have e2 : (fun (m : ℕ) x => PDE.matVecMul R.transpose
      (zeroBs.{u} d m ω (PDE.matVecMul R x))) = fun m => zeroBs.{u} d m ω := by
    funext m x
    simp only [zeroBs, h3]
  rw [e1, e2]

private theorem driftLimit :
    IsDriftLimit (Measure.dirac PUnit.unit.{u + 1}) (zeroBs.{u} d)
      (fun _ _ => (0 : PDE.Vec d)) := by
  refine Filter.Eventually.of_forall fun _ => ⟨aestronglyMeasurable_const, fun R => ?_⟩
  simp [zeroBs, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]

/-- The standing premises of Theorem A and of its explicit form (A1)–(A4), the random environment
and the drift limit are jointly satisfiable, for every dimension `d` (in particular `d ≥ 3`) and
all `0 < lam ≤ Lam`, `η`, `α`. -/
theorem nonvacuous_theoremA_premises (d : ℕ) (lam Lam η α : ℝ) (hlam : 0 < lam)
    (hle : lam ≤ Lam) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs ∧ Stationarity P a bs ∧ Ellipticity P lam Lam a ∧
      ScaleDecomposition P lam η α a bs ∧ SignedPermutationSymmetry P a bs ∧
      IsDriftLimit P bs b :=
  ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, inferInstance, constA d lam, zeroBs d,
    fun _ _ => 0, isRandomEnvironment lam, stationarity lam, ellipticity hlam hle,
    scaleDecomposition lam η α, symmetry lam, driftLimit⟩

/-- Same for the premises of `quantitative_dirichlet_homogenization_explicit`. -/
theorem nonvacuous_theoremAExplicit_premises (d : ℕ) (lam Lam η α : ℝ) (hlam : 0 < lam)
    (hle : lam ≤ Lam) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs ∧ Stationarity P a bs ∧ Ellipticity P lam Lam a ∧
      ScaleDecomposition P lam η α a bs ∧ SignedPermutationSymmetry P a bs ∧
      IsDriftLimit P bs b :=
  nonvacuous_theoremA_premises d lam Lam η α hlam hle

/-- The standing premises of Theorem B (normalization `lam = 1`, `1 ≤ Lam`). -/
theorem nonvacuous_theoremB_premises (d : ℕ) (Lam η α : ℝ) (hLam : 1 ≤ Lam) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs ∧ Stationarity P a bs ∧ Ellipticity P 1 Lam a ∧
      ScaleDecomposition P 1 η α a bs ∧ SignedPermutationSymmetry P a bs ∧
      IsDriftLimit P bs b :=
  nonvacuous_theoremA_premises d 1 Lam η α one_pos hLam

end IsotropicDrift.NonVacuity

end
