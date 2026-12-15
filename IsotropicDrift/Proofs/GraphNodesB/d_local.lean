/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import Homogenization.Geometry.SignedPermutation
import IsotropicDrift.Proofs.Cover.Environment
import IsotropicDrift.Proofs.Cover.Stationary
import IsotropicDrift.Proofs.RunExists.Perm

/-!
# Graph node `d.local`

Section 6.  The space `Ω` of realizations is
`{ω // InRealizationSpace Λ ω}`; by (A2) and (A3) the random environment lies in it almost
surely; the integer translations and the signed permutations act on it; the `σ`-algebra
`F_m(U)` is `realSigma m U`, trivial when `U = ∅`.  The local rules (Loc) and (Eqv) are the
definitions `IsLocalState`, `IsLocalEvents`, `IsLocalFieldPair` and the covariance predicates.
-/

public section

open MeasureTheory Set PDE Matrix

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The translations act: `ω.shift 0 = ω` and `(ω.shift z).shift w = ω.shift (z + w)`. -/
theorem graphNodeB_shift_action (ω : Realization d) :
    ω.shift 0 = ω ∧ ∀ z w : Fin d → ℤ, (ω.shift z).shift w = ω.shift (z + w) := by
  have h0 : latticePoint (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [latticePoint]
  have hadd (z w : Fin d → ℤ) (x : Vec d) :
      x + latticePoint w + latticePoint z = x + latticePoint (z + w) := by
    funext i
    simp only [Pi.add_apply, latticePoint, Int.cast_add]
    ring
  constructor
  · rcases ω with ⟨a, b⟩
    simp only [Realization.shift, Realization.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext x
      simp [shiftField, h0]
    · funext m x
      simp [shiftField, h0]
  · intro z w
    simp only [Realization.shift, Realization.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext x
      simp only [shiftField, hadd]
    · funext m x
      simp only [shiftField, hadd]

/-- The signed permutations act: `ω^1 = ω` and `(ω^R)^Q = ω^{RQ}`. -/
theorem graphNodeB_perm_action (ω : Realization d) :
    ω.perm 1 = ω ∧ ∀ R Q : Mat d, (ω.perm R).perm Q = ω.perm (R * Q) := by
  constructor
  · rcases ω with ⟨a, b⟩
    simp only [Realization.perm, Realization.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext x
      have h1 : matVecMul (1 : Mat d) x = x := one_mulVec x
      simp [h1]
    · funext m x
      have h1 (y : Vec d) : matVecMul (1 : Mat d) y = y := one_mulVec y
      simp [h1]
  · intro R Q
    simp only [Realization.perm, Realization.mk.injEq]
    have hmv (x : Vec d) : matVecMul R (matVecMul Q x) = matVecMul (R * Q) x :=
      Matrix.mulVec_mulVec x R Q
    refine ⟨?_, ?_⟩
    · funext x
      simp only [hmv, transpose_mul, Matrix.mul_assoc]
    · funext m x
      simp only [hmv, transpose_mul]
      exact Matrix.mulVec_mulVec _ Qᵀ Rᵀ

/-- `F_m(∅)` is trivial. -/
theorem graphNodeB_realSigma_empty (m : ℕ) :
    realSigma (d := d) m ∅ = ⊥ := by
  have h : (fun (ω : Realization d) (E : BoundedBorel (∅ : Set (Vec d))) =>
        ((restrictField ∅ ω.a ω.b E).1, fun k : Fin (m + 1) =>
          (restrictField ∅ ω.a ω.b E).2 k)) =
      fun _ _ => (0, 0) := by
    funext ω E
    have hE : E.1 = ∅ := subset_empty_iff.mp E.2.2.2
    simp only [restrictField, hE, Prod.mk.injEq]
    constructor
    · ext i j
      simp
    · funext k i
      simp
  unfold realSigma
  rw [h]
  exact MeasurableSpace.comap_const _

/-- **`d.local`** (Section 6): under (A2) and (A3) the environment lies in the
realization space almost surely; the integer translations and signed permutations preserve the
realization space (and act on realizations); and `F_m(∅)` is trivial. -/
theorem graphNodeB_d_local (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α η Lam : ℝ} (hα : 1 < α) (hη : 0 < η)
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d}
    (henv : IsRandomEnvironment a bs) (hell : Ellipticity P 1 Lam a)
    (hscale : ScaleDecomposition P 1 η α a bs) :
    (∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω)) ∧
      (∀ ω : Realization d, InRealizationSpace Lam ω →
        ∀ z : Fin d → ℤ, InRealizationSpace Lam (ω.shift z)) ∧
      (∀ ω : Realization d, InRealizationSpace Lam ω →
        ∀ R : Mat d, Homogenization.IsSignedPermutationMatrix R →
          InRealizationSpace Lam (ω.perm R)) ∧
      (∀ ω : Realization d,
        (ω.shift 0 = ω ∧ ∀ z w : Fin d → ℤ, (ω.shift z).shift w = ω.shift (z + w)) ∧
          (ω.perm 1 = ω ∧ ∀ R Q : Mat d, (ω.perm R).perm Q = ω.perm (R * Q))) ∧
      ∀ m : ℕ, realSigma (d := d) m ∅ = ⊥ :=
  ⟨Cover.ae_inRealizationSpace hd hα hη henv hell hscale,
    fun _ hω z => Cover.inRealizationSpace_shift hω z,
    fun _ hω _ hR => existsrun_inRealizationSpace_perm hω hR,
    fun ω => ⟨graphNodeB_shift_action ω, graphNodeB_perm_action ω⟩,
    graphNodeB_realSigma_empty⟩

end IsotropicDrift.GraphNodesB

end
