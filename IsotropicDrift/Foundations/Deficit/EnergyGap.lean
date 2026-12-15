/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.FieldResponse
public import IsotropicDrift.Frozen.Defs.CgEnergy
import IsotropicDrift.Foundations.CoarseGrainedMore.Linearity
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-!
# The energy of the difference from a minimizer

The paper, Section 10 (`e.glue.id`).
First variation at the parent minimizer removes the cross term for an admissible
zero-load difference. The weighted adjoint gradient of that difference is the
difference of the weighted adjoint gradients.
-/

public section

open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

/-- The field `s_c^{1/2} ∇v` of Section 10, evaluated from the two components
`a,b` of the doubled field via Section 6. -/
@[expose] noncomputable def weightedAdjointGradient (m : PDE.Mat d) (a b : PDE.Vec d) :
    PDE.Vec d :=
  CFC.sqrt (PDE.symmPart m) *ᵥ ((1 / 2 : ℝ) • (a - cgTheta m a b))

/-- The component formula gives the weighted gradient when the two potentials are given. -/
theorem weightedAdjointGradient_eq (m : PDE.Mat d) (hs : IsUnit (PDE.symmPart m).det)
    (u v : PDE.Vec d) :
    weightedAdjointGradient m (u + v) (m *ᵥ u - mᵀ *ᵥ v) =
      CFC.sqrt (PDE.symmPart m) *ᵥ v := by
  rw [weightedAdjointGradient, sub_cgTheta_eq m hs, smul_smul]
  norm_num

private theorem cgTheta_sub (m : PDE.Mat d) (a b a' b' : PDE.Vec d) :
    cgTheta m (a - a') (b - b') = cgTheta m a b - cgTheta m a' b' := by
  simp only [cgTheta, mulVec_sub]
  abel

private theorem weightedAdjointGradient_sub (m : PDE.Mat d) (a b a' b' : PDE.Vec d) :
    weightedAdjointGradient m (a - a') (b - b') =
      weightedAdjointGradient m a b - weightedAdjointGradient m a' b' := by
  simp only [weightedAdjointGradient, cgTheta_sub, mulVec_smul]
  rw [← smul_sub, ← mulVec_sub]
  congr 2
  abel

private theorem norm_sq_weightedAdjointGradient (m : PDE.Mat d)
    (hs : (PDE.symmPart m).PosSemidef) (a b : PDE.Vec d) :
    4 * PDE.vecEuclideanNorm (weightedAdjointGradient m a b) ^ 2 =
      cgSymmNormSq m (a - cgTheta m a b) := by
  rw [weightedAdjointGradient, vecEuclideanNorm_sq_sqrt_mulVec hs, mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, cgSymmNormSq]
  ring

private theorem cgEnergy_zero_load (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (h : EllipticOn U c μ M) (φ : PDE.H10Function U) {g : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U g) :
    cgEnergy U c φ.grad g =
      2 * ⨍ x in U, PDE.vecEuclideanNorm (weightedAdjointGradient (c x) (φ.grad x) (g x)) ^ 2 := by
  have he := setIntegral_admissible_energy hU hUb h 0 0 φ hg
  simp only [zero_add, zero_dotProduct, mul_zero, zero_add] at he
  have hnorm : (∫ x in U, cgSymmNormSq (c x) (φ.grad x - cgTheta (c x) (φ.grad x) (g x))) =
        4 * ∫ x in U, PDE.vecEuclideanNorm (weightedAdjointGradient (c x) (φ.grad x) (g x)) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h.symmPart_posSemidef_ae] with x hx
    exact (norm_sq_weightedAdjointGradient (c x) hx (φ.grad x) (g x)).symm
  rw [cgEnergy_eq_setAverage_blockMatrix, setAverage_eq, setAverage_eq,
    integral_const_mul, smul_eq_mul, smul_eq_mul, he, hnorm]
  ring

/-- At a minimizing doubled field the energy gap to an admissible trial at the same load
is twice the normalized squared distance of the weighted adjoint gradients. -/
theorem admissible_weighted_energy_gap (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (h : EllipticOn U c μ M) {A : Mat2 d} (hA : IsCoarseGrained U c A)
    (p q : PDE.Vec d) (φ Φ : PDE.H10Function U) {g G : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U g) (hG : IsSolenoidalZero U G)
    (hmin : (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q)) =
      cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x)) :
    cgEnergy U c (fun x => p + Φ.grad x) (fun x => q + G x) -
      (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q)) =
    2 * ⨍ x in U, PDE.vecEuclideanNorm
      (weightedAdjointGradient (c x) (p + Φ.grad x) (q + G x) -
        weightedAdjointGradient (c x) (p + φ.grad x) (q + g x)) ^ 2 := by
  obtain ⟨ψ, hψ⟩ := exists_admissible_combo Φ φ (-1)
  have hψ' (x : PDE.Vec d) : ψ.grad x = Φ.grad x - φ.grad x := by
    simp only [hψ, neg_one_smul, sub_eq_add_neg]
  let k := fun x => G x - g x
  have hk : IsSolenoidalZero U k := by
    simpa only [k, neg_one_smul, sub_eq_add_neg] using hG.add_smul hg (-1)
  let X := fun x => Sum.elim (p + φ.grad x) (q + g x)
  let T := fun x => Sum.elim (p + Φ.grad x) (q + G x)
  let Z := fun x => Sum.elim (ψ.grad x) (k x)
  have hT (x : PDE.Vec d) : T x = X x + (1 : ℝ) • Z x := by
    ext i
    cases i <;> simp [T, X, Z, hψ', k]
  have hf := coarseGrained_firstVariation hUb h hA p q 0 0 φ ψ hg hk
    (hmin.trans (cgEnergy_eq_setAverage_blockMatrix _ _))
  have hJ : (volume.real U)⁻¹ * (∫ x in U, X x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)) = 0 := by
    have hzero : Sum.elim (0 : PDE.Vec d) 0 = (0 : Fin d ⊕ Fin d → ℝ) := by
      ext i
      cases i <;> rfl
    simpa only [X, Z, zero_add, hzero, mulVec_zero, dotProduct_zero, setAverage_eq, smul_eq_mul]
      using hf
  have hXp := memLp_admissible hUb p q φ hg
  have hZp : ∀ i, MemLp (fun x => Z x i) 2 (volume.restrict U) := by
    simpa only [Z, zero_add] using memLp_admissible hUb 0 0 ψ hk
  have hcombo := integral_combo_energy h (Y := X) (Z := Z) hXp hZp 1
  simp only [← hT] at hcombo
  have hgap : cgEnergy U c (fun x => p + Φ.grad x) (fun x => q + G x) -
      cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x) =
      cgEnergy U c ψ.grad k := by
    simp only [cgEnergy_eq_setAverage_blockMatrix, setAverage_eq, integral_const_mul, smul_eq_mul]
    change (volume.real U)⁻¹ * (1 / 2 * (∫ x in U, T x ⬝ᵥ (blockMatrix (c x) *ᵥ T x))) -
      (volume.real U)⁻¹ * (1 / 2 * (∫ x in U, X x ⬝ᵥ (blockMatrix (c x) *ᵥ X x))) =
      (volume.real U)⁻¹ * (1 / 2 * (∫ x in U, Z x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)))
    rw [hcombo, one_pow, mul_one]
    ring_nf at hJ ⊢
    linarith only [hJ]
  rw [hmin, hgap, cgEnergy_zero_load hU hUb h ψ hk]
  congr 1
  rw [setAverage_eq, setAverage_eq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have ha : p + Φ.grad x - (p + φ.grad x) = ψ.grad x := by
    rw [hψ']
    abel
  have hb : q + G x - (q + g x) = k x := by
    dsimp only [k]
    abel
  dsimp only
  rw [← weightedAdjointGradient_sub, ha, hb]

end IsotropicDrift.Foundations

end
