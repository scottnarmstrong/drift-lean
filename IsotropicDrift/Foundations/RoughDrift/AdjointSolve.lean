/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.WellPosed
import IsotropicDrift.Foundations.RoughDrift.Fredholm
import PDEFoundation.Sobolev.H1.Mean

/-!
# The adjoint Dirichlet problem

The solution of `∇·(cᵀ∇v + v e) = 0` with unit trace in Lemma `l.rough`(i), obtained from the
adjoint of the invertible primal operator.
-/

public section

open PDE MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)} {a : CoeffField d} {b : Vec d → Vec d} {κ M : ℝ}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem vecDot_adjoint (A : Mat d) (v w : Vec d) :
    vecDot (matVecMul A.transpose v) w = vecDot (matVecMul A w) v := by
  rw [vecDot_comm _ w, vecDot_comm _ v]
  exact Matrix.dotProduct_transpose_mulVec A w v

/-- Transposition preserves the operator bound, coercivity and measurability. -/
private theorem isBoundedCoercive_transpose (ha : IsBoundedCoercive a U κ M) :
    IsBoundedCoercive (fun x => (a x).transpose) U κ M where
  meas i j := ha.meas j i
  bound_nonneg := ha.bound_nonneg
  bound := by
    filter_upwards [ha.bound] with x hx ξ
    set η := matVecMul (a x).transpose ξ with hη
    have hsq : vecEuclideanNorm η ^ 2 = vecDot η η := by
      unfold vecEuclideanNorm vecNormSq
      exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have h : vecEuclideanNorm η * vecEuclideanNorm η ≤
        (M * vecEuclideanNorm ξ) * vecEuclideanNorm η := by
      calc vecEuclideanNorm η * vecEuclideanNorm η = vecDot η η := by rw [← pow_two, hsq]
        _ = vecDot (matVecMul (a x) η) ξ := vecDot_adjoint (a x) ξ η
        _ ≤ vecEuclideanNorm (matVecMul (a x) η) * vecEuclideanNorm ξ :=
          (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
        _ ≤ (M * vecEuclideanNorm η) * vecEuclideanNorm ξ :=
          mul_le_mul_of_nonneg_right (hx η) (vecEuclideanNorm_nonneg _)
        _ = (M * vecEuclideanNorm ξ) * vecEuclideanNorm η := by ring
    rcases (vecEuclideanNorm_nonneg η).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg ha.bound_nonneg (vecEuclideanNorm_nonneg _)
    · exact le_of_mul_le_mul_right h h0
  coercive := by
    filter_upwards [ha.coercive] with x hx ξ
    refine (hx ξ).trans_eq ?_
    rw [vecDot_comm ξ (matVecMul (a x).transpose ξ), vecDot_adjoint, vecDot_comm]

/-- Multiplication of a test-space value by the drift gives a Euclidean `L²` flux. -/
theorem memVectorL2On_smul_drift (hd : 3 ≤ d) (hb : MemDriftLpOn U b)
    {v : Vec d → ℝ} (hv : MemLp v (testExponent d) (volumeOn U)) :
    MemVectorL2On U (fun x => v x • b x) := by
  have := holderTriple_drift_test hd
  have hProd := hv.fun_mul (r := 2) hb.2
  intro i
  refine hProd.mono (hv.aestronglyMeasurable.mul
    ((continuous_apply i).comp_aestronglyMeasurable hb.1)) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖v x * b x i‖ ≤ ‖v x * vecEuclideanNorm (b x)‖
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (vecEuclideanNorm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_apply_le_vecEuclideanNorm _ _) (abs_nonneg _)

/-- A scalar value in `L^{2d/(d-1)}` induces an adjoint drift functional on `H¹₀`. -/
def adjointDriftIntoDual (hd : 3 ≤ d) (hU : IsOpen U) (hb : MemDriftLpOn U b)
    [Fact (1 ≤ testExponent d)] :
    ScalarLp U (testExponent d) →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ := by
  letI := fact_productExponent hd
  exact (ContinuousLinearMap.precomp ℝ ((dotDriftCLM hd hb).comp (h10Gradient hU))).comp
    (scalarLpDualPairing U (testExponent d))

/-- The adjoint drift functional is the integral of the scalar value against
the drift contracted with the test gradient. -/
theorem adjointDriftIntoDual_apply (hd : 3 ≤ d) (hU : IsOpen U) (hb : MemDriftLpOn U b)
    [Fact (1 ≤ testExponent d)] {v : Vec d → ℝ}
    (hv : MemLp v (testExponent d) (volumeOn U)) (w : H10Function U) :
    adjointDriftIntoDual hd hU hb (hv.toLp v) (toH10HilbertGraph hU w) =
      ∫ x in U, vecDot (b x) (w.toH1Function.grad x) * v x := by
  let := fact_productExponent hd
  rw [adjointDriftIntoDual, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h10Gradient_toH10HilbertGraph, scalarLpDualPairing_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp, coeFn_dotDriftCLM_toHilbertVectorLp hd hb w.toH1Function.gradMemL2]
    with x hx hgrad
  rw [hx, hgrad, mul_comm]

/-- The transposed flux of an energy gradient belongs to vector `L²`. -/
theorem memVectorL2On_matVecMul_transpose (ha : IsBoundedCoercive a U κ M)
    {G : Vec d → Vec d} (hG : MemVectorL2On U G) :
    MemVectorL2On U (fun x => matVecMul (a x).transpose (G x)) :=
  (isBoundedCoercive_transpose ha).memVectorL2On_matVecMul hG

/-- The weak formulation of `∇·(cᵀ∇u + u e) = 0`, with the two terms separated. -/
@[expose] def IsWeakAdjointSol (a : CoeffField d) (b : Vec d → Vec d) (U : Set (Vec d))
    (u : H1Function U) : Prop :=
  ∀ φ : H10Function U,
    IntegrableOn (fun x => vecDot (matVecMul (a x).transpose (u.grad x))
      (φ.toH1Function.grad x)) U ∧
    IntegrableOn (fun x => vecDot (b x) (φ.toH1Function.grad x) * u.toFun x) U ∧
    (∫ x in U, vecDot (matVecMul (a x).transpose (u.grad x)) (φ.toH1Function.grad x)) +
      (∫ x in U, vecDot (b x) (φ.toH1Function.grad x) * u.toFun x) = 0

/-- The adjoint equation admits a solution for any Sobolev lift belonging to
the subcritical drift test space. This includes constant lifts on any bounded
open set. -/
theorem exists_weakAdjointSol (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (hκ : 0 < κ) (ha : IsBoundedCoercive a U κ M)
    (hb : MemDriftLpOn U b) (g : H1Function U)
    (hg : MemLp g.toFun (testExponent d) (volumeOn U)) :
    ∃ u : H1Function U, (∃ v : H10Function U, u = g + v.toH1Function) ∧
      IsWeakAdjointSol a b U u := by
  let := fact_testExponent hd
  have haT := isBoundedCoercive_transpose ha
  obtain ⟨A, hA⟩ := exists_physical_equiv hd hU hUB hκ ha hb
  let L := principalIntoDual hU haT g.gradMemL2.toHilbertVectorLp +
    adjointDriftIntoDual hd hU hb (hg.toLp g.toFun)
  obtain ⟨z, hz⟩ := exists_of_fredholm_adjoint A (-L)
  obtain ⟨v, rfl⟩ := exists_toH10HilbertGraph hU z
  let u := g + v.toH1Function
  have hv := memLp_h10_testExponent hd hU hUB v
  have hu : MemLp u.toFun (testExponent d) (volumeOn U) := hg.add hv
  refine ⟨u, ⟨v, rfl⟩, fun φ => ?_⟩
  · have iFlux (w : H1Function U) : IntegrableOn
        (fun x => vecDot (matVecMul (a x).transpose (w.grad x)) (φ.toH1Function.grad x)) U :=
      integrableOn_vecDot_of_memVectorL2On (haT.memVectorL2On_matVecMul w.gradMemL2)
        φ.toH1Function.gradMemL2
    have iDrift (w : H1Function U) (hw : MemLp w.toFun (testExponent d) (volumeOn U)) :
        IntegrableOn (fun x => vecDot (b x) (φ.toH1Function.grad x) * w x) U :=
      integrableOn_drift_mul hd hb φ.toH1Function.gradMemL2 hw
    refine ⟨iFlux u, iDrift u hu, ?_⟩
    have h := hz (toH10HilbertGraph hU φ)
    rw [hA, h10Gradient_toH10HilbertGraph, physicalIntoDual_apply, neg_apply] at h
    change _ = -(principalIntoDual hU haT g.gradMemL2.toHilbertVectorLp
      (toH10HilbertGraph hU φ) + adjointDriftIntoDual hd hU hb (hg.toLp g.toFun)
        (toH10HilbertGraph hU φ)) at h
    rw [principalIntoDual_apply, adjointDriftIntoDual_apply] at h
    have htranspose (x : Vec d) :
        vecDot (matVecMul (a x) (φ.toH1Function.grad x)) (v.toH1Function.grad x) =
          vecDot (matVecMul (a x).transpose (v.toH1Function.grad x))
            (φ.toH1Function.grad x) :=
      (vecDot_adjoint (a x) (v.toH1Function.grad x) (φ.toH1Function.grad x)).symm
    simp only [htranspose] at h
    have hsum (x : Vec d) :
        vecDot (matVecMul (a x).transpose (u.grad x)) (φ.toH1Function.grad x) =
          vecDot (matVecMul (a x).transpose (g.grad x)) (φ.toH1Function.grad x) +
            vecDot (matVecMul (a x).transpose (v.toH1Function.grad x))
              (φ.toH1Function.grad x) := by
      simp only [u, H1Function.add_grad]
      change vecDot ((a x).transpose.mulVec (g.grad x + v.toH1Function.grad x)) _ = _
      rw [Matrix.mulVec_add]
      simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rfl
    have hdsum (x : Vec d) : vecDot (b x) (φ.toH1Function.grad x) * u x =
        vecDot (b x) (φ.toH1Function.grad x) * g x +
          vecDot (b x) (φ.toH1Function.grad x) * v.toH1Function x := by
      simp only [u, H1Function.add_toFun, mul_add]
    simp only [hsum, hdsum]
    rw [integral_add (iFlux g) (iFlux v.toH1Function),
      integral_add (iDrift g hg) (iDrift v.toH1Function hv)]
    linarith only [h]

/-- The adjoint homogeneous problem with zero trace has only the zero solution. -/
theorem ae_eq_zero_of_weakAdjointSol_h10 (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hκ : 0 < κ)
    (ha : IsBoundedCoercive a U κ M) (hb : MemDriftLpOn U b)
    (v : H10Function U) (hv : IsWeakAdjointSol a b U v.toH1Function) :
    v.toH1Function.toFun =ᵐ[volumeOn U] 0 := by
  obtain ⟨A, hA⟩ := exists_physical_equiv hd hU hUB hκ ha hb
  let z := toH10HilbertGraph hU v
  have horth (w : Rellich.H10HilbertGraph hU) : inner ℝ (A w) z = 0 := by
    obtain ⟨φ, rfl⟩ := exists_toH10HilbertGraph hU w
    rw [hA, h10Gradient_toH10HilbertGraph]
    change physicalIntoDual hd hU hUB ha hb φ.toH1Function.gradMemL2.toHilbertVectorLp
      (toH10HilbertGraph hU v) = 0
    rw [physicalIntoDual_apply]
    simpa only [vecDot_adjoint] using (hv φ).2.2
  have hz : z = 0 := by
    have h := horth (A.symm z)
    rw [A.apply_symm_apply, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have hval : v.toH1Function.memL2.toLp v.toFun = 0 := by
    rw [← h10Value_toH10HilbertGraph hU v]
    change h10Value hU z = 0
    rw [hz, map_zero]
  have h := v.toH1Function.memL2.coeFn_toLp
  rw [hval] at h
  exact h.symm.trans (Lp.coeFn_zero ℝ 2 (volumeOn U))

end

end IsotropicDrift.Foundations.RoughDrift
