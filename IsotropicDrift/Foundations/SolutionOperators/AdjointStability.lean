/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SolutionOperators.Stability
import IsotropicDrift.Foundations.SolutionOperators.CompactStability
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import PDEFoundation.Sobolev.H1.Mean

/-!
# Stability of the unit-trace adjoint solution

Transposing the diffusion makes its action on each fixed test converge in the
energy dual. The adjoint drift of the constant lift is the convergent load.
-/

public section

open PDE MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift
open scoped RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)} {κ M : ℝ}
  {c : CoeffField d} {cs : ℕ → CoeffField d} {e : Vec d → Vec d} {es : ℕ → Vec d → Vec d}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem vecDot_transpose (A : Mat d) (p q : Vec d) :
    vecDot (matVecMul A.transpose p) q = vecDot (matVecMul A q) p := by
  rw [vecDot_comm _ q, vecDot_comm _ p]
  exact Matrix.dotProduct_transpose_mulVec A q p

private theorem transpose_bounded_coercive (hc : IsBoundedCoercive c U κ M) :
    IsBoundedCoercive (fun x => (c x).transpose) U κ M where
  meas i j := hc.meas j i
  bound_nonneg := hc.bound_nonneg
  bound := by
    filter_upwards [hc.bound] with x hx p
    let q := matVecMul (c x).transpose p
    have hq : vecEuclideanNorm q * vecEuclideanNorm q = vecDot q q := by
      rw [← pow_two, vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
      rfl
    change vecEuclideanNorm q ≤ M * vecEuclideanNorm p
    rcases (vecEuclideanNorm_nonneg q).eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg hc.bound_nonneg (vecEuclideanNorm_nonneg _)
    · apply le_of_mul_le_mul_right _ h
      calc
        _ = vecDot q q := hq
        _ = vecDot (matVecMul (c x) q) p := vecDot_transpose (c x) p q
        _ ≤ vecEuclideanNorm (matVecMul (c x) q) * vecEuclideanNorm p :=
          (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
        _ ≤ (M * vecEuclideanNorm q) * vecEuclideanNorm p :=
          mul_le_mul_of_nonneg_right (hx q) (vecEuclideanNorm_nonneg _)
        _ = (M * vecEuclideanNorm p) * vecEuclideanNorm q := mul_right_comm _ _ _
  coercive := by
    filter_upwards [hc.coercive] with x hx p
    rw [vecDot_comm p, vecDot_transpose, vecDot_comm]
    exact hx p

private theorem principalForm_flip (hU : IsOpen U) (hc : IsBoundedCoercive c U κ M) :
    (principalForm hU hc).flip = principalForm hU (transpose_bounded_coercive hc) := by
  ext z w : 2
  obtain ⟨v, rfl⟩ := exists_toH10HilbertGraph hU z
  obtain ⟨φ, rfl⟩ := exists_toH10HilbertGraph hU w
  change principalIntoDual hU hc (h10Gradient hU (toH10HilbertGraph hU φ))
    (toH10HilbertGraph hU v) =
      principalIntoDual hU (transpose_bounded_coercive hc)
        (h10Gradient hU (toH10HilbertGraph hU v)) (toH10HilbertGraph hU φ)
  rw [h10Gradient_toH10HilbertGraph hU φ, h10Gradient_toH10HilbertGraph hU v,
    principalIntoDual_apply hU hc φ.gradMemL2 v,
    principalIntoDual_apply hU (transpose_bounded_coercive hc) v.gradMemL2 φ]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (vecDot_transpose (c x) (v.grad x) (φ.grad x)).symm)

/-- The unit-trace adjoint correction solves the transposed operator equation
with the constant lift contributing only a drift load. -/
theorem adjoint_correction_eq (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : IsBoundedCoercive c U κ M) (he : MemDriftLpOn U e)
    {v : H1Function U} {w : H10Function U} (hv : IsWeakAdjointSol c e U v)
    (hw : ∀ᵐ x ∂volumeOn U, v.toFun x - 1 = w.toFun x)
    (hwg : ∀ᵐ x ∂volumeOn U, v.grad x = w.grad x) :
    (principalForm hU hc + driftForm hd hU hUb he).flip (toH10HilbertGraph hU w) =
      -fluxIntoDual hU (memVectorL2On_of_memDriftLpOn hd hUb he).toHilbertVectorLp := by
  ext z : 1
  obtain ⟨φ, rfl⟩ := exists_toH10HilbertGraph hU z
  have hform := congrArg
    (fun T : Rellich.H10HilbertGraph hU →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ =>
      T (toH10HilbertGraph hU φ) (toH10HilbertGraph hU w)) (physical_form_eq hd hU hUb hc he)
  change physicalIntoDual hd hU hUb hc he (h10Gradient hU (toH10HilbertGraph hU φ))
    (toH10HilbertGraph hU w) = _ at hform
  rw [flip_apply, ← hform, h10Gradient_toH10HilbertGraph hU φ,
    physicalIntoDual_apply hd hU hUb hc he φ.gradMemL2 w,
    neg_apply, fluxIntoDual_apply]
  have hflux : (∫ x in U, vecDot (matVecMul (c x) (φ.grad x)) (w.grad x)) =
      ∫ x in U, vecDot (matVecMul (c x).transpose (v.grad x)) (φ.grad x) := by
    apply integral_congr_ae
    filter_upwards [hwg] with x hx
    rw [hx, vecDot_transpose]
  have h₁ := integrableOn_vecDot_of_memVectorL2On
    (memVectorL2On_of_memDriftLpOn hd hUb he) φ.gradMemL2
  have hdrift : (∫ x in U, vecDot (e x) (φ.grad x) * w.toFun x) =
      (∫ x in U, vecDot (e x) (φ.grad x) * v.toFun x) -
        ∫ x in U, vecDot (e x) (φ.grad x) := by
    rw [← integral_sub (hv φ).2.1 h₁]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [← hx, mul_sub, mul_one]
  rw [hflux, hdrift]
  linarith only [(hv φ).2.2]

/-- Strong H¹ stability of the unit-trace adjoint solutions under the same
coefficient convergence as for the primal problem. -/
theorem tendsto_adjointSol (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (hcs : ∀ n, IsBoundedCoercive (cs n) U κ M)
    (he : MemDriftLpOn U e) (hes : ∀ n, MemDriftLpOn U (es n))
    (hcLim : ∀ i j, ∀ᵐ x ∂volumeOn U, Tendsto (fun n => cs n x i j) atTop (𝓝 (c x i j)))
    (heLim : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (es n x - e x))
      (driftExponent d) (volumeOn U)) atTop (𝓝 0))
    {v : H1Function U} {vs : ℕ → H1Function U}
    (htrace : ∃ w : H10Function U, (∀ᵐ x ∂volumeOn U, v.toFun x - 1 = w.toFun x) ∧
      ∀ᵐ x ∂volumeOn U, v.grad x = w.grad x)
    (htraces : ∀ n, ∃ w : H10Function U, (∀ᵐ x ∂volumeOn U, (vs n).toFun x - 1 = w.toFun x) ∧
      ∀ᵐ x ∂volumeOn U, (vs n).grad x = w.grad x)
    (hv : IsWeakAdjointSol c e U v) (hvs : ∀ n, IsWeakAdjointSol (cs n) (es n) U (vs n)) :
    Tendsto (fun n => sobolevClass (vs n)) atTop (𝓝 (sobolevClass v)) := by
  classical
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  let g : H1Function U := H1Function.const 1
  obtain ⟨w, hw, hwg⟩ := htrace
  choose ws hws hwsg using htraces
  let z := toH10HilbertGraph hU w
  let zs := fun n => toH10HilbertGraph hU (ws n)
  let T := fun n => (principalForm hU (hcs n) + driftForm hd hU hUb (hes n)).flip
  let T₀ := (principalForm hU hc + driftForm hd hU hUb he).flip
  have hL := adjoint_correction_eq hd hU hUb hc he hv hw hwg
  have hLs := fun n => adjoint_correction_eq hd hU hUb (hcs n) (hes n)
    (hvs n) (hws n) (hwsg n)
  have hsol : Tendsto (fun n => T n (zs n)) atTop (𝓝 (T₀ z)) := by
    simp only [T, zs, hLs, T₀, z, hL]
    exact (((fluxIntoDual hU).continuous.tendsto _).comp
      (tendsto_drift_toHilbertVectorLp hd hUb he hes heLim)).neg
  have hfixed : Tendsto (fun n => T n z) atTop (𝓝 (T₀ z)) := by
    have hP := tendsto_principalIntoDual_of_ae hU (transpose_bounded_coercive hc)
      (fun n => transpose_bounded_coercive (hcs n)) (fun i j => hcLim j i) (h10Gradient hU z)
    let V := Rellich.H10HilbertGraph hU
    let E := (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) z).continuous.comp
      (flipₗᵢ ℝ V V ℝ).continuous
    have hDz : Tendsto (fun n => (driftForm hd hU hUb (hes n)).flip z) atTop
        (𝓝 ((driftForm hd hU hUb he).flip z)) :=
      (E.tendsto _).comp (tendsto_driftForm_of_eLpNorm hd hU hUb he hes heLim)
    simp only [T, T₀, flip_add, add_apply, principalForm_flip]
    exact hP.add hDz
  have hres : Tendsto (fun n => T n (zs n - z)) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self] using hsol.sub hfixed
  obtain ⟨δ, hδ, hb⟩ := eventually_physical_lower_bound hd hU hUb hκ hc hcs he hes hcLim heLim
  have hz := tendsto_of_residual T hδ (hb.mono fun _ hn x => (hn x).2) zs z hres
  have hi := ((Rellich.h10HilbertClosedSubmodule hU).toSubmodule.subtypeL.continuous.tendsto z).comp hz
  have heq (a : H1Function U) (b : H10Function U)
      (ha : ∀ᵐ x ∂volumeOn U, a.toFun x - 1 = b.toFun x)
      (hb : ∀ᵐ x ∂volumeOn U, a.grad x = b.grad x) :
      sobolevClass a = sobolevClass g + (toH10HilbertGraph hU b : H1HilbertGraph U) := by
    apply sobolevClass_eq_add hU (w := b) ha
    filter_upwards [hb] with x hx
    change a.grad x - 0 = b.grad x
    rw [sub_zero, hx]
  simp only [heq v w hw hwg, fun n => heq (vs n) (ws n) (hws n) (hwsg n)]
  exact tendsto_const_nhds.add hi

end

end IsotropicDrift.Foundations.SolutionOperators
