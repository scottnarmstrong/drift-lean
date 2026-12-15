/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.Ch4.LipschitzWeak
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import IsotropicDrift.Foundations.ConstitutiveCore.CutFill

/-!
# A Caccioppoli estimate with a cutoff vanishing where the coefficient is degenerate

Testing `-∇·(A ∇u) = 0` with `ζ² (u - g)`, where at almost every point either the datum
gradient `∇g` and the cutoff gradient `∇ζ` vanish or `A` is close to the identity
(Section 11).
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateCells

variable {d : ℕ}

/-- The elementary quadratic form behind the Young inequalities of the estimate. -/
private theorem young_form (X Y W : ℝ) :
    0 ≤ 3 / 8 * X ^ 2 - 5 / 4 * (X * Y) - 5 / 2 * (X * W) + 9 * Y ^ 2 + 9 * W ^ 2 := by
  nlinarith only [sq_nonneg (X - 10 / 3 * Y), sq_nonneg (X - 20 / 3 * W), sq_nonneg Y,
    sq_nonneg W]

/-- Near the identity: coercivity and boundedness of the flux. -/
theorem near_identity_bounds {B : Mat d} {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hB : OpNormLe (B - 1) δ) (q : Vec d) :
    3 / 4 * vecNormSq q ≤ vecDot q (matVecMul B q) ∧
      vecEuclideanNorm (matVecMul B q) ≤ 5 / 4 * vecEuclideanNorm q := by
  have hq := vecEuclideanNorm_nonneg q
  have hsplit : matVecMul B q = q + matVecMul (B - 1) q := by
    change B.mulVec q = q + (B - 1).mulVec q
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  have hr : vecEuclideanNorm (matVecMul (B - 1) q) ≤ 1 / 4 * vecEuclideanNorm q :=
    (hB q).trans (mul_le_mul_of_nonneg_right hδ hq)
  have hsq : vecNormSq q = vecEuclideanNorm q ^ 2 := by
    unfold vecEuclideanNorm
    rw [Real.sq_sqrt (vecNormSq_nonneg q)]
  constructor
  · have hadd : vecDot q (matVecMul B q) =
        vecNormSq q + vecDot q (matVecMul (B - 1) q) := by
      rw [hsplit]
      unfold vecNormSq vecDot
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]
    have habs := abs_vecDot_le_vecEuclideanNorm_mul q (matVecMul (B - 1) q)
    have hmul := mul_le_mul_of_nonneg_left hr hq
    have h := (abs_le.mp (habs.trans hmul)).1
    rw [hadd]
    linarith only [h, hsq, show vecEuclideanNorm q * (1 / 4 * vecEuclideanNorm q) =
      1 / 4 * vecEuclideanNorm q ^ 2 by ring]
  · rw [hsplit]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    linarith only [hr]

/-- The pointwise inequality of the energy estimate. -/
private theorem energy_pointwise {B : Mat d} {q g Dz : Vec d} {ζ z : ℝ}
    (hpos : 0 ≤ vecDot q (matVecMul B q))
    (h : (g = 0 ∧ Dz = 0) ∨ ∃ δ : ℝ, δ ≤ 1 / 4 ∧ OpNormLe (B - 1) δ) :
    ζ ^ 2 * vecDot q (matVecMul B q) / 2 ≤
      vecDot (matVecMul B q) (ζ • (ζ • (q - g) + z • Dz) + (ζ * z) • Dz) +
        9 * (ζ ^ 2 * vecNormSq g + z ^ 2 * vecNormSq Dz) := by
  have hexp : vecDot (matVecMul B q) (ζ • (ζ • (q - g) + z • Dz) + (ζ * z) • Dz) =
      ζ ^ 2 * vecDot q (matVecMul B q) - ζ ^ 2 * vecDot (matVecMul B q) g +
        2 * (ζ * z) * vecDot (matVecMul B q) Dz := by
    have hsym : vecDot q (matVecMul B q) = vecDot (matVecMul B q) q := vecDot_comm _ _
    rw [hsym]
    unfold vecDot
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  rw [hexp]
  have hg := vecNormSq_nonneg g
  have hD := vecNormSq_nonneg Dz
  rcases h with ⟨rfl, rfl⟩ | ⟨δ, hδ, hB⟩
  · have h0 : vecDot (matVecMul B q) (0 : Vec d) = 0 := by
      simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have h1 : vecNormSq (0 : Vec d) = 0 := by
      simp only [vecNormSq, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [h0, h1]
    have := mul_nonneg (sq_nonneg ζ) hpos
    linarith only [this]
  · obtain ⟨hlow, hflux⟩ := near_identity_bounds hδ hB q
    have hQ := vecEuclideanNorm_nonneg q
    have hG := vecEuclideanNorm_nonneg g
    have hE := vecEuclideanNorm_nonneg Dz
    have hqs : vecNormSq q = vecEuclideanNorm q ^ 2 := by
      unfold vecEuclideanNorm
      rw [Real.sq_sqrt (vecNormSq_nonneg q)]
    have hgs : vecNormSq g = vecEuclideanNorm g ^ 2 := by
      unfold vecEuclideanNorm
      rw [Real.sq_sqrt hg]
    have hDs : vecNormSq Dz = vecEuclideanNorm Dz ^ 2 := by
      unfold vecEuclideanNorm
      rw [Real.sq_sqrt hD]
    have ha : |vecDot (matVecMul B q) g| ≤
        5 / 4 * vecEuclideanNorm q * vecEuclideanNorm g :=
      (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hflux hG)
    have hb : |vecDot (matVecMul B q) Dz| ≤
        5 / 4 * vecEuclideanNorm q * vecEuclideanNorm Dz :=
      (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hflux hE)
    have h1 : ζ ^ 2 * vecDot (matVecMul B q) g ≤
        5 / 4 * ((|ζ| * vecEuclideanNorm q) * (|ζ| * vecEuclideanNorm g)) := by
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ha) (sq_nonneg ζ)
      refine this.trans_eq ?_
      rw [← sq_abs ζ]
      ring
    have h2 : -(2 * (ζ * z) * vecDot (matVecMul B q) Dz) ≤
        5 / 2 * ((|ζ| * vecEuclideanNorm q) * (|z| * vecEuclideanNorm Dz)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left hb
        (by positivity : (0 : ℝ) ≤ 2 * (|ζ| * |z|))
      refine this.trans_eq ?_
      ring
    have h3 : 3 / 8 * (|ζ| * vecEuclideanNorm q) ^ 2 ≤
        ζ ^ 2 * vecDot q (matVecMul B q) / 2 := by
      have := mul_le_mul_of_nonneg_left hlow (sq_nonneg ζ)
      rw [hqs] at this
      rw [mul_pow, sq_abs]
      linarith only [this]
    have hy := young_form (|ζ| * vecEuclideanNorm q) (|ζ| * vecEuclideanNorm g)
      (|z| * vecEuclideanNorm Dz)
    have e1 : (|ζ| * vecEuclideanNorm g) ^ 2 = ζ ^ 2 * vecNormSq g := by
      rw [mul_pow, sq_abs, hgs]
    have e2 : (|z| * vecEuclideanNorm Dz) ^ 2 = z ^ 2 * vecNormSq Dz := by
      rw [mul_pow, sq_abs, hDs]
    rw [e1, e2] at hy
    linarith only [h1, h2, h3, hy]

/-- **Energy estimate** (Section 11).  If at almost every point of `U` the coefficient
is nonnegative and either `∇g` and `∇ζ` vanish or `|A - 1| ≤ 1/4`, then
`∫ ζ² ∇u·A∇u ≤ 18 ∫ (ζ² |∇g|² + (u - g)² |∇ζ|²)`. -/
theorem energy_estimate {U : Set (Vec d)} (hU : IsOpen U) {A : Vec d → Mat d} {μ M : ℝ}
    (hA : IsBoundedCoercive A U μ M) {g : Vec d → ℝ} {Dg : Vec d → Vec d} {u : Vec d → ℝ}
    {Du : Vec d → Vec d}
    (h : IsDirichletSolution U A (fun _ => 0) (fun _ => 0) g Dg u Du)
    {ζ : Vec d → ℝ} {L Mz : ℝ} (hL : 0 ≤ L) (hζ : EucLip L ζ) (hζM : ∀ x, |ζ x| ≤ Mz)
    (hDζ : ∀ x, vecEuclideanNorm (classicalGradient ζ x) ≤ L)
    (hpt : ∀ᵐ x ∂volume.restrict U, (∀ q : Vec d, 0 ≤ vecDot q (matVecMul (A x) q)) ∧
      ((Dg x = 0 ∧ classicalGradient ζ x = 0) ∨
        ∃ δ : ℝ, δ ≤ 1 / 4 ∧ OpNormLe (A x - 1) δ)) :
    IntegrableOn (fun x => ζ x ^ 2 * vecDot (Du x) (matVecMul (A x) (Du x))) U ∧
      IntegrableOn (fun x => ζ x ^ 2 * vecNormSq (Dg x) +
        (u x - g x) ^ 2 * vecNormSq (classicalGradient ζ x)) U ∧
      ∫ x in U, ζ x ^ 2 * vecDot (Du x) (matVecMul (A x) (Du x)) ≤
        18 * ∫ x in U, (ζ x ^ 2 * vecNormSq (Dg x) +
          (u x - g x) ^ 2 * vecNormSq (classicalGradient ζ x)) := by
  obtain ⟨-, hDgm, -, -, hDum, -, h10, heq⟩ := h
  obtain ⟨v, hvf, hvg⟩ := Foundations.ConstitutiveCore.exists_h10_of_isW10pIn h10
  let w : H10Function U := mulLipOfH10 hU v hζ hL hζM
  let ψ : H10Function U := mulLipOfH10 hU w hζ hL hζM
  have hψg (x : Vec d) : ψ.toH1Function.grad x =
      ζ x • (ζ x • v.toH1Function.grad x + v.toH1Function.toFun x • classicalGradient ζ x) +
        (ζ x * v.toH1Function.toFun x) • classicalGradient ζ x := rfl
  -- integrability
  have hζm : AEStronglyMeasurable (fun x => ζ x ^ 2) (volume.restrict U) :=
    ((hζ.continuous hL).pow 2).aestronglyMeasurable
  have hζb : ∀ᵐ x ∂volume.restrict U, ‖ζ x ^ 2‖ ≤ Mz ^ 2 := Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hζM x) 2
  have hflux : MemVectorL2On U (fun x => matVecMul (A x) (Du x)) :=
    hA.memVectorL2On_matVecMul hDum
  have he : IntegrableOn (fun x => vecDot (Du x) (matVecMul (A x) (Du x))) U :=
    integrableOn_vecDot_of_memVectorL2On hDum hflux
  have hLHS : IntegrableOn (fun x => ζ x ^ 2 * vecDot (Du x) (matVecMul (A x) (Du x))) U :=
    Integrable.bdd_mul he hζm hζb
  have hg2 : IntegrableOn (fun x => ζ x ^ 2 * vecNormSq (Dg x)) U :=
    Integrable.bdd_mul (integrableOn_vecDot_of_memVectorL2On hDgm hDgm) hζm hζb
  have hDm : AEStronglyMeasurable (fun x => vecNormSq (classicalGradient ζ x))
      (volume.restrict U) := by
    unfold vecNormSq vecDot
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    have hm : AEStronglyMeasurable (fun x => classicalGradient ζ x i) (volume.restrict U) :=
      ((EucLip.aestronglyMeasurable_partialDeriv (η := ζ) i).mono_measure
        Measure.restrict_le_self)
    exact hm.mul hm
  have hDb : ∀ᵐ x ∂volume.restrict U, ‖vecNormSq (classicalGradient ζ x)‖ ≤ L ^ 2 :=
    Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      have h1 := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hDζ x) 2
      unfold vecEuclideanNorm at h1
      rwa [Real.sq_sqrt (vecNormSq_nonneg _)] at h1
  have hz2 : IntegrableOn (fun x => (u x - g x) ^ 2) U := by
    have h1 : IntegrableOn (fun x => v.toH1Function.toFun x ^ 2) U :=
      v.toH1Function.memL2.integrable_sq
    refine h1.congr ?_
    filter_upwards [hvf] with x hx
    rw [hx]
  have hzD : IntegrableOn (fun x => (u x - g x) ^ 2 * vecNormSq (classicalGradient ζ x)) U := by
    have h1 := Integrable.bdd_mul hz2 hDm hDb
    exact h1.congr (Eventually.of_forall fun x => mul_comm _ _)
  have hRHS : IntegrableOn (fun x => ζ x ^ 2 * vecNormSq (Dg x) +
      (u x - g x) ^ 2 * vecNormSq (classicalGradient ζ x)) U := Integrable.add hg2 hzD
  refine ⟨hLHS, hRHS, ?_⟩
  have htest := heq ψ
  have hzero : ∫ x in U, vecDot (matVecMul (A x) (Du x) + 0) (ψ.toH1Function.grad x) = 0 := by
    simpa only [zero_mul, integral_zero] using htest.2.2
  have htint : IntegrableOn
      (fun x => vecDot (matVecMul (A x) (Du x) + 0) (ψ.toH1Function.grad x)) U := htest.1
  have hae : ∀ᵐ x ∂volume.restrict U,
      ζ x ^ 2 * vecDot (Du x) (matVecMul (A x) (Du x)) / 2 ≤
        vecDot (matVecMul (A x) (Du x) + 0) (ψ.toH1Function.grad x) +
          9 * (ζ x ^ 2 * vecNormSq (Dg x) +
            (u x - g x) ^ 2 * vecNormSq (classicalGradient ζ x)) := by
    filter_upwards [hpt, hvf, hvg] with x hx hf hgr
    have h1 := energy_pointwise (B := A x) (q := Du x) (g := Dg x)
      (Dz := classicalGradient ζ x) (ζ := ζ x) (z := u x - g x) (hx.1 _) hx.2
    rw [add_zero, hψg, hf, hgr]
    exact h1
  have hint := integral_mono_ae (hLHS.div_const 2) (htint.add (hRHS.const_mul 9)) hae
  simp only [Pi.add_apply] at hint
  rw [integral_div, integral_add htint (hRHS.const_mul 9), hzero, zero_add,
    integral_const_mul] at hint
  linarith only [hint]

end IsotropicDrift.UpdateCells

end
