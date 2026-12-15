/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower

/-!
# Energy tested against the zero-trace part of the lifted solution

The paper, Section 15.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)} {c : Vec d → Mat d}

/-- The exact energy identity at Section 15 from testing the drift-free
equation with V − G. The right side uses the same representative of the weak
gradient and the raw integrals on U. -/
theorem lift_energy_identity {κ M : ℝ} (hc : RoughDrift.IsBoundedCoercive c U κ M)
    {F : Vec d → ℝ} {V G : H1Function U}
    (hV : IsWeakSolution U c 0 F V) (hVG : SameTrace V G) :
    (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) =
      (∫ x in U, vecDot (G.grad x) (matVecMul (c x) (V.grad x))) +
      ∫ x in U, F x * (V.toFun x - G.toFun x) := by
  obtain ⟨v, hv, hvD⟩ := hVG
  let q : Vec d → Vec d := fun x => matVecMul (c x) (V.grad x)
  have hq := hc.memVectorL2On_matVecMul V.gradMemL2
  have heq := (hV v).2.2.2
  have h0 (w : Vec d) : vecDot (0 : Vec d) w = 0 := by
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  simp only [Pi.zero_apply, h0, zero_mul, integral_zero, add_zero] at heq
  change (∫ x in U, vecDot (q x) (v.grad x)) = ∫ x in U, F x * v.toFun x at heq
  have hpair : (∫ x in U, vecDot (q x) (v.grad x)) =
      ∫ x in U, vecDot (q x) (V.grad x) - vecDot (q x) (G.grad x) := by
    refine integral_congr_ae (hvD.mono fun x hx => ?_)
    change q x ⬝ᵥ v.grad x = q x ⬝ᵥ V.grad x - q x ⬝ᵥ G.grad x
    rw [← hx, dotProduct_sub]
  have hsource : (∫ x in U, F x * v.toFun x) =
      ∫ x in U, F x * (V.toFun x - G.toFun x) :=
    integral_congr_ae (hv.mono fun _ hx => congrArg (_ * ·) hx.symm)
  have hVint := integrableOn_vecDot_of_memVectorL2On hq V.gradMemL2
  have hGint := integrableOn_vecDot_of_memVectorL2On hq G.gradMemL2
  rw [hpair, integral_sub hVint hGint, hsource] at heq
  simp_rw [vecDot_symmPart_matVecMul,
    vecDot_comm (V.grad _) (matVecMul _ (V.grad _)),
    vecDot_comm (G.grad _) (matVecMul _ (V.grad _))]
  exact sub_eq_iff_eq_add.mp heq |>.trans (add_comm _ _)

/-- The energy test at Section 15 with a square-integrable source.
The pointwise flux estimate is needed where the lift gradient is nonzero. -/
theorem lift_energy_le_source {κ M : ℝ}
    (hκ : 0 ≤ κ) (hc : RoughDrift.IsBoundedCoercive c U κ M)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U))
    {V G : H1Function U} (hV : IsWeakSolution U c 0 F V) (hVG : SameTrace V G)
    (hOff : ∀ᵐ x ∂volume.restrict U, G.grad x ≠ 0 →
      vecEuclideanNorm (matVecMul (c x) (V.grad x)) ≤
        3 * Real.sqrt (vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))) :
    let E := ∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
    E ≤ 3 * Real.sqrt (∫ x in U, vecNormSq (G.grad x)) * Real.sqrt E +
      Real.sqrt (∫ x in U, F x ^ 2) * Real.sqrt (∫ x in U, (V.toFun x - G.toFun x) ^ 2) := by
  intro E
  let q : Vec d → Vec d := fun x => matVecMul (c x) (V.grad x)
  let ed : Vec d → ℝ := fun x => vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
  let A : Vec d → ℝ := fun x => Real.sqrt (ed x)
  let B : Vec d → ℝ := fun x => vecEuclideanNorm (G.grad x)
  have hq := hc.memVectorL2On_matVecMul V.gradMemL2
  have he : IntegrableOn ed U := by
    refine (integrableOn_vecDot_of_memVectorL2On V.gradMemL2 hq).congr ?_
    exact Filter.Eventually.of_forall fun x => (vecDot_symmPart_matVecMul _ _).symm
  have he0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ ed x := hc.coercive.mono fun x hx => by
    dsimp only [ed]
    rw [vecDot_symmPart_matVecMul]
    exact (mul_nonneg hκ (vecNormSq_nonneg _)).trans (hx _)
  have hAsq : (fun x => A x ^ 2) =ᵐ[volume.restrict U] ed :=
    he0.mono fun _ hx => Real.sq_sqrt hx
  have hA : MemLp A 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable he.aestronglyMeasurable)).2
      (he.congr hAsq.symm)
  have hB := G.gradMemL2.memLp_vecEuclideanNorm
  have hP : (∫ x in U, vecDot (G.grad x) (q x)) ≤ ∫ x in U, 3 * (B x * A x) := by
    have hI := (hB.integrable_mul hA).const_mul 3
    apply integral_mono_ae (integrableOn_vecDot_of_memVectorL2On G.gradMemL2 hq) hI
    filter_upwards [hOff] with x hx
    change vecDot (G.grad x) (q x) ≤ 3 * (B x * A x)
    by_cases h : G.grad x = 0
    · have hb : B x = 0 := (vecEuclideanNorm_eq_zero_iff).mpr h
      rw [h, hb, zero_mul, mul_zero]
      simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl]
    · have hbound := mul_le_mul_of_nonneg_left (hx h) (vecEuclideanNorm_nonneg (G.grad x))
      have hp := (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul (G.grad x) (q x))
      exact hp.trans (hbound.trans_eq (by dsimp only [A, B, ed]; ring))
  have hp := hP
  rw [integral_const_mul] at hp
  have hE : (∫ x in U, vecDot (G.grad x) (q x)) ≤
      3 * (eLpNorm B 2 (volume.restrict U)).toReal * (eLpNorm A 2 (volume.restrict U)).toReal :=
    hp.trans ((mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (RoughDrift.abs_integral_mul_le hB hA)) (by norm_num)).trans_eq (by ring))
  have heA : (eLpNorm A 2 (volume.restrict U)).toReal = Real.sqrt (∫ x in U, ed x) := by
    rw [hA.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs,
      integral_congr_ae hAsq]
    rw [← one_div, ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have heB : (eLpNorm B 2 (volume.restrict U)).toReal = Real.sqrt (∫ x in U, vecNormSq (G.grad x)) :=
    euclideanFieldLpNormOn_two_eq_sqrt_setIntegral_vecNormSq G.gradMemL2
  rw [heA, heB] at hE
  have hsub : MemLp (fun x => V.toFun x - G.toFun x) 2 (volume.restrict U) :=
    V.memL2.sub G.memL2
  have hSource := (le_abs_self _).trans (RoughDrift.abs_integral_mul_le hF hsub)
  have eqNorm {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
      (eLpNorm f 2 (volume.restrict U)).toReal = Real.sqrt (∫ x in U, f x ^ 2) := by
    rw [← toReal_eLpNorm_two_sq_eq_integral_sq hf, Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [eqNorm hF, eqNorm hsub] at hSource
  exact (lift_energy_identity hc hV hVG).trans_le (add_le_add hE hSource)

/-- The energy of V for zero source is bounded by three times the lift's
raw gradient norm, as in Section 15. The coefficient bound is only
needed where the lift has nonzero gradient. -/
theorem sqrt_lift_energy_le_of_zero_source {κ M : ℝ}
    (hκ : 0 ≤ κ) (hc : RoughDrift.IsBoundedCoercive c U κ M)
    {V G : H1Function U} (hV : IsWeakSolution U c 0 0 V) (hVG : SameTrace V G)
    (hOff : ∀ᵐ x ∂volume.restrict U, G.grad x ≠ 0 →
      vecEuclideanNorm (matVecMul (c x) (V.grad x)) ≤
        3 * Real.sqrt (vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))) :
    Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) ≤
      3 * Real.sqrt (∫ x in U, vecNormSq (G.grad x)) := by
  let ed := fun x => vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
  have hE := lift_energy_le_source hκ hc (show MemLp (0 : Vec d → ℝ) 2 (volume.restrict U) from MemLp.zero)
    hV hVG hOff
  simp only [Pi.zero_apply, zero_pow two_ne_zero, integral_zero, Real.sqrt_zero, zero_mul, add_zero] at hE
  have he0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ ed x := hc.coercive.mono fun x hx => by
    dsimp only [ed]
    rw [vecDot_symmPart_matVecMul]
    exact (mul_nonneg hκ (vecNormSq_nonneg _)).trans (hx _)
  have h0 := integral_nonneg_of_ae he0
  have hr := Real.sq_sqrt h0
  by_cases hz : Real.sqrt (∫ x in U, ed x) = 0
  · change Real.sqrt (∫ x in U, ed x) ≤ _
    rw [hz]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))
    change Real.sqrt (∫ x in U, ed x) * Real.sqrt (∫ x in U, ed x) ≤ _
    rwa [← pow_two, hr]

end IsotropicDrift.Foundations.DirichletCore
