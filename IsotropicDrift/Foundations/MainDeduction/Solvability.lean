/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
import IsotropicDrift.Foundations.RoughDrift.WellPosed
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import PDEFoundation.Ambient.CoefficientField
import IsotropicDrift.Foundations.MainDeduction.EquationScale

/-! Lax–Milgram on the zero-trace space for the comparison problem in
Section 1. The rough problem uses Section 6. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.MainDeduction

open PDE Foundations.RoughDrift ContinuousLinearMap

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

private theorem mat_scalar (a : ℝ) (v : Vec d) :
    matVecMul (a • (1 : Mat d)) v = a • v := by
  change (a • (1 : Mat d)).mulVec v = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem dot_scalar_right (a : ℝ) (v w : Vec d) :
    vecDot v (a • w) = a * vecDot v w := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem dot_add_left (v w z : Vec d) : vecDot (v + w) z = vecDot v z + vecDot w z := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem const_elliptic (a : ℝ) (ha : 0 < a) :
    IsBoundedCoercive (fun _ : Vec d => a • (1 : Mat d)) U a a := by
  nth_rw 3 [← max_eq_left ha.le]
  apply isBoundedCoercive_of aestronglyMeasurable_const
  · exact Eventually.of_forall fun x ξ => by
      rw [mat_scalar, vecEuclideanNorm_smul, abs_of_pos ha]
  · exact Eventually.of_forall fun x ξ => by
      rw [mat_scalar, dot_scalar_right]
      rfl

/-- The constant-coefficient problem of Theorem A is uniquely solvable for an
L² source. The trace datum embeds in H¹ since p ≥ 2 on the bounded domain.
The Lax–Milgram map acts on the zero-trace part of the solution
(Section 1). -/
theorem constant_dirichlet_uniquelySolvable (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hvol : volume U ≠ ⊤)
    (hp : 2 ≤ p) (g : W1pFunction U p) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) {a : ℝ} (ha : 0 < a) :
    UniquelySolvable (fun u => HasBoundaryValues u g ∧
      IsWeakSolution U (fun _ => a • (1 : Mat d)) 0 f u) := by
  let g₁ := Foundations.SobolevAdapt.w1pToH1 hvol hp g
  let hA : IsBoundedCoercive (fun _ : Vec d => a • (1 : Mat d)) U a a := const_elliptic a ha
  let P := principalIntoDual hU hA
  let B := principalForm hU hA
  let L := sourceIntoDual hU (hf.toLp f) - P g₁.gradMemL2.toHilbertVectorLp
  let hB : IsCoercive B := isCoercive_principalForm hd hU hUb ha hA
  let E := hB.continuousLinearEquivOfBilin
  let z := E.symm ((InnerProductSpace.toDual ℝ _).symm L)
  have hz (v : Rellich.H10HilbertGraph hU) : B z v = L v := by
    rw [← hB.continuousLinearEquivOfBilin_apply]
    change inner ℝ (E (E.symm _)) v = _
    rw [E.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  have hpair (u φ : H10Function U) :
      B (toH10HilbertGraph hU u) (toH10HilbertGraph hU φ) =
        ∫ x in U, vecDot (matVecMul (a • (1 : Mat d)) (u.grad x)) (φ.grad x) := by
    change P (h10Gradient hU (toH10HilbertGraph hU u)) (toH10HilbertGraph hU φ) = _
    rw [h10Gradient_toH10HilbertGraph, principalIntoDual_apply]
  have hF (φ : H10Function U) :
      L (toH10HilbertGraph hU φ) = (∫ x in U, f x * φ.toFun x) -
        ∫ x in U, vecDot (matVecMul (a • (1 : Mat d)) (g₁.grad x)) (φ.grad x) := by
    change (_ - P _) _ = _
    rw [sub_apply, sourceIntoDual_apply hU hf, principalIntoDual_apply]
  have intA (u : H1Function U) (φ : H10Function U) :
      IntegrableOn (fun x => vecDot (matVecMul (a • (1 : Mat d)) (u.grad x)) (φ.grad x)) U :=
    integrableOn_vecDot_of_memVectorL2On (hA.memVectorL2On_matVecMul u.gradMemL2)
      φ.toH1Function.gradMemL2
  have hzero (v : Vec d) : vecDot 0 v = 0 := by
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have splitGrad (u v : H1Function U) (φ : H10Function U) :
      (∫ x in U, vecDot (matVecMul (a • (1 : Mat d)) (u.grad x + v.grad x)) (φ.grad x)) =
      (∫ x in U, vecDot (matVecMul (a • (1 : Mat d)) (u.grad x)) (φ.grad x)) +
        ∫ x in U, vecDot (matVecMul (a • (1 : Mat d)) (v.grad x)) (φ.grad x) := by
    rw [← integral_add (intA u φ) (intA v φ)]
    simp only [mat_scalar, smul_add, dot_add_left]
  have weakPair (u : H1Function U)
      (hu : IsWeakSolution U (fun _ => a • (1 : Mat d)) 0 f u) (φ : H10Function U) :
      (∫ x in U, vecDot (matVecMul (a • (1 : Mat d)) (u.grad x)) (φ.grad x)) =
        ∫ x in U, f x * φ.toFun x := by
    simpa only [Pi.zero_apply, hzero, zero_mul, integral_zero, add_zero] using (hu φ).2.2.2
  constructor
  · obtain ⟨v, hv⟩ := exists_toH10HilbertGraph hU z
    refine ⟨g₁ + v.toH1Function, ⟨v, Eventually.of_forall (fun _ => add_sub_cancel_left _ _),
      Eventually.of_forall (fun _ => add_sub_cancel_left _ _)⟩, fun φ => ?_⟩
    have hh := hz (toH10HilbertGraph hU φ)
    rw [← hv, hpair, hF] at hh
    refine ⟨intA _ φ, ?_, integrableOn_mul_of_memL2On hf φ.toH1Function.memL2, ?_⟩
    · simp only [Pi.zero_apply, hzero, zero_mul]
      exact integrable_zero (Vec d) ℝ (volume.restrict U)
    · simp only [Pi.zero_apply, hzero, zero_mul, integral_zero, add_zero]
      change (∫ x in U, vecDot (matVecMul (a • (1 : Mat d))
        (g₁.grad x + v.grad x)) (φ.grad x)) = _
      rw [splitGrad]
      linarith only [hh]
  · intro u w hu hw
    have lift (q : H1Function U) (hq : HasBoundaryValues q g)
        (hqs : IsWeakSolution U (fun _ => a • (1 : Mat d)) 0 f q) :
        ∃ v : H10Function U, toH10HilbertGraph hU v = z ∧
          q.toFun =ᵐ[volume.restrict U] fun x => g.toFun x + v.toFun x := by
      obtain ⟨v, hv, hvg⟩ := hq
      have hb (y : Rellich.H10HilbertGraph hU) : B (toH10HilbertGraph hU v) y = B z y := by
        obtain ⟨φ, rfl⟩ := exists_toH10HilbertGraph hU y
        rw [hpair, hz, hF]
        have he : (∫ x in U, vecDot (matVecMul (a • (1 : Mat d)) (q.grad x)) (φ.grad x)) =
            (∫ x in U, vecDot (matVecMul (a • (1 : Mat d))
              (g₁.grad x + v.grad x)) (φ.grad x)) := by
          apply integral_congr_ae
          filter_upwards [hvg] with x hx
          have he : q.grad x = v.grad x + g₁.grad x := sub_eq_iff_eq_add.mp hx
          rw [he, add_comm (v.grad x)]
        rw [splitGrad] at he
        linarith only [he, weakPair q hqs φ]
      refine ⟨v, E.injective ?_, hv.mono fun x hx => ?_⟩
      · apply (InnerProductSpace.toDual ℝ _).injective
        ext y
        change inner ℝ (E (toH10HilbertGraph hU v)) y = inner ℝ (E z) y
        rw [hB.continuousLinearEquivOfBilin_apply, hB.continuousLinearEquivOfBilin_apply, hb]
      · exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)
    obtain ⟨v, hv, huv⟩ := lift u hu.1 hu.2
    obtain ⟨v', hv', hwv⟩ := lift w hw.1 hw.2
    have he := congrArg (h10Value hU) (hv.trans hv'.symm)
    rw [h10Value_toH10HilbertGraph, h10Value_toH10HilbertGraph] at he
    filter_upwards [huv, hwv, v.toH1Function.memL2.coeFn_toLp, v'.toH1Function.memL2.coeFn_toLp]
      with x hx hy ha' hb'
    rw [he, hb'] at ha'
    rw [hx, hy, ha']

/-- Changing a source on a null subset of the domain preserves the
equation tested against H¹₀ (Section 5). -/
theorem weakSolution_source_congr {c : Vec d → Mat d} {e : Vec d → Vec d} {f f' : Vec d → ℝ}
    {u : H1Function U} (h : f =ᵐ[volume.restrict U] f') :
    IsWeakSolution U c e f u → IsWeakSolution U c e f' u := by
  intro hu φ
  obtain ⟨hc, he, hf, hh⟩ := hu φ
  have h' : (fun x => f x * φ.toFun x) =ᵐ[volume.restrict U] (fun x => f' x * φ.toFun x) :=
    h.mono fun x hx => congrArg (fun a => a * φ.toFun x) hx
  exact ⟨hc, he, hf.congr h', hh.trans (integral_congr_ae h')⟩

/-- The functions w and ū have the same value in the zero-source case
(Section 5). -/
theorem comparison_eq_of_source_zero (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hvol : volume U ≠ ⊤)
    (hp : 2 ≤ p) {g : W1pFunction U p} {f : Vec d → ℝ}
    (hf : f =ᵐ[volume.restrict U] 0)
    {σ ρbar ahom : ℝ} (hσ : 0 < σ) (ha : 0 < ahom)
    {w uhom : H1Function U} (hw : HasBoundaryValues w g) (hu : HasBoundaryValues uhom g)
    (hws : IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 (fun x => ρbar * f x) w)
    (hus : IsWeakSolution U (fun _ => ahom • (1 : Mat d)) 0 f uhom) :
    w.toFun =ᵐ[volume.restrict U] uhom.toFun := by
  have zero_source (k : ℝ) : (fun x => k * f x) =ᵐ[volume.restrict U] 0 := by
    filter_upwards [hf] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hx, mul_zero]
  have wzero := weakSolution_source_congr (zero_source ρbar) hws
  have uzero := weakSolution_source_congr hf hus
  have normalize {k : ℝ} {v : H1Function U} (hk : k ≠ 0)
      (hv : IsWeakSolution U (fun _ => k • (1 : Mat d)) 0 0 v) :
      IsWeakSolution U (fun _ => (1 : ℝ) • (1 : Mat d)) 0 0 v := by
    apply (weakSolution_smul_iff (k := k) hk).mp
    have hzero' : (fun _ : Vec d => (0 : ℝ)) = 0 := rfl
    simpa only [smul_zero, Pi.zero_apply, mul_zero, smul_smul, mul_one,
      show (fun _ : Vec d => (0 : Vec d)) = 0 from rfl, hzero'] using hv
  exact (constant_dirichlet_uniquelySolvable hd hU hUb hvol hp g
    (f := 0) (MemLp.zero) zero_lt_one).2 w uhom
    ⟨hw, normalize hσ.ne' wzero⟩ ⟨hu, normalize ha.ne' uzero⟩

end IsotropicDrift.MainDeduction

end
