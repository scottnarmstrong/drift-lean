/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Sobolev.Ch4.H10Algebra
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import PDEFoundation.PDE.DGNM.Bridge
import PDEFoundation.Sobolev.Ch4.H10Truncation

/-! # Tests for a capacitary potential

The weak formulation below uses zero-trace tests vanishing on the conductor.
Global boundedness and ellipticity may have arbitrary constants, as at
Section 13. The quantitative bounds (1/2,2) are needed only where
the cutoff gradient is nonzero.
-/

public section

namespace IsotropicDrift.Foundations.CapacityCutoff

open Set MeasureTheory PDE PDE.Ch4Infra RoughDrift

variable {d : ℕ} {B G : Set (Vec d)} {A : Vec d → Mat d} {κ M : ℝ}

private theorem integral_pair_sub (hA : IsBoundedCoercive A B κ M)
    (p u v : H10Function B) :
    (∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x))
      ((h10Sub u v).toH1Function.grad x)) =
      (∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (u.toH1Function.grad x)) -
      (∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (v.toH1Function.grad x)) := by
  have hF := hA.memVectorL2On_matVecMul p.toH1Function.gradMemL2
  rw [← integral_sub (integrableOn_vecDot_of_memVectorL2On hF u.toH1Function.gradMemL2)
    (integrableOn_vecDot_of_memVectorL2On hF v.toH1Function.gradMemL2)]
  apply integral_congr_ae
  filter_upwards with x
  change vecDot _ (u.toH1Function.grad x - v.toH1Function.grad x) = _
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Testing with the potential minus the cutoff gives an energy comparison with constant eight. -/
theorem potential_energy_le (hA : IsBoundedCoercive A B κ M) (hκ : 0 ≤ κ)
    (p ξ : H10Function B)
    (hp : ∀ᵐ x ∂volume.restrict G, p.toH1Function.toFun x = 1)
    (hξ : ∀ᵐ x ∂volume.restrict G, ξ.toH1Function.toFun x = 1)
    (hsol : ∀ v : H10Function B,
      (∀ᵐ x ∂volume.restrict G, v.toH1Function.toFun x = 0) →
      ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (v.toH1Function.grad x) = 0)
    (hsharp : ∀ᵐ x ∂volumeOn B, ξ.toH1Function.grad x ≠ 0 → ∀ w : Vec d,
      (1 / 2 : ℝ) * vecNormSq w ≤ vecDot w (matVecMul (A x) w) ∧
      vecEuclideanNorm (matVecMul (A x) w) ≤ 2 * vecEuclideanNorm w) :
    (∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (p.toH1Function.grad x)) ≤
      8 * ∫ x in B, vecNormSq (ξ.toH1Function.grad x) := by
  have hz : ∀ᵐ x ∂volume.restrict G, (h10Sub p ξ).toH1Function.toFun x = 0 := by
    filter_upwards [hp, hξ] with x hx hy
    change p.toH1Function.toFun x - ξ.toH1Function.toFun x = 0
    rw [hx, hy, sub_self]
  have he := hsol (h10Sub p ξ) hz
  rw [integral_pair_sub hA] at he
  have hF := hA.memVectorL2On_matVecMul p.toH1Function.gradMemL2
  have hi := integrableOn_vecDot_of_memVectorL2On hF p.toH1Function.gradMemL2
  have hj := integrableOn_vecNormSq_of_memVectorL2On ξ.toH1Function.gradMemL2
  have hmono : (∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x))
      (ξ.toH1Function.grad x)) ≤
      (1 / 2 : ℝ) * (∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x))
        (p.toH1Function.grad x)) + 4 * ∫ x in B, vecNormSq (ξ.toH1Function.grad x) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _) (hj.const_mul _)]
    refine integral_mono_ae (integrableOn_vecDot_of_memVectorL2On hF ξ.toH1Function.gradMemL2)
      ((hi.const_mul _).add (hj.const_mul _)) ?_
    filter_upwards [hsharp, hA.coercive] with x hx hc
    let u := p.toH1Function.grad x
    let v := ξ.toH1Function.grad x
    change vecDot (matVecMul (A x) u) v ≤
      (1 / 2 : ℝ) * vecDot (matVecMul (A x) u) u + 4 * vecNormSq v
    rw [vecDot_comm (matVecMul (A x) u) u]
    by_cases hv : v = 0
    · rw [hv]
      rw [PDE.DGNM.vecDot_zero_right, vecNormSq, PDE.DGNM.vecDot_zero_left, mul_zero, add_zero]
      have hu := (mul_nonneg hκ (vecNormSq_nonneg u)).trans (hc u)
      exact mul_nonneg (by norm_num) hu
    · obtain ⟨hlo, hup⟩ := hx hv u
      have hdot := (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul (matVecMul (A x) u) v)
      calc
        _ ≤ (2 * vecEuclideanNorm u) * vecEuclideanNorm v :=
          hdot.trans (mul_le_mul_of_nonneg_right hup (vecEuclideanNorm_nonneg _))
        _ ≤ (1 / 2 : ℝ) * vecDot u (matVecMul (A x) u) + 4 * vecNormSq v := by
          nlinarith only [hlo, vecEuclideanNorm_sq u, vecEuclideanNorm_sq v,
            sq_nonneg (vecEuclideanNorm u / 2 - 2 * vecEuclideanNorm v)]
  linarith only [he, hmono]

/-- The cap at a level (0≤k≤1) has exactly (k) times the energy of the potential. -/
theorem potential_cap_energy (hB : IsOpen B) (hfin : volume B ≠ ⊤)
    (hA : IsBoundedCoercive A B κ M) (p : H10Function B)
    (hp : ∀ᵐ x ∂volume.restrict G, p.toH1Function.toFun x = 1)
    (hsol : ∀ v : H10Function B,
      (∀ᵐ x ∂volume.restrict G, v.toH1Function.toFun x = 0) →
      ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (v.toH1Function.grad x) = 0)
    {k : ℝ} (hk : 0 ≤ k) (hk₁ : k ≤ 1) :
    let w := (minH10 hB hfin p hk).toH1Function
    (∫ x in B, vecDot (matVecMul (A x) (w.grad x)) (w.grad x)) =
      k * ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (p.toH1Function.grad x) := by
  classical
  let w := minH10 hB hfin p hk
  obtain ⟨kp, hkp⟩ := exists_h10_smul k p
  have hz : ∀ᵐ x ∂volume.restrict G, (h10Sub w kp).toH1Function.toFun x = 0 := by
    filter_upwards [hp] with x hx
    rw [h10Sub_toH1Function, H1Function.sub_toFun, minH10_toFun, hkp,
      H1Function.smul_toFun]
    change min (p.toH1Function.toFun x) k - k * p.toH1Function.toFun x = 0
    rw [hx, min_eq_right hk₁, mul_one, sub_self]
  have he := hsol (h10Sub w kp) hz
  rw [integral_pair_sub hA] at he
  change (∫ x in B, vecDot (matVecMul (A x) (w.toH1Function.grad x)) (w.toH1Function.grad x)) = _
  calc
    _ = ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (w.toH1Function.grad x) := by
      apply integral_congr_ae
      filter_upwards with x
      have hg : w.toH1Function.grad x =
          {y | p.toH1Function.toFun y ≤ k}.indicator p.toH1Function.grad x :=
        congrFun (minH10_grad hB hfin p hk) x
      rw [hg]
      by_cases hx : p.toH1Function.toFun x ≤ k
      · rw [indicator_of_mem (show x ∈ {y | p.toH1Function.toFun y ≤ k} from hx)]
      · rw [indicator_of_notMem (show x ∉ {y | p.toH1Function.toFun y ≤ k} from hx),
          PDE.DGNM.vecDot_zero_right, PDE.DGNM.vecDot_zero_right]
    _ = _ := by
      rw [sub_eq_zero.mp he, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [hkp, H1Function.smul_grad]
      exact PDE.DGNM.vecDot_smul_right _ _ _

private theorem eq_zero_of_energy_eq_zero (hd : 3 ≤ d)
    (hA : IsBoundedCoercive A B κ M) (hκ : 0 < κ) (w : H10Function B)
    (he : (∫ x in B, vecDot (matVecMul (A x) (w.toH1Function.grad x))
      (w.toH1Function.grad x)) = 0) :
    w.toH1Function.toFun =ᵐ[volumeOn B] 0 := by
  apply ae_eq_zero_of_grad_norm_zero hd w
  have hg := w.toH1Function.gradMemL2
  have hsq : κ * ‖hg.toHilbertVectorLp‖ ^ 2 ≤ 0 := by
    rw [← he, ← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp hg, ← integral_const_mul]
    refine integral_mono_ae ((integrableOn_vecNormSq_of_memVectorL2On hg).const_mul κ)
      (integrableOn_vecDot_of_memVectorL2On (hA.memVectorL2On_matVecMul hg) hg) ?_
    filter_upwards [hA.coercive] with x hx
    rw [vecDot_comm]
    exact hx _
  have hz := (nonpos_of_mul_nonpos_right hsq hκ).antisymm (sq_nonneg _)
  exact (sq_eq_zero_iff).mp hz

/-- The capacitary potential lies between its two Dirichlet values. -/
theorem potential_ae_mem_Icc (hd : 3 ≤ d) (hB : IsOpen B) (hfin : volume B ≠ ⊤)
    (hA : IsBoundedCoercive A B κ M) (hκ : 0 < κ) (p : H10Function B)
    (hp : ∀ᵐ x ∂volume.restrict G, p.toH1Function.toFun x = 1)
    (hsol : ∀ v : H10Function B,
      (∀ᵐ x ∂volume.restrict G, v.toH1Function.toFun x = 0) →
      ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (v.toH1Function.grad x) = 0) :
    ∀ᵐ x ∂volumeOn B, p.toH1Function.toFun x ∈ Icc (0 : ℝ) 1 := by
  classical
  let lo := minH10 hB hfin p (le_refl (0 : ℝ))
  let hi := positivePartH10 hB hfin p (zero_le_one' ℝ)
  have hlo := potential_cap_energy hB hfin hA p hp hsol (le_refl (0 : ℝ)) (zero_le_one' ℝ)
  dsimp only at hlo
  rw [zero_mul] at hlo
  have hval (x : Vec d) : hi.toH1Function.toFun x = max (p.toH1Function.toFun x - 1) 0 := rfl
  have hhi := hsol hi (hp.mono fun x hx => by rw [hval, hx, sub_self, max_self])
  have hhi' : (∫ x in B, vecDot (matVecMul (A x) (hi.toH1Function.grad x))
      (hi.toH1Function.grad x)) = 0 := by
    refine (integral_congr_ae ?_).trans hhi
    filter_upwards with x
    have hg : hi.toH1Function.grad x =
        {y | 1 < p.toH1Function.toFun y}.indicator p.toH1Function.grad x := rfl
    rw [hg]
    by_cases hx : x ∈ {y | 1 < p.toH1Function.toFun y}
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, PDE.DGNM.vecDot_zero_right, PDE.DGNM.vecDot_zero_right]
  filter_upwards [eq_zero_of_energy_eq_zero hd hA hκ lo hlo,
    eq_zero_of_energy_eq_zero hd hA hκ hi hhi'] with x hx hy
  change lo.toH1Function.toFun x = 0 at hx
  change hi.toH1Function.toFun x = 0 at hy
  rw [minH10_toFun] at hx
  rw [hval] at hy
  exact ⟨hx ▸ min_le_left _ _, sub_nonpos.mp (hy ▸ le_max_left _ _)⟩

end IsotropicDrift.Foundations.CapacityCutoff
