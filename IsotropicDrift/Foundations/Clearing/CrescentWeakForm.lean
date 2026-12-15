/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.CrescentTransport
public import IsotropicDrift.Foundations.Poincare.Pullback

/-!
# Weak energy equation in crescent coordinates

Section 4 of an earlier version, proof step `e.annular.8`.
The scalar test is pulled back by the forward map. The resulting flux
is the Jacobian-weighted pushforward and the coefficient is the physical
energy tensor on the straightened shell.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open Poincare

variable {d : ℕ} {q : ℝ}

private theorem vecDot_smul_left (c : ℝ) (x y : Vec d) :
    vecDot (c • x) y = c * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem vecDot_euclideanTranspose (L : Vec d →L[ℝ] Vec d) (x y : Vec d) :
    vecDot x (euclideanTranspose L y) = vecDot (L x) y := by
  have hx : L x = ∑ i : Fin d, x i • L (basisVec i) := by
    calc
      L x = L (∑ i : Fin d, x i • basisVec i) := by rw [sum_smul_basisVec]
      _ = _ := by rw [map_sum]; simp only [map_smul]
  simp only [euclideanTranspose_apply, vecDot, hx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem euclideanTranspose_comp (L M : Vec d →L[ℝ] Vec d) :
    euclideanTranspose (L.comp M) = (euclideanTranspose M).comp (euclideanTranspose L) := by
  ext x i
  simp only [euclideanTranspose_apply, ContinuousLinearMap.comp_apply]
  rw [vecDot_comm (euclideanTranspose L x), vecDot_euclideanTranspose, vecDot_comm]

private theorem euclideanTranspose_id :
    euclideanTranspose (ContinuousLinearMap.id ℝ (Vec d)) = ContinuousLinearMap.id ℝ (Vec d) := by
  ext x i
  simp only [euclideanTranspose_apply, ContinuousLinearMap.id_apply, vecDot_basisVec_right]

/-- The exact divergence-form flux on the straightened shell obtained
from a native flux on the physical crescent. -/
@[expose] noncomputable def straightenedFlux (T : CoordEquiv d) (β : Vec d)
    (F : Vec d → Vec d) (y : Vec d) : Vec d :=
  let x := crescentChartInv T β y
  let L := fderiv ℝ (crescentChart T β) x
  |L.det|⁻¹ • L (F x)

private theorem pullbackGradient_eq_transpose (φ G : Vec d → Vec d) :
    pullbackGradient φ G = fun x => euclideanTranspose (fderiv ℝ φ x) (G (φ x)) := by
  funext x i
  exact (euclideanTranspose_apply _ _ _).symm

/-- A bound on the differential controls each basis coefficient. -/
theorem abs_deriv_coord_le_of_norm_le {φ : Vec d → Vec d} {x : Vec d} {M : ℝ}
    (hM : 0 ≤ M) (h : ‖fderiv ℝ φ x‖ ≤ M) (i j : Fin d) :
    |(fderiv ℝ φ x (basisVec i)) j| ≤ M := by
  have hb : ‖basisVec i‖ ≤ 1 :=
    (norm_le_vecEuclideanNorm _).trans_eq (vecEuclideanNorm_basisVec i)
  calc
    _ ≤ ‖fderiv ℝ φ x (basisVec i)‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fderiv ℝ φ x (basisVec i)) j
    _ ≤ ‖fderiv ℝ φ x‖ * ‖basisVec i‖ := (fderiv ℝ φ x).le_opNorm _
    _ ≤ M * 1 := mul_le_mul h hb (norm_nonneg _) hM
    _ = _ := mul_one _

/-- Change of weak coordinates on the physical crescent, with the
boundedness premise on the forward derivative supplied by the
near-identity chart estimate. -/
theorem exists_straightened_weakForm (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d))
    (hq : 1 < q) (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2)
    {M : ℝ} (hM : 0 ≤ M)
    (hder : ∀ x ∈ physicalCrescent T β I q, ‖fderiv ℝ (crescentChart T β) x‖ ≤ M)
    (u : H1Function (physicalCrescent T β I q)) {F : Vec d → Vec d}
    (hu : Neumann.IsWeakSolution u 0 F) :
    ∃ v : H1Function (orthantShell I q),
      v.toFun = u.toFun ∘ crescentChartInv T β ∧
      v.grad = pullbackGradient (crescentChartInv T β) u.grad ∧
      EqOn u.grad (pullbackGradient (crescentChart T β) v.grad) (physicalCrescent T β I q) ∧
      ∀ w : H1Function (orthantShell I q),
        (∫ y in orthantShell I q, vecDot (straightenedCoefficient T β y (v.grad y)) (w.grad y)) =
          ∫ y in orthantShell I q, vecDot (straightenedFlux T β F y) (w.grad y) := by
  let A := orthantShell I q
  let B := physicalCrescent T β I q
  let φ := crescentChart T β
  let ψ := crescentChartInv T β
  have hA := isOpen_orthantShell I q
  have hB := isOpen_physicalCrescent T β I q
  have hsh := roundAnnulus_subset_paddedClosedShell (d := d) hq
  have henc (x : Vec d) (hx : x ∈ roundAnnulus (0 : Vec d) 1 q) :=
    crescent_enclosure_of_small T β hq hsmall (hsh hx)
  have hφmap := mapsTo_crescentChart hq T β I henc
  have hψmap := mapsTo_crescentChartInv hq T β I henc
  have hφleft := crescentChart_leftInvOn T β I hq hsmall
  have hψleft := crescentChartInv_leftInvOn T β I hq hsmall
  let K := max ‖T.toContinuousLinearMap‖ (max ‖T.symm.toContinuousLinearMap‖ ‖β‖)
  obtain ⟨L₁, L₂, hBound⟩ := exists_uniform_crescentChart_bounds (d := d) q K hq
  obtain ⟨hL₁, hL₂, hψder⟩ := hBound T β (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hsmall
  let N : ℝ := Real.sqrt ((d : ℝ)^2 * (L₂ : ℝ)^2)
  have hN (y : Vec d) (hy : y ∈ A) (i j : Fin d) : |(fderiv ℝ ψ y (basisVec i)) j| ≤ N := by
    apply Real.abs_le_sqrt
    refine (sq_apply_le_vecNormSq _ _).trans ?_
    exact (Finset.single_le_sum
      (f := fun i => vecNormSq (fderiv ℝ ψ y (basisVec i)))
      (fun _ _ => vecNormSq_nonneg _) (Finset.mem_univ i)).trans (hψder y hy.1)
  let v := pullbackH1 hA hB ((contDiffOn_crescentChartInv T β hq hsmall).mono inter_subset_left)
    (measurable_crescentChartInv T β) hψmap hψleft (hL₁.mono (inter_subset_left.trans hsh))
    (Real.sqrt_nonneg _) hN u
  have hvg : v.grad = fun y => euclideanTranspose (fderiv ℝ ψ y) (u.grad (ψ y)) :=
    pullbackGradient_eq_transpose ψ u.grad
  have hback (y : Vec d) (hy : y ∈ A) :
      euclideanTranspose (fderiv ℝ φ (ψ y)) (v.grad y) = u.grad (ψ y) := by
    have hD := fderiv_crescentChartInv_comp_crescentChart T β I hq hsmall (hψmap hy)
    have he : φ (ψ y) = y := hψleft hy
    change (fderiv ℝ ψ (φ (ψ y))).comp (fderiv ℝ φ (ψ y)) = _ at hD
    rw [he] at hD
    rw [hvg]
    change (euclideanTranspose (fderiv ℝ φ (ψ y)))
      ((euclideanTranspose (fderiv ℝ ψ y)) (u.grad (ψ y))) = u.grad (ψ y)
    rw [← ContinuousLinearMap.comp_apply, ← euclideanTranspose_comp, hD, euclideanTranspose_id,
      ContinuousLinearMap.id_apply]
  refine ⟨v, rfl, rfl, ?_, fun w => ?_⟩
  · intro x hx
    rw [pullbackGradient_eq_transpose]
    have he := hback (φ x) (hφmap hx)
    have hx' : ψ (φ x) = x := hφleft hx
    rw [hx'] at he
    exact he.symm
  let w' := pullbackH1 hB hA (contDiffOn_forward_crescentChart T β hq hsmall I)
    (measurable_crescentChart T β) hφmap hφleft (hL₂.mono (inter_subset_left.trans hsh))
    hM (fun x hx => abs_deriv_coord_le_of_norm_le hM (hder x hx)) w
  have hwg : w'.grad = fun x => euclideanTranspose (fderiv ℝ φ x) (w.grad (φ x)) :=
    pullbackGradient_eq_transpose φ w.grad
  have hPair (G : Vec d → Vec d) :
      (∫ x in B, vecDot (G x) (w'.grad x)) =
        ∫ y in A, vecDot (straightenedFlux T β G y) (w.grad y) := by
    rw [integral_on_physicalCrescent_eq T β I hq hsmall]
    apply setIntegral_congr_fun hA.measurableSet
    intro y hy
    rw [hwg]
    change _ * vecDot (G (ψ y)) (euclideanTranspose (fderiv ℝ φ (ψ y)) (w.grad (φ (ψ y)))) = _
    have hy' : φ (ψ y) = y := hψleft hy
    rw [hy', vecDot_euclideanTranspose]
    exact (vecDot_smul_left _ _ _).symm
  have hEnergy :
      (∫ x in B, vecDot (u.grad x) (w'.grad x)) =
        ∫ y in A, vecDot (straightenedCoefficient T β y (v.grad y)) (w.grad y) := by
    rw [hPair]
    apply setIntegral_congr_fun hA.measurableSet
    intro y hy
    change vecDot (|((fderiv ℝ φ (ψ y))).det|⁻¹ • (fderiv ℝ φ (ψ y)) (u.grad (ψ y))) (w.grad y) =
      vecDot ((|((fderiv ℝ φ (ψ y))).det|⁻¹ • (fderiv ℝ φ (ψ y)).comp
        (euclideanTranspose (fderiv ℝ φ (ψ y)))) (v.grad y)) (w.grad y)
    rw [smul_apply, ContinuousLinearMap.comp_apply, hback y hy]
  rw [← hEnergy, ← hPair]
  simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using hu.2.2 w'

end IsotropicDrift.Foundations.Clearing
