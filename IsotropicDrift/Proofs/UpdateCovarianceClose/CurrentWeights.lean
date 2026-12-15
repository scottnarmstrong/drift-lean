/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.Weights
import IsotropicDrift.Foundations.PatchA.DataLinear
import IsotropicDrift.Proofs.UpdateCovariance.Sobolev

/-!
# The smooth-current weights of the substep tests under a motion (Section 11)

`isCurrentWeight_move`: a family of smooth-current weights at `z` is carried by a motion to a family
at the moved site, up to the sign `±1` of the coordinate that the motion reverses.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ} (g : UpdCovMotion d)

/-- Reversing the load reverses the zero-trace solution. -/
theorem isDirichletSolution_neg_load {B : Set (Vec d)} {A : Vec d → Mat d}
    {F Du : Vec d → Vec d} {u : Vec d → ℝ}
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du) :
    IsDirichletSolution B A (fun x => -F x) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun x => -u x) (fun x => -Du x) := by
  have h2 := Foundations.PatchA.isDirichletSolution_add_smul h h (-2)
  have e1 : (fun x => F x + (-2 : ℝ) • F x) = fun x => -F x := by
    funext x; module
  have e2 : (fun x => Du x + (-2 : ℝ) • Du x) = fun x => -Du x := by
    funext x; module
  have e3 : (fun x => u x + (-2 : ℝ) * u x) = fun x => -u x := by
    funext x; ring
  rwa [e1, e2, e3] at h2

namespace UpdCovMotion

theorem basisVec_eq_single (i : Fin d) : (basisVec i : Vec d) = Pi.single i (1 : ℝ) := by
  funext j
  by_cases h : j = i
  · subst h; simp only [basisVec, Pi.single_eq_same]
  · simp only [basisVec, Pi.single_eq_of_ne h]

theorem O_single (i : Fin d) :
    matVecMul g.O (Pi.single i (1 : ℝ) : Vec d) = g.sgn i • (Pi.single (g.perm i) (1 : ℝ) : Vec d) := by
  rw [← basisVec_eq_single, g.O_basisVec, basisVec_eq_single]

theorem setAverage_smul_vec (U : Set (Vec d)) (c : ℝ) (F : Vec d → Vec d) :
    (⨍ y in U, c • F y) = c • ⨍ y in U, F y := by
  rw [setAverage_eq, setAverage_eq, integral_smul, smul_comm]

variable (p : ConstructionParams d) (kit : Kit d)

/-- The smooth-current weights move with the motion, up to the sign of the coordinate it reverses. -/
theorem isCurrentWeight_move
    (hΦ : ∀ x y : Vec d, vecEuclideanNorm x = vecEuclideanNorm y → kit.mollifier x = kit.mollifier y)
    (n ν : ℕ) (z : Fin d → ℤ) (a : (Fin d → ℤ) → Vec d) (h : IsCurrentWeight p kit n ν z a) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      IsCurrentWeight p kit n ν (g.lat z) (fun k' => c • matVecMul g.O (a (g.klat.symm k'))) := by
  obtain ⟨x, i, z₀, w, Dw, h1, h2, h3, hD, hk⟩ := h
  set S := substepScale p n (ν + 1) with hS
  have hc := g.sgn_cases i
  refine ⟨g.sgn i, hc, g.T x, g.perm i, g.lat z₀, fun y => g.sgn i * w (g.T.symm y),
    fun y => g.sgn i • matVecMul g.O (Dw (g.T.symm y)), ?_, ?_, ?_, ?_, fun k' => ?_⟩
  · rw [g.latticePoint_lat]; exact g.mem_latticeNet_T h1
  · rw [g.latticePoint_lat]; exact (g.mem_cube_T _ _ _).mpr h2
  · intro z''
    obtain ⟨w', rfl⟩ := g.lat.surjective z''
    rw [g.latticePoint_lat, g.latticePoint_lat, g.norm_T_sub, g.norm_T_sub]
    exact h3 w'
  · -- the moved Dirichlet problem
    have hm := g.isDirichletSolution_move (B := eBall (latticePoint z₀) (6 * S))
      (A := fun _ => 1) (A' := fun _ => 1)
      (F := fun y => (S * mollifierScaled kit.mollifier S (x - y)) • (Pi.single i (1 : ℝ) : Vec d))
      (F' := fun y => g.sgn i • ((S * mollifierScaled kit.mollifier S (g.T x - y)) •
        (Pi.single (g.perm i) (1 : ℝ) : Vec d)))
      (Dg := fun _ => 0) (Dg' := fun _ => 0) (Du := Dw)
      (Du' := fun y => matVecMul g.O (Dw (g.T.symm y)))
      (s := fun _ => 0) (s' := fun _ => 0) (b := fun _ => 0) (b' := fun _ => 0)
      (u := w) (u' := fun y => w (g.T.symm y))
      (fun y => g.conj_one.symm) (fun y => ?_) (fun y => rfl) (fun y => rfl)
      (fun y => (g.matVecMul_O_zero).symm) (fun y => by simp only [Homeomorph.symm_apply_apply])
      (fun y => by simp only [Homeomorph.symm_apply_apply]) hD
    · rw [g.image_eBall, ← g.latticePoint_lat] at hm
      rcases hc with hc | hc
      · simpa only [hc, one_smul, one_mul] using hm
      · have hn := isDirichletSolution_neg_load hm
        simpa only [hc, neg_smul, one_smul, neg_mul, one_mul, neg_neg] using hn
    · rw [g.matVecMul_O_smul, g.O_single, g.T_sub, g.mollifierScaled_O hΦ, smul_comm]
  · obtain ⟨k, rfl⟩ := g.klat.surjective k'
    obtain ⟨hk1, hk2⟩ := hk k
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [← g.cellCenter_T, g.latticePoint_lat, g.inSelector_T] at hs
      rw [← g.cellCenter_T, ← g.image_cube, g.setAverage_image_vec]
      have e : (fun y => (S * mollifierScaled kit.mollifier S (g.T x - g.T y)) •
            (Pi.single (g.perm i) (1 : ℝ) : Vec d) +
          g.sgn i • matVecMul g.O (Dw (g.T.symm (g.T y)))) =
          fun y => g.sgn i • matVecMul g.O
            ((S * mollifierScaled kit.mollifier S (x - y)) • (Pi.single i (1 : ℝ) : Vec d) + Dw y) := by
        funext y
        rw [Homeomorph.symm_apply_apply, g.matVecMul_O_add, g.matVecMul_O_smul, g.O_single,
          g.T_sub, g.mollifierScaled_O hΦ, smul_add]
        congr 1
        rcases hc with h | h <;> simp only [h, one_smul, neg_smul, smul_neg, neg_neg]
      show g.sgn i • matVecMul g.O (a (g.klat.symm (g.klat k))) = _
      rw [e, UpdCovMotion.setAverage_smul_vec, g.setAverage_matVecMul, Equiv.symm_apply_apply, hk1 hs]
    · rw [← g.cellCenter_T, g.latticePoint_lat, g.inSelector_T] at hs
      show g.sgn i • matVecMul g.O (a (g.klat.symm (g.klat k))) = 0
      rw [Equiv.symm_apply_apply, hk2 hs, g.matVecMul_O_zero, smul_zero]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
