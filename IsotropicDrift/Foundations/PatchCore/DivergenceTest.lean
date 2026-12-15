/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.H1.Algebra

/-!
# Testing the patch current

The first sentence of Section 11 combines the Dirichlet equation
with the solenoidal term of Section 11. Smooth solenoidal testing extends
to the Lipschitz cutoffs via the all-`H¹₀` weak formulation.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift

variable {d : ℕ} {B : Set (Vec d)} {J : Vec d → Vec d}

/-- A globally solenoidal current square-integrable on the test domain
annihilates every zero-trace gradient on that domain, as used in Section 11. -/
theorem integral_vecDot_h10_eq_zero_of_isDivFreeOn (hJ : MemVectorL2On B J)
    (hdiv : IsDivFreeOn univ J) (v : H10Function B) :
    (∫ x in B, vecDot (J x) (v.grad x)) = 0 := by
  let z : H1Function B := 0
  have hzero (x : Vec d) : matVecMul (0 : Mat d) (z.grad x) = 0 := Matrix.zero_mulVec _
  have hL2 : IsWeakDivergenceFormL2SolutionOn (fun _ => 0) B z 0 J := by
    refine ⟨⟨?_, MemLp.zero, hJ⟩, ?_⟩
    · intro i
      change MemLp (fun x => matVecMul (0 : Mat d) (z.grad x) i) 2 (volume.restrict B)
      simp only [hzero, Pi.zero_apply]
      exact MemLp.zero
    · intro φ
      have h := hdiv.2 φ.toFun φ.contDiff φ.hasCompactSupport (subset_univ _)
      rw [Measure.restrict_univ] at h
      have hloc : (∫ x in B, vecDot (J x) (φ.grad x)) =
          ∫ x, vecDot (J x) (φ.grad x) := by
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        exact ae_of_all _ fun x hx => by
          have hg : φ.grad x = 0 := by
            funext i
            change fderiv ℝ φ.toFun x (basisVec i) = 0
            rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h))]
            rfl
          rw [hg]
          simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      have h0 : (∫ x in B, vecDot (J x) (φ.grad x)) = 0 := hloc.trans h
      rw [h0]
      simp only [hzero, Pi.zero_apply, zero_mul, integral_zero, sub_zero, vecDot,
        Finset.sum_const_zero]
  have h := (hL2.toH10SolutionOn v).2
  simp only [hzero, Pi.zero_apply, zero_mul, integral_zero, zero_sub] at h
  have he : (fun x => vecDot (0 : Vec d) (v.grad x)) = 0 := by
    funext x
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [he] at h
  change (∫ x in B, (0 : ℝ)) = _ at h
  simpa only [integral_zero, zero_eq_neg] using h

/-- The current `Y` in Section 11 has zero pairing against every
zero-trace test on the patch ball, as required in Section 11. -/
theorem patch_current_integral_eq_zero {A : Vec d → Mat d} {μ M : ℝ}
    (hA : IsBoundedCoercive (fun x => (A x).transpose) B μ M)
    {D : Hole d} {F : Vec d → Vec d} {v : Vec d → ℝ} {Dv ξ : Vec d → Vec d}
    [IsFiniteMeasure (volume.restrict B)] (hd : 3 ≤ d)
    (hdata : PatchData D A F v Dv ξ) (u : H10Function B)
    (hF : MemVectorL2On B (vecIndicator D.carrier F))
    (hsol : IsDirichletSolution B (fun x => (A x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) u u.grad)
    (φ : H10Function B) :
    ∫ x in B, vecDot
      (matTVec (A x) (u.grad x + Dv x) + vecIndicator D.carrier F x + ξ x) (φ.grad x) = 0 := by
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have restrict_two {G : Vec d → Vec d} (hG : VecMemLp (2 * d : ℕ) univ G) :
      MemVectorL2On B G := fun i =>
    ((hG i).mono_measure (by rw [Measure.restrict_univ]; exact Measure.restrict_le_self)).mono_exponent hq
  have hV : MemVectorL2On B (fun x => matTVec (A x) (Dv x) + ξ x) :=
    fun i => (hA.memVectorL2On_matVecMul (restrict_two hdata.2.2.2.1) i).add
      (restrict_two hdata.2.2.2.2.1 i)
  have hv := integral_vecDot_h10_eq_zero_of_isDivFreeOn hV hdata.2.2.2.2.2.2 φ
  have hY₀ : MemVectorL2On B (fun x => matTVec (A x) (u.grad x) + vecIndicator D.carrier F x) :=
    fun i => (hA.memVectorL2On_matVecMul u.toH1Function.gradMemL2 i).add (hF i)
  have hI := integrableOn_vecDot_of_memVectorL2On hY₀ φ.toH1Function.gradMemL2
  have hIv := integrableOn_vecDot_of_memVectorL2On hV φ.toH1Function.gradMemL2
  have he := (hsol.2.2.2.2.2.2.2 φ).2.2
  have hsplit (x : Vec d) : (matTVec (A x) (u.grad x + Dv x) + vecIndicator D.carrier F x + ξ x) =
      (matTVec (A x) (u.grad x) + vecIndicator D.carrier F x) + (matTVec (A x) (Dv x) + ξ x) := by
    have hm : matTVec (A x) (u.grad x + Dv x) =
        matTVec (A x) (u.grad x) + matTVec (A x) (Dv x) :=
      Matrix.mulVec_add _ _ _
    rw [hm]
    abel
  have hdot (x : Vec d) :
      vecDot (matTVec (A x) (u.grad x + Dv x) + vecIndicator D.carrier F x + ξ x) (φ.grad x) =
        vecDot (matTVec (A x) (u.grad x) + vecIndicator D.carrier F x) (φ.grad x) +
        vecDot (matTVec (A x) (Dv x) + ξ x) (φ.grad x) := by
    rw [hsplit]
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp only [hdot]
  rw [integral_add hI hIv, hv, add_zero]
  simpa only [matTVec, zero_mul, integral_zero] using he

end IsotropicDrift.Foundations.PatchCore
