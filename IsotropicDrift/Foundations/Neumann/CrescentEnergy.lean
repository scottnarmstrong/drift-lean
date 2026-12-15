/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.ParentBalls
public import IsotropicDrift.Foundations.Neumann.Energy

/-!
# Mean-zero Neumann energy on physical crescents

The scalar and flux estimates serve the one-crescent solve in Section 4 of an earlier version.
-/

public section

open MeasureTheory PDE Set Filter Metric Topology
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

local notation "Iₗ" => (ContinuousLinearMap.id ℝ (Vec d))

/-- A physical crescent is contained in its child double. -/
theorem physicalCrescent_subset_ball (J : Finset (Fin d)) (T : Vec d →L[ℝ] Vec d) (β z : Vec d)
    {R : ℝ} (hR : 0 < R) : physicalCrescent J T β z R ⊆ euclideanBall z (2 * R) := by
  intro x hx
  have h := (mem_unitCrescent.mp ((mem_physicalCrescent_iff J T β z hR x).mp hx)).1.2
  change vecEuclideanNorm (R⁻¹ • (x - z) - 0) < 2 at h
  rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul] at h
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ((div_lt_iff₀ hR).mp h)

/-- For all parent row sets in a fixed dimension, one coefficient
neighborhood and one energy constant work for every translate and scale.
Any other weak solution differs by a constant almost everywhere. -/
theorem exists_eventually_weakSolution_on_physicalCrescent (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (Iₗ, 0),
      ∀ (J : Finset (Fin d)) (z : Vec d) (R : ℝ), 0 < R →
      ∀ {f : Vec d → ℝ} (hf : MemL2On (physicalCrescent J a.1 a.2 z R) f)
        (_hf₀ : MeanZeroOn (physicalCrescent J a.1 a.2 z R) f)
        {F : Vec d → Vec d} (hF : GradMemLpOn (physicalCrescent J a.1 a.2 z R) 2 F),
      ∃ u : H1Function (physicalCrescent J a.1 a.2 z R),
        MeanZeroOn (physicalCrescent J a.1 a.2 z R) u ∧ IsWeakSolution u f F ∧
        Real.sqrt (∫ x in physicalCrescent J a.1 a.2 z R, vecNormSq (u.grad x)) ≤
          C * R * ‖hf.toLp f‖ + ‖hF.toHilbertVectorLp‖ ∧
        ∀ v : H1Function (physicalCrescent J a.1 a.2 z R), IsWeakSolution v f F →
          v.toFun =ᵐ[volumeOn (physicalCrescent J a.1 a.2 z R)]
            fun x => u x + integralAverage (physicalCrescent J a.1 a.2 z R) (v - u).toFun := by
  classical
  choose C hC hBound using fun J : Finset (Fin d) =>
    exists_eventually_centered_poincare_on_physicalCrescent hd J
  let M := ∑ J, C J
  have hM : 0 ≤ M := Finset.sum_nonneg fun J _ => hC J
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [eventually_all.2 hBound] with a ha
  intro J z R hR f hf hf₀ F hF
  obtain ⟨hne, hP⟩ := ha J z R hR
  let U := physicalCrescent J a.1 a.2 z R
  have ho : IsOpen U := isOpen_physicalCrescent J a.1 a.2 z hR
  have hb := (isOpenBoundedConvexDomain_euclideanBall z
    (show 0 < 2 * R by positivity)).isBoundedDomain.isBounded
  have htop : volume U < ∞ :=
    (hb.subset (physicalCrescent_subset_ball J a.1 a.2 z hR)).measure_lt_top
  have hJM : C J ≤ M := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ J)
  have hP' (u : H1Function U) :
      (∫ x in U, (u x - integralAverage U u) ^ 2) ≤
        (Real.sqrt M * R) ^ 2 * ∫ x in U, vecNormSq (u.grad x) := by
    have he : (Real.sqrt M * R) ^ 2 = M * R ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM]
    refine (hP u).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJM (sq_nonneg _))
      (integral_nonneg fun _ => vecNormSq_nonneg _)
  obtain ⟨u, hu₀, hu, he⟩ := exists_weakSolution_of_poincare
    (ho.measure_pos volume hne) htop (mul_nonneg (Real.sqrt_nonneg _) hR.le) hP' hf hf₀ hF
  exact ⟨u, hu₀, hu, he, fun v hv => hv.ae_eq_add_const_of_poincare htop hP' hu⟩

end IsotropicDrift.Foundations.Neumann
