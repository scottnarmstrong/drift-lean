/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentPoincare
public import IsotropicDrift.Foundations.Neumann.Energy

/-!
# Mean-zero Neumann energy on attached crescents

The normal pairing in Section 4 of an earlier version includes every H¹ test on the physical
crescent. The normalized chart yields the Poincaré constant and the existing
variational Neumann theorem supplies the potential.
-/

public section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Pointwise

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- A physical crescent is open and bounded in the ambient product topology. -/
theorem isOpen_bounded_scaledPhysicalCrescent {q : ℝ} (hq : 1 < q)
    (T : CoordEquiv d) (β c : Vec d) (I : Finset (Fin d)) {R : ℝ} (hR : 0 < R) :
    IsOpen (scaledPhysicalCrescent c R T β I q) ∧
      Bornology.IsBounded (scaledPhysicalCrescent c R T β I q) := by
  let P := physicalCrescent T β I q
  let f : Vec d → Vec d := fun x => R⁻¹ • (x - c)
  have hf : Continuous f := by
    change Continuous (fun x : Vec d => R⁻¹ • (x - c))
    fun_prop
  have he : scaledPhysicalCrescent c R T β I q = f ⁻¹' P := by
    ext x
    rw [scaledPhysicalCrescent, mem_translateSet_iff_sub_mem]
    constructor
    · rintro ⟨y, hy, h⟩
      change R⁻¹ • (x - c) ∈ P
      rw [← h, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      exact hy
    · intro hx
      exact ⟨f x, hx, by simp only [f, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩
  refine ⟨?_, ?_⟩
  · rw [he]
    exact (isOpen_physicalCrescent T β I q).preimage hf
  ·
    have hsub : scaledPhysicalCrescent c R T β I q ⊆
        translateSet c (R • roundAnnulus 0 1 q) := by
      intro x hx
      rw [scaledPhysicalCrescent, mem_translateSet_iff_sub_mem] at hx
      rw [mem_translateSet_iff_sub_mem]
      obtain ⟨y, hy, h⟩ := hx
      exact ⟨y, hy.1, h⟩
    rw [smul_roundAnnulus hR, translateSet_roundAnnulus, smul_zero, zero_add, mul_one] at hsub
    have hRq : 0 < R * q := mul_pos hR (zero_lt_one.trans hq)
    exact (isOpenBoundedConvexDomain_euclideanBall c hRq).isBoundedDomain.isBounded.subset
      (hsub.trans sdiff_subset)

/-- A quantitatively nondegenerate attached crescent has a positive-volume
interior. -/
theorem scaledPhysicalCrescent_nonempty (hd : 0 < d) {q : ℝ} (hq : 1 < q)
    (T : CoordEquiv d) (β c : Vec d) (I : Finset (Fin d)) {R : ℝ}
    (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2) :
    (scaledPhysicalCrescent c R T β I q).Nonempty := by
  obtain ⟨y, hy⟩ := orthantShell_nonempty hd I hq
  let x := crescentChartInv T β y
  have hx := mapsTo_crescentChartInv hq T β I
    (fun _ hw => crescent_enclosure_of_small T β hq hsmall
      (roundAnnulus_subset_paddedClosedShell hq hw)) hy
  refine ⟨R • x + c, ?_⟩
  rw [scaledPhysicalCrescent, mem_translateSet_iff_sub_mem, add_sub_cancel_right]
  exact ⟨x, hx, rfl⟩

/-- The full H¹ Neumann problem on an attached crescent has the ordinary L²
energy bound, with scalar cost proportional to the physical radius and flux
cost one. -/
theorem exists_uniform_neumann_on_scaledPhysicalCrescent (hd : 2 ≤ d) {q : ℝ}
    (hq : 1 < q) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2 →
      ∀ (I : Finset (Fin d)) (c : Vec d) (R : ℝ), 0 < R →
      ∀ {f : Vec d → ℝ} (hf : MemL2On (scaledPhysicalCrescent c R T β I q) f),
      MeanZeroOn (scaledPhysicalCrescent c R T β I q) f →
      ∀ {F : Vec d → Vec d} (hF : GradMemLpOn (scaledPhysicalCrescent c R T β I q) 2 F),
      ∃ u : H1Function (scaledPhysicalCrescent c R T β I q),
        MeanZeroOn (scaledPhysicalCrescent c R T β I q) u ∧ Neumann.IsWeakSolution u f F ∧
        Real.sqrt (∫ x in scaledPhysicalCrescent c R T β I q, vecNormSq (u.grad x)) ≤
          C * R * ‖hf.toLp f‖ + ‖hF.toHilbertVectorLp‖ := by
  obtain ⟨C, hC, hP⟩ := exists_uniform_poincare_sq_on_scaledPhysicalCrescent hd hq K
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun T β hT hTi hβ hsmall I c R hR f hf hf0 F hF => ?_⟩
  have hdom := isOpen_bounded_scaledPhysicalCrescent hq T β c I hR
  have hn := scaledPhysicalCrescent_nonempty (by omega) hq T β c I (R := R) hsmall
  apply Neumann.exists_weakSolution_of_poincare
    (hdom.1.measure_pos volume hn) hdom.2.measure_lt_top (by positivity) ?_ hf hf0 hF
  intro v
  rw [mul_pow, Real.sq_sqrt hC]
  exact hP T β hT hTi hβ hsmall I c R hR v

end IsotropicDrift.Foundations.Poincare
