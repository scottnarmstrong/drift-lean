/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.CellMass
public import IsotropicDrift.Proofs.UpdateCovarianceClose.CurrentWeights

/-!
# The substep test `𝒯^sub_{n,ν}(z)` under a motion (Section 11)

`substepTest_move`: if the cell solutions move (`hsol`), the substep test at `z` for the data
`(𝒫_n^-, st, ω, f_ν)` implies the substep test at `g.lat z` for the moved data. The converse is
the same statement for the inverse motion (`UpdCovMotion.inv`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ} (g : UpdCovMotion d) (p : ConstructionParams d) (kit : Kit d)

namespace UpdCovMotion

theorem inv_klat_symm (k : Fin d → ℤ) : g.inv.klat.symm k = g.klat k := by
  apply g.inv.klat.injective
  rw [Equiv.apply_symm_apply]
  apply UpdCovMotion.latticePoint_injective
  rw [g.inv.latticePoint_klat, g.latticePoint_klat]
  change latticePoint k = Matrix.mulVec g.O.transpose (Matrix.mulVec g.O (latticePoint k))
  rw [Matrix.mulVec_mulVec, g.transpose_mul, Matrix.one_mulVec]

theorem inv_lat_lat (z : Fin d → ℤ) : g.inv.lat (g.lat z) = z := by
  apply UpdCovMotion.latticePoint_injective
  rw [g.inv.latticePoint_lat, g.latticePoint_lat, g.inv_T_T]

theorem vecDot_O_transpose (a y : Vec d) :
    vecDot (matVecMul g.O.transpose a) y = vecDot a (matVecMul g.O y) := by
  have h := g.dot_O (matVecMul g.O.transpose a) y
  have e : matVecMul g.O (matVecMul g.O.transpose a) = a := by
    change Matrix.mulVec g.O (Matrix.mulVec g.O.transpose a) = a
    rw [Matrix.mulVec_mulVec, g.mul_transpose, Matrix.one_mulVec]
  rw [e] at h
  exact h.symm

theorem finsum_reindex_weights (a' Y : (Fin d → ℤ) → Vec d) :
    (∑ᶠ k', vecDot (a' k') (matVecMul g.O (Y (g.klat.symm k')))) =
      ∑ᶠ k, vecDot (matVecMul g.O.transpose (a' (g.klat k))) (Y k) := by
  rw [← finsum_comp_equiv g.klat]
  refine finsum_congr fun k => ?_
  rw [Equiv.symm_apply_apply, g.vecDot_O_transpose]

/-- **The substep test moves with the motion** (Section 11), given the motion of the cell solutions. -/
theorem substepTest_move
    (hΦ : ∀ x y : Vec d, vecEuclideanNorm x = vecEuclideanNorm y → kit.mollifier x = kit.mollifier y)
    (hπ : ∀ x, kit.partition (matVecMul g.O x) = kit.partition x)
    (n ν : ℕ) {Pm : Set (Vec d)} {st st' : State d} {ω ω' : Realization d}
    {f f' : Vec d → Vec d} (hf : f' =ᵐ[volume] actVec g.O g.z f)
    (hsol : ∀ (xW : Vec d) (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsCellSolution p kit n st ω xW j u Du →
      ∃ (u' : Vec d → ℝ) (Du' : Vec d → Vec d),
        IsCellSolution p kit n st' ω' (g.T xW) (g.perm j) u' Du' ∧
        ∀ᵐ y ∂(volume : Measure (Vec d)), Du' (g.T y) = g.sgn j • matVecMul g.O (Du y))
    (z : Fin d → ℤ) (h : substepTest p kit n ν Pm st ω f z) :
    substepTest p kit n ν (g.T '' Pm) st' ω' f' (g.lat z) := by
  obtain ⟨Y, hY, hW⟩ := h
  refine ⟨fun k' => matVecMul g.O (Y (g.klat.symm k')), fun k' => ?_, fun a' ha' => ?_⟩
  · obtain ⟨k, rfl⟩ := g.klat.surjective k'
    show IsCellMass p kit n ν _ st' ω' f' _ (matVecMul g.O (Y (g.klat.symm (g.klat k))))
    rw [Equiv.symm_apply_apply, ← g.cellCenter_T]
    exact g.isCellMass_move p kit hπ n ν hf (hsol _) (hY k)
  · rw [g.finsum_reindex_weights]
    rcases ha' with hG | hC
    · have hG' := g.inv.isGreenWeight_move p n ν (g.lat z) a' hG
      rw [g.inv_lat_lat] at hG'
      have hb := hW _ (Or.inl hG')
      convert hb using 3 with k
      simp only [g.inv_klat_symm]
      rfl
    · obtain ⟨c, hc, hC'⟩ := g.inv.isCurrentWeight_move p kit hΦ n ν (g.lat z) a' hC
      rw [g.inv_lat_lat] at hC'
      have hb := hW _ (Or.inr hC')
      rcases hc with rfl | rfl
      · convert hb using 3 with k
        simp only [g.inv_klat_symm, one_smul]
        rfl
      · have e : (∑ᶠ k, vecDot (matVecMul g.O.transpose (a' (g.klat k))) (Y k)) =
            -∑ᶠ k, vecDot ((-1 : ℝ) • matVecMul g.inv.O (a' (g.inv.klat.symm k))) (Y k) := by
          rw [← finsum_neg_distrib]
          refine finsum_congr fun k => ?_
          simp only [g.inv_klat_symm, neg_smul, one_smul, vecDot, Pi.neg_apply, neg_mul,
            Finset.sum_neg_distrib, neg_neg]
          rfl
        rw [e, abs_neg]
        exact hb

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
