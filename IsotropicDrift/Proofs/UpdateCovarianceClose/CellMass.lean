/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.Basics
import IsotropicDrift.Proofs.UpdateCovariance.Sobolev

/-!
# The cell masses of the substep tests under a motion (Section 11)

`isCellMass_move`: the cell mass `Y_W` moves to `O Y_W`, provided the cell solutions
`u_{W,k}` move (the hypothesis `hsol`, the statement about the free fill of `y ↦ y_k` and the
Dirichlet problem of Section 11). The clean-cell test, and the integral `∫ π_W ∇u · f` with the
residual `f` known only almost everywhere, are treated here.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ} (g : UpdCovMotion d)

namespace UpdCovMotion

theorem vecAvgLpNorm_congr_ae (q : ℝ≥0∞) (U : Set (Vec d)) {f f' : Vec d → Vec d}
    (h : f =ᵐ[volume] f') : vecAvgLpNorm q U f = vecAvgLpNorm q U f' := by
  unfold vecAvgLpNorm avgLpNorm
  refine eLpNorm_congr_ae ?_
  refine Measure.ae_smul_measure (ae_restrict_of_ae ?_) _
  filter_upwards [h] with x hx
  rw [hx]

/-- The clean-cell test moves with the motion. -/
theorem cellTest_move (p : ConstructionParams d) (n ν : ℕ) {Pm : Set (Vec d)} (xW : Vec d)
    {f f' : Vec d → Vec d} (hf : f' =ᵐ[volume] actVec g.O g.z f) :
    (Disjoint (cube (g.T xW) (2 * p.rShifted (n + 1))) (g.T '' Pm) ∧
      ENNReal.ofReal (substepScale p n ν) *
          vecAvgLpNorm (2 * d : ℕ) (eBall (g.T xW) (3 * substepScale p n ν)) f' ≤
        ENNReal.ofReal (7 ^ d * substepD p n ν)) ↔
    (Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm ∧
      ENNReal.ofReal (substepScale p n ν) *
          vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) f ≤
        ENNReal.ofReal (7 ^ d * substepD p n ν)) := by
  rw [← g.image_cube, Set.disjoint_image_iff g.T.injective, ← g.image_eBall,
    vecAvgLpNorm_congr_ae _ _ hf, g.vecAvgLpNorm_image]

theorem vecDot_smul_left_cm (c : ℝ) (a b : Vec d) : vecDot (c • a) b = c * vecDot a b := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

variable (p : ConstructionParams d) (kit : Kit d)

/-- **The cell mass moves with the motion** (Section 11), given that the cell solutions move: the
solution of the moved cell problem in the direction `perm j` has the gradient `sgn j • O ∇u_j(T⁻¹ ·)`
almost everywhere. -/
theorem isCellMass_move (hπ : ∀ x, kit.partition (matVecMul g.O x) = kit.partition x)
    (n ν : ℕ) {Pm : Set (Vec d)} {st st' : State d} {ω ω' : Realization d}
    {f f' : Vec d → Vec d} {xW Y : Vec d}
    (hf : f' =ᵐ[volume] actVec g.O g.z f)
    (hsol : ∀ (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsCellSolution p kit n st ω xW j u Du →
      ∃ (u' : Vec d → ℝ) (Du' : Vec d → Vec d),
        IsCellSolution p kit n st' ω' (g.T xW) (g.perm j) u' Du' ∧
        ∀ᵐ y ∂(volume : Measure (Vec d)), Du' (g.T y) = g.sgn j • matVecMul g.O (Du y))
    (h : IsCellMass p kit n ν Pm st ω f xW Y) :
    IsCellMass p kit n ν (g.T '' Pm) st' ω' f' (g.T xW) (matVecMul g.O Y) := by
  obtain ⟨hn, hy⟩ := h
  have hiff := g.cellTest_move p n ν (Pm := Pm) xW hf
  refine ⟨fun hnot => ?_, fun hc j' => ?_⟩
  · rw [hn (fun hc => hnot (hiff.mpr hc)), g.matVecMul_O_zero]
  · obtain ⟨j, rfl⟩ := g.perm.surjective j'
    obtain ⟨u, Du, hs, hYj⟩ := hy (hiff.mp hc) j
    obtain ⟨u', Du', hs', hDu⟩ := hsol j u Du hs
    refine ⟨u', Du', hs', ?_⟩
    rw [g.coord_O, hYj, ← integral_const_mul]
    symm
    rw [g.integral_comp]
    refine integral_congr_ae ?_
    have hf' := (g.ae_iff (fun x => f' x = actVec g.O g.z f x)).mp hf
    filter_upwards [hDu, hf'] with y hy1 hy2
    rw [hy1, hy2, g.actVec_T, g.T_sub, ← g.matVecMul_O_smul, hπ, vecDot_smul_left_cm, g.dot_O]
    ring

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
