/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.CapacityCutoff.Ball
import IsotropicDrift.Foundations.UnitCore.Conductor
import PDEFoundation.Sobolev.Ch4.LipschitzH1

/-!
# Fixed ball conductors

The potential of a closed ball in Section 13, can be chosen
before the observation point is specified. A radial cutoff suffices for
existence. The quotient cutoff is used separately to estimate the energy.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift CapacityCutoff

/-- A fixed conductor potential in the ambient ball, with its weak equation and range
(Section 13). -/
theorem exists_ball_conductor_potential {d : ℕ} (hd : 3 ≤ d) {B : Set (Vec d)}
    (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    (c : Vec d) {ℓ : ℝ} (hℓ : 0 < ℓ) (hcover : euclideanBall c (1.14 * ℓ) ⊆ B)
    (a : CoeffField d) {κ M : ℝ} (hκ : 0 < κ) (ha : IsBoundedCoercive a B κ M) :
    let G := euclideanClosedBall c ℓ
    ∃ p : H10Function B,
      (∀ᵐ y ∂volumeOn G, p y = 1) ∧
      (∀ v : H10Function B, (∀ᵐ y ∂volumeOn G, v y = 0) →
        ∫ y in B, vecDot (matVecMul (a y) (p.grad y)) (v.grad y) = 0) ∧
      ∀ᵐ y ∂volumeOn B, p y ∈ Icc (0 : ℝ) 1 := by
  intro G
  obtain ⟨ξ, hLip, hs, _, hOne, _⟩ :=
    exists_ball_capacity_ramp c (a := 1.03) (b := 1.14) (by norm_num) (by norm_num) hℓ
  have hξB := hs.trans hcover
  have hξc : HasCompactSupport ξ := hBb.isCompact_closure.of_isClosed_subset isClosed_closure
    (hξB.trans subset_closure)
  have hL : 0 ≤ 2 / ((1.14 - 1.03) * ℓ) := by positivity
  let ζ := lipH10 hB hLip hL hξc hξB
  have hGB : G ⊆ B := by
    intro y hy
    exact hcover ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr
      (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hℓ.le).mp hy).trans_lt
        (by linarith only [hℓ])))
  refine exists_conductor_potential hd hB hBb hGB hκ ha ζ ?_
  refine ae_restrict_of_forall_mem (isCompact_euclideanClosedBall c hℓ.le).measurableSet
    fun y hy => ?_
  rw [show ζ.toH1Function = lipH1 hB hLip hL hξc from lipH10_toH1Function hB hLip hL hξc hξB,
    lipH1_toFun]
  exact hOne y ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
    (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hℓ.le).mp hy).trans (by linarith only [hℓ])))

end IsotropicDrift.Foundations.UnitCore
