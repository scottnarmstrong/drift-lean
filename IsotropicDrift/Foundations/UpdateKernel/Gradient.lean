/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.UpdateKernel.Distribution

/-! # Support of the update kernel gradient -/

public section

open Set Filter
open scoped Topology

namespace IsotropicDrift.Foundations.UpdateKernel

open PDE

/-- Section 11. The coordinate gradient of the update
kernel vanishes outside the open ball at the mollification scale. -/
theorem dGammaS_eq_zero_off_open_ball {d : ℕ} (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {x : Vec d} (hx : x ∉ euclideanBall 0 S) :
    Construction.dGammaS kit S x = 0 := by
  obtain ⟨R, hR, hRS, hsupport⟩ := exists_tsupport_gammaS_subset_smaller_ball hd kit hΦ hS
  have hx' : x ∉ euclideanClosedBall 0 R := fun hxR =>
    hx ((mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mpr
      (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hxR).trans_lt hRS))
  have heq : Construction.gammaS kit S =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_euclideanClosedBall (0 : Vec d) R).isOpen_compl.mem_nhds hx']
      with y hy
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (hsupport h))
  funext i
  rw [Construction.dGammaS, heq.fderiv_eq]
  change fderiv ℝ (0 : Vec d → ℝ) x (basisVec i) = 0
  rw [fderiv_zero, Pi.zero_apply, zero_apply]

/-- The update gradient vanishes outside the closed scale ball as well. -/
theorem dGammaS_eq_zero_off_ball {d : ℕ} (hd : 3 ≤ d) (kit : Construction.Kit d)
    (hΦ : Construction.MollifierSpec kit.mollifier) {S : ℝ} (hS : 0 < S)
    {x : Vec d} (hx : x ∉ euclideanClosedBall 0 S) :
    Construction.dGammaS kit S x = 0 :=
  dGammaS_eq_zero_off_open_ball hd kit hΦ hS (fun hxS =>
    hx ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mpr
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mp hxS).le))

end IsotropicDrift.Foundations.UpdateKernel

end
