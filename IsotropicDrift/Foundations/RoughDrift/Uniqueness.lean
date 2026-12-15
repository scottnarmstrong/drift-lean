/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.Comparison
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.Ch4.H10Truncation

/-!
# Integrability, linearity and injectivity of the weak equation

The terms of the weak equation are integrable, differences of solutions solve the homogeneous
equation, and a zero-trace solution of the homogeneous equation vanishes.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory

namespace IsotropicDrift.Foundations.RoughDrift

variable {d : ℕ} {U : Set (Vec d)} {c : Vec d → Mat d} {b F : Vec d → Vec d}
  {f : Vec d → ℝ} {κ M : ℝ}

/-- The diffusion term of the weak equation is integrable. -/
theorem integrableOn_flux (hc : IsBoundedCoercive c U κ M) (u : H1Function U)
    (φ : H10Function U) :
    IntegrableOn (fun x => vecDot (matVecMul (c x) (u.grad x)) (φ.toH1Function.grad x)) U :=
  integrableOn_vecDot_of_memVectorL2On (hc.memVectorL2On_matVecMul u.gradMemL2)
    φ.toH1Function.gradMemL2

/-- The drift term of the weak equation is integrable. -/
theorem integrableOn_drift_test (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (hb : MemDriftLpOn U b) (u : H1Function U) (φ : H10Function U) :
    IntegrableOn (fun x => vecDot (b x) (u.grad x) * φ.toH1Function.toFun x) U :=
  integrableOn_drift_mul hd hb u.gradMemL2 (memLp_h10_testExponent hd hU hUB φ)

/-- The difference of two solutions with the same sources solves the homogeneous equation. -/
theorem isWeakSol_sub {u v : H1Function U} (hu : IsWeakSol U c b f F u)
    (hv : IsWeakSol U c b f F v) : IsWeakSol U c b 0 0 (u - v) := by
  intro φ
  obtain ⟨iu, ju, eu⟩ := hu φ
  obtain ⟨iv, jv, ev⟩ := hv φ
  have h1 : (fun x => vecDot (matVecMul (c x) ((u - v).grad x)) (φ.toH1Function.grad x)) =
      fun x => vecDot (matVecMul (c x) (u.grad x)) (φ.toH1Function.grad x) -
        vecDot (matVecMul (c x) (v.grad x)) (φ.toH1Function.grad x) := by
    funext x
    change vecDot ((c x).mulVec (u.grad x - v.grad x)) _ = _
    rw [Matrix.mulVec_sub]
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rfl
  have h2 : (fun x => vecDot (b x) ((u - v).grad x) * φ.toH1Function.toFun x) =
      fun x => vecDot (b x) (u.grad x) * φ.toH1Function.toFun x -
        vecDot (b x) (v.grad x) * φ.toH1Function.toFun x := by
    funext x
    change vecDot (b x) (u.grad x - v.grad x) * _ = _
    rw [← sub_mul]
    simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2]
  refine ⟨iu.sub iv, ju.sub jv, ?_⟩
  have h0 : ∀ v : Vec d, vecDot (0 : Vec d) v = 0 := fun v => by simp [vecDot]
  simp only [Pi.zero_apply, zero_mul, integral_zero, h0, add_zero]
  rw [integral_sub iu iv, integral_sub ju jv]
  linarith only [eu, ev]

/-- A zero-trace solution of the homogeneous equation vanishes almost everywhere. -/
theorem ae_eq_zero_of_weakSol_h10 (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hκ : 0 < κ) (hc : IsBoundedCoercive c U κ M)
    (hb : MemDriftLpOn U b) (v : H10Function U) (hv : IsWeakSol U c b 0 0 v.toH1Function) :
    v.toH1Function.toFun =ᵐ[volumeOn U] 0 := by
  have hfin : volume U ≠ ⊤ := hUB.measure_lt_top.ne
  have hle : ∀ w : H10Function U, IsWeakSol U c b 0 0 w.toH1Function →
      ∀ᵐ x ∂volumeOn U, w.toH1Function.toFun x ≤ 0 := fun w hw =>
    ae_le_of_weakSol hd hU hUB hκ hc hb w.toH1Function hw
      (memH10_positivePart hU hfin w le_rfl)
  have hneg := hle (h10Sub (h10Sub v v) v) (isWeakSol_sub (isWeakSol_sub hv hv) hv)
  filter_upwards [hle v hv, hneg] with x h1 h2
  change (v.toH1Function.toFun x - v.toH1Function.toFun x) - v.toH1Function.toFun x ≤ 0 at h2
  rw [sub_self, zero_sub, neg_nonpos] at h2
  exact le_antisymm h1 h2

end IsotropicDrift.Foundations.RoughDrift
