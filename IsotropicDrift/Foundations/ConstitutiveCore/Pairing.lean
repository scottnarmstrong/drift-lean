/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsSolZero
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import PDEFoundation.Sobolev.H1.Pairing

/-!
# Testing with the constitutive comparison pair

The paper, Section 11.
-/

public section

open Matrix MeasureTheory PDE

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {Q : Set (Vec d)}

/-- Testing the weak equation with `h = w - e · x` and using the zero-normal flux
`J - σ e` gives `e.const.pair` (Section 11). -/
theorem setIntegral_constitutive_pair (hQ : Bornology.IsBounded Q) (e : Vec d) (σ : ℝ)
    (h : H10Function Q) (Vflat : H1Function Q)
    {qhat g : Vec d → Vec d} {F : Vec d → ℝ}
    (hq : ∀ i, MemLp (fun x => qhat x i) 2 (volume.restrict Q))
    (hg : IsSolZero Q g)
    (hweak : ∀ φ : H10Function Q, ∫ x in Q, vecDot (qhat x) (φ.grad x) =
      ∫ x in Q, F x * φ.toFun x) :
    let Dw := fun x => e + h.grad x
    let J := fun x => σ • e + g x
    (∫ x in Q, vecDot e (qhat x - σ • Vflat.grad x)) =
      (∫ x in Q, vecDot (qhat x) (Dw x) - vecDot (J x) (Vflat.grad x)) -
        ∫ x in Q, F x * h.toFun x := by
  intro Dw J
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 hQ.measure_lt_top.ne
  have hE : MemVectorL2On Q (fun _ => e) := fun i => memLp_const (e i)
  have hσE : MemVectorL2On Q (fun _ => σ • e) := fun i => memLp_const ((σ • e) i)
  have hσV : MemVectorL2On Q (fun x => σ • Vflat.grad x) :=
    fun i => (Vflat.gradMemL2 i).const_mul σ
  have hDw : MemVectorL2On Q Dw := fun i => (hE i).add (h.gradMemL2 i)
  have hJ : MemVectorL2On Q J := fun i => (hσE i).add (hg.1 i)
  have hA (x : Vec d) : vecDot e (qhat x - σ • Vflat.grad x) =
      vecDot e (qhat x) - vecDot e (σ • Vflat.grad x) := dotProduct_sub _ _ _
  have hB (x : Vec d) : vecDot (qhat x) (Dw x) =
      vecDot e (qhat x) + vecDot (qhat x) (h.grad x) := by
    change qhat x ⬝ᵥ (e + h.grad x) = _
    rw [vecDot_comm e]
    exact dotProduct_add _ _ _
  have hC (x : Vec d) : vecDot (J x) (Vflat.grad x) =
      vecDot e (σ • Vflat.grad x) + vecDot (g x) (Vflat.grad x) := by
    change (σ • e + g x) ⬝ᵥ Vflat.grad x = _
    change (σ • e + g x) ⬝ᵥ Vflat.grad x = e ⬝ᵥ (σ • Vflat.grad x) + g x ⬝ᵥ Vflat.grad x
    rw [add_dotProduct, smul_dotProduct, dotProduct_smul]
  simp only [hA]
  rw [integral_sub (integrableOn_vecDot_of_memVectorL2On hE hq)
      (integrableOn_vecDot_of_memVectorL2On hE hσV),
    integral_sub (integrableOn_vecDot_of_memVectorL2On hq hDw)
      (integrableOn_vecDot_of_memVectorL2On hJ Vflat.gradMemL2)]
  simp only [hB, hC]
  rw [integral_add (integrableOn_vecDot_of_memVectorL2On hE hq)
      (integrableOn_vecDot_of_memVectorL2On hq h.gradMemL2),
    integral_add (integrableOn_vecDot_of_memVectorL2On hE hσV)
      (integrableOn_vecDot_of_memVectorL2On hg.1 Vflat.gradMemL2),
    hweak h, hg.2 Vflat, add_zero]
  ring

end IsotropicDrift.Foundations.ConstitutiveCore
