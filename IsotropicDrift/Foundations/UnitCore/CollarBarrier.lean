/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.UnitCore.PuncturedTrace
import IsotropicDrift.Foundations.UnitCore.SupersolutionComparison
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Foundations.Truncation.PositivePart
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# Barrier tests on a perforated repair domain

In the comparison of Section 13, nonnegativity of the barrier
controls the trace on the outer ball. On an interior collar where order is
known, the positive part vanishes and can be restricted past the conductor.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift Truncation

variable {d : ℕ} {W : Set (Vec d)}

/-- A harmonic comparison on a punctured domain, using zero trace on the
outer domain and an a.e. bound in an inner collar (Section 13). -/
theorem ae_abs_le_of_punctured_collar_barrier (hd : 3 ≤ d) (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) {K O : Set (Vec d)} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O)
    (w : H10Function W) (b : H1Function W)
    (hb₀ : ∀ᵐ x ∂volumeOn W, 0 ≤ b x)
    (hcollar : ∀ᵐ x ∂volumeOn ((W \ K) ∩ O), |w x| ≤ b x)
    {a : CoeffField d} {κ M : ℝ} (hκ : 0 < κ) (ha : IsBoundedCoercive a (W \ K) κ M)
    (hw : IsWeakDivergenceFormH10SolutionOn a (W \ K)
      (w.toH1Function.restrict (hW.sdiff hK.isClosed) sdiff_subset) 0 0)
    (hb : ∀ φ : H10Function (W \ K), (∀ᵐ x ∂volumeOn (W \ K), 0 ≤ φ x) →
      0 ≤ ∫ x in W \ K, vecDot (matVecMul (a x) (b.grad x)) (φ.grad x)) :
    ∀ᵐ x ∂volumeOn (W \ K), |w x| ≤ b x := by
  let V := W \ K
  have hV : IsOpen V := hW.sdiff hK.isClosed
  have hVW : V ⊆ W := sdiff_subset
  have hfin : volume W ≠ ⊤ := hWb.measure_lt_top.ne
  have htest (v : H10Function W)
      (hvb : ∀ᵐ x ∂volumeOn (V ∩ O), v x ≤ b x) :
      MemH10 V (fun x => max (v x - b x) 0) := by
    let z := positivePart hW hfin (v.toH1Function - b) 0
    let p := positivePartH10 hW hfin v (show (0 : ℝ) ≤ 0 from le_rfl)
    have hval (x : Vec d) : z x = max (v x - b x) 0 := by
      change max (v x - b x - 0) 0 = _
      rw [sub_zero]
    have hdom : ∀ᵐ x ∂volumeOn W, z x ≤ p x := by
      filter_upwards [hb₀] with x hx
      rw [hval]
      change max (v x - b x) 0 ≤ max (v x - 0) 0
      exact max_le_max (sub_le_sub_left hx _) le_rfl
    have hzne : ∀ᵐ x ∂volumeOn W, 0 ≤ z x :=
      Eventually.of_forall fun x => hval x ▸ le_max_right _ _
    have htrace := memH10_of_ae_nonneg_of_ae_le hW hfin z p hzne hdom
    let v₀ := ofMemH10 hW z htrace
    have hzero : ∀ᵐ x ∂volumeOn (V ∩ O), v₀ x = 0 := by
      filter_upwards [hvb] with x hx
      change z x = 0
      rw [hval, max_eq_right (sub_nonpos.mpr hx)]
    have ht := memH10_sdiff_of_zero_on_collar hW hK hO hKO v₀ hzero
    have he : v₀.toFun = fun x => max (v x - b x) 0 := funext hval
    rwa [he] at ht
  have hp : MemH10 V (fun x => max (w x - b x) 0) :=
    htest w (hcollar.mono fun _ hx => (le_abs_self _).trans hx)
  let w' := h10Sub (h10Sub w w) w
  have hneg (x : Vec d) : w' x = -w x := by
    change w x - w x - w x = -w x
    rw [sub_self, zero_sub]
  have hn : MemH10 V (fun x => max (-w x - b x) 0) := by
    have ht := htest w' (hcollar.mono fun x hx => (hneg x).trans_le ((neg_le_abs _).trans hx))
    simpa only [hneg] using ht
  exact ae_abs_le_of_supersolution hd hV (hWb.subset hVW).measure_lt_top.ne hκ ha (b := b.restrict hV hVW) hw hb hp hn

end IsotropicDrift.Foundations.UnitCore
