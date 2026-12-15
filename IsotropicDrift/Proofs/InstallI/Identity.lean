/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.InstallI.Local
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
import PDEFoundation.Sobolev.WeakDerivative.Congruence

/-!
# The residual of a gauge change, from the product rule (Section 13)

Let `ρ = g ρ'`, `h = g h' + s` a.e. on an open set `O`, all in `W^{1,2d}_loc(O)`. Then a.e. on `O`
the residual of `(ρ, h)` is `g e' + (a')ᵗ ∇g - ∇·s` with `e'` the residual and `a' = ρ' a - h'`
the coefficient of the pair `(ρ', h')`. This is `l.gauge`(ii) with `χ = g`, `𝕛 = s`, proved
here directly from the product rule so that positivity of `ρ'` is not needed.
-/

public section

namespace IsotropicDrift.Construction

open PDE MeasureTheory Filter Set IsotropicDrift.Foundations
open scoped ENNReal

variable {d : ℕ}

namespace LocSob

/-- The weak gradient is unique a.e. on an open set among `W^{1,2d}_loc` representatives. -/
theorem grad_ae_eq (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V) {f g : Vec d → ℝ}
    {Df Dg : Vec d → Vec d} (hf : LocSob V f Df) (hg : LocSob V g Dg)
    (hfg : f =ᵐ[volumeOn V] g) : Df =ᵐ[volumeOn V] Dg := by
  have hp := one_le_ofReal_two_mul hd
  have hloc (u : Vec d → ℝ) (h : MemLpLocOn V (ENNReal.ofReal (2 * d)) u) :
      LocallyIntegrableOn u V volume := h.locallyIntegrableOn hV hp
  have hall : ∀ i, (fun x => Df x i) =ᵐ[volumeOn V] (fun x => Dg x i) := fun i =>
    HasWeakPartialDerivOn.ae_eq_of_ae_eq_value hV (hloc _ (W1pLoc.memLpLocOn hV hf.1))
      (hloc _ (W1pLoc.memLpLocOn hV hg.1)) (hloc _ (hf.2.2 i)) (hloc _ (hg.2.2 i)) hfg (hf.2.1 i) (hg.2.1 i)
  filter_upwards [ae_all_iff.mpr hall] with x hx
  funext i
  exact hx i

end LocSob

/-- The residual of a gauge change `ρ = g ρ'`, `h = g h' + s` (`l.gauge`(ii) with `χ = g`,
`𝕛 = s`, Section 13): a.e. on `O` it is `g e' + (a')ᵗ ∇g - ∇·s`, componentwise. -/
theorem gaugedDrift_gauge_change (hd : 3 ≤ d) {O : Set (Vec d)} (hO : IsOpen O)
    {a : Vec d → Mat d} {b : Vec d → Vec d} {ρ' g nρ : Vec d → ℝ}
    {Dρ' Dg nDρ : Vec d → Vec d} {h' s nh : Vec d → Mat d}
    {Dh' Ds nDh : Fin d → Fin d → Vec d → Vec d}
    (hρ' : LocSob O ρ' Dρ') (hh' : ∀ i j, LocSob O (fun x => h' x i j) (Dh' i j))
    (hg : LocSob O g Dg) (hs : ∀ i j, LocSob O (fun x => s x i j) (Ds i j))
    (hnρ : LocSob O nρ nDρ) (hnh : ∀ i j, LocSob O (fun x => nh x i j) (nDh i j))
    (hρ : nρ =ᵐ[volumeOn O] fun x => g x * ρ' x)
    (hh : ∀ i j, (fun x => nh x i j) =ᵐ[volumeOn O] fun x => g x * h' x i j + s x i j) :
    ∀ᵐ x ∂(volume.restrict O), ∀ j,
      gaugedDrift a b nρ nDρ nDh x j =
        g x * gaugedDrift a b ρ' Dρ' Dh' x j +
          ∑ i, gaugedCoeff a ρ' h' x i j * Dg x i - ∑ i, Ds i j x i := by
  have hDρ := LocSob.grad_ae_eq hd hO hnρ (hg.mul hd hO hρ') hρ
  have hDh (i j : Fin d) := LocSob.grad_ae_eq hd hO (hnh i j)
    (((hg.mul hd hO (hh' i j)).add hd hO (hs i j))) (hh i j)
  have hDh' : ∀ᵐ x ∂(volume.restrict O), ∀ i j,
      nDh i j x = fun k => (g x * Dh' i j x k + h' x i j * Dg x k) + Ds i j x k := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hDh i)] with x hx i j
    exact hx i j
  filter_upwards [hDρ, hDh', hρ, ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with x h1 h2 h3 h4
  intro j
  simp only [gaugedDrift, gaugedCoeff, matVecMul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, h1, h2, h3, mul_add, sub_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have e1 : ∑ i, a x i j * (ρ' x * Dg x i) = ∑ i, ρ' x * (a x i j * Dg x i) :=
    Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, a x i j * (g x * Dρ' x i) = ∑ i, g x * (a x i j * Dρ' x i) :=
    Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, ρ' x * a x i j * Dg x i = ∑ i, ρ' x * (a x i j * Dg x i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3]
  ring

end IsotropicDrift.Construction

end
