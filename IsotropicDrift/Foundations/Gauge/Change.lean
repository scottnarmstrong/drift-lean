/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.Defs
public import IsotropicDrift.Foundations.Gauge.LocalData
import IsotropicDrift.Foundations.Gauge.ChangeAlgebra
import IsotropicDrift.Foundations.Gauge.LocalAlgebra
import PDEFoundation.Sobolev.W1p.Algebra

/-! # Change of gauge

Local Sobolev regularity and the two identities in `e.gauge.change`.
-/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Filter Set
open scoped ENNReal

private theorem localSobolev_sub {d : ℕ} {V : Set (Vec d)} (hV : IsOpen V)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Vec d → ℝ} {Df Dg : Vec d → Vec d}
    (hf : W1pLoc V p f) (hg : W1pLoc V p g)
    (hwf : HasWeakGradientOn V f Df) (hwg : HasWeakGradientOn V g Dg)
    (hDf : ∀ i, MemLpLocOn V p (fun x => Df x i))
    (hDg : ∀ i, MemLpLocOn V p (fun x => Dg x i)) :
    W1pLoc V p (fun x => f x - g x) ∧ HasWeakGradientOn V (fun x => f x - g x)
      (fun x i => Df x i - Dg x i) ∧
      ∀ i, MemLpLocOn V p (fun x => Df x i - Dg x i) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  apply localSobolev_of_compact_subdomains hV
  intro U hU hUc hUV
  obtain ⟨v, hv, hdv⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hf hwf hDf
  obtain ⟨w, hw, hdw⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hg hwg hDg
  exact ⟨v - w, by rw [W1pFunction.sub_toFun, hv, hw],
    by rw [W1pFunction.sub_grad, hdv, hdw]; rfl⟩

private theorem quotient_gradient_product (r s R S : ℝ) (hs : s ≠ 0) :
    R = (r / s) * S + s * (r * (-((s ^ 2)⁻¹) * S) + s⁻¹ * R) := by
  field_simp
  ring

/-- Gauge change with the positive continuous representative of the
denominator as the input density. -/
theorem gauge_change {d : ℕ} (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V)
    {a hp hm : Vec d → Mat d} {bp bm : Vec d → Vec d}
    {ρp ρm : Vec d → ℝ} {Dρp Dρm : Vec d → Vec d}
    {Dhp Dhm : Fin d → Fin d → Vec d → Vec d}
    (hρp : W1pLoc V (ENNReal.ofReal (2 * d)) ρp)
    (hρm : W1pLoc V (ENNReal.ofReal (2 * d)) ρm)
    (hwρp : HasWeakGradientOn V ρp Dρp) (hwρm : HasWeakGradientOn V ρm Dρm)
    (hDρp : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dρp x i))
    (hDρm : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dρm x i))
    (hcont : ContinuousOn ρm V) (hpos : ∀ x ∈ V, 0 < ρm x)
    (hhp : ∀ i j, W1pLoc V (ENNReal.ofReal (2 * d)) (fun x => hp x i j))
    (hhm : ∀ i j, W1pLoc V (ENNReal.ofReal (2 * d)) (fun x => hm x i j))
    (hwhp : ∀ i j, HasWeakGradientOn V (fun x => hp x i j) (Dhp i j))
    (hwhm : ∀ i j, HasWeakGradientOn V (fun x => hm x i j) (Dhm i j))
    (hDhp : ∀ i j k, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dhp i j x k))
    (hDhm : ∀ i j k, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dhm i j x k))
    (hskp : ∀ x ∈ V, ∀ i j, hp x i j = -hp x j i)
    (hskm : ∀ x ∈ V, ∀ i j, hm x i j = -hm x j i) :
    let χ : Vec d → ℝ := fun x => ρp x / ρm x
    let J : Vec d → Mat d := fun x => hp x - χ x • hm x
    ∃ (Dχ : Vec d → Vec d) (DJ : Fin d → Fin d → Vec d → Vec d),
      W1pLoc V (ENNReal.ofReal (2 * d)) χ ∧ HasWeakGradientOn V χ Dχ ∧
      (∀ k, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dχ x k)) ∧
      (∀ i j, W1pLoc V (ENNReal.ofReal (2 * d)) (fun x => J x i j)) ∧
      (∀ i j, HasWeakGradientOn V (fun x => J x i j) (DJ i j)) ∧
      (∀ i j k, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => DJ i j x k)) ∧
      (∀ x ∈ V, ∀ i j, J x i j = -J x j i) ∧
      ∀ᵐ x ∂volumeOn V,
        gaugedCoeff a ρp hp x = χ x • gaugedCoeff a ρm hm x - J x ∧
        ∀ j, matVecMul (gaugedCoeff a ρm hm x).transpose (Dχ x) j - (∑ i, DJ i j x i) =
          gaugedDrift a bp ρp Dρp Dhp x j - χ x * gaugedDrift a bm ρm Dρm Dhm x j -
            ρp x * (bp x j - bm x j) := by
  dsimp only
  let χ : Vec d → ℝ := fun x => ρp x / ρm x
  let Dχ (x : Vec d) (k : Fin d) :=
    ρp x * (-((ρm x) ^ 2)⁻¹ * Dρm x k) + (ρm x)⁻¹ * Dρp x k
  let DJ (i j : Fin d) (x : Vec d) (k : Fin d) :=
    Dhp i j x k - (χ x * Dhm i j x k + hm x i j * Dχ x k)
  obtain ⟨hr, hwr, hDr⟩ := localSobolev_inv hd hV hρm hwρm hDρm hcont hpos
  obtain ⟨hχ, hwχ, hDχ⟩ := localSobolev_mul hd hV hρp hr hwρp hwr hDρp hDr
  simp only [← div_eq_mul_inv] at hχ hwχ
  have hχ' : W1pLoc V (ENNReal.ofReal (2 * d)) χ := hχ
  have hwχ' : HasWeakGradientOn V χ Dχ := hwχ
  have hDχ' : ∀ k, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dχ x k) := hDχ
  have hP := fun i j => localSobolev_mul hd hV hχ' (hhm i j) hwχ' (hwhm i j) hDχ' (hDhm i j)
  have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    have hr : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hr])
  have hJ (i j : Fin d) := localSobolev_sub hV hexp (hhp i j) (hP i j).1
    (hwhp i j) (hP i j).2.1 (hDhp i j) (hP i j).2.2
  refine ⟨Dχ, DJ, hχ', hwχ', hDχ', fun i j => (hJ i j).1, fun i j => (hJ i j).2.1,
    fun i j => (hJ i j).2.2, ?_, ?_⟩
  · intro x hx i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hskp x hx i j, hskm x hx i j]
    ring
  · filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    have hn := (hpos x hx).ne'
    have hrel : ρp x = χ x * ρm x := ((div_mul_cancel₀ (ρp x) hn)).symm
    refine ⟨gaugedCoeff_change_at hrel, gaugedDrift_change_at hrel ?_ ?_⟩
    · intro i
      exact quotient_gradient_product _ _ _ _ hn
    · intro i j
      dsimp only [DJ]
      ring

end IsotropicDrift.Foundations
