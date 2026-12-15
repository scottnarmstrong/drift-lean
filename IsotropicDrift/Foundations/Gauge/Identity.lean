/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.Defs
public import IsotropicDrift.Foundations.Gauge.LocalData
import IsotropicDrift.Foundations.Gauge.IdentityH10
import IsotropicDrift.Foundations.Gauge.Integrability
import IsotropicDrift.Foundations.Gauge.Test

/-! # Gauge identity on an arbitrary open set

A compact test reduces the first identity of `e.gauge.identity` to a
finite-measure neighborhood of its support.
-/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Set Filter
open scoped ENNReal

/-- The first identity of `e.gauge.identity` on an arbitrary open set.
All four pairings are integrable and the multiplied test has the
displayed weak gradient. -/
theorem gauge_weak_identity {d : ℕ} (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V)
    {a h : Vec d → Mat d} {b Dρ Du : Vec d → Vec d} {ρ u : Vec d → ℝ} {M : ℝ}
    {Dh : Fin d → Fin d → Vec d → Vec d}
    (ha : ∀ i j, AEStronglyMeasurable (fun x => a x i j) (volumeOn V))
    (hM : ∀ᵐ x ∂volumeOn V, ∀ z, vecEuclideanNorm (matVecMul (a x) z) ≤
      M * vecEuclideanNorm z)
    (hρ : W1pLoc V (ENNReal.ofReal (2 * d)) ρ) (hwρ : HasWeakGradientOn V ρ Dρ)
    (hDρ : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dρ x i))
    (hb : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => b x i))
    (hh : ∀ i j, W1pLoc V (ENNReal.ofReal (2 * d)) (fun x => h x i j))
    (hwh : ∀ i j, HasWeakGradientOn V (fun x => h x i j) (Dh i j))
    (hDh : ∀ i j, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dh i j x i))
    (hs : ∀ x ∈ V, ∀ i j, h x i j = -h x j i)
    (hu : W1pLoc V 2 u) (hwu : HasWeakGradientOn V u Du)
    (hDu : ∀ i, MemLpLocOn V 2 (fun x => Du x i)) (φ : WeakTestFunction V) :
    let t := φ.toFun
    let Dt (x : Vec d) (i : Fin d) := φ.partialDeriv i x
    let P (x : Vec d) (i : Fin d) := t x * Dρ x i + ρ x * Dt x i
    let L₁ (x : Vec d) := vecDot (matVecMul (a x) (Du x)) (P x)
    let L₂ (x : Vec d) := vecDot (fun j => ρ x * t x * b x j) (Du x)
    let R₁ (x : Vec d) := vecDot (matVecMul (gaugedCoeff a ρ h x) (Du x)) (Dt x)
    let R₂ (x : Vec d) := vecDot (fun j => t x * gaugedDrift a b ρ Dρ Dh x j) (Du x)
    (∃ w : W1pFunction V (ENNReal.ofReal (2 * d)), w.toFun = (fun x => ρ x * t x) ∧
      w.grad = P ∧ HasCompactSupport w.toFun ∧ tsupport w.toFun ⊆ V) ∧
    IntegrableOn L₁ V ∧ IntegrableOn L₂ V ∧ IntegrableOn R₁ V ∧ IntegrableOn R₂ V ∧
    (∫ x in V, L₁ x + L₂ x) = ∫ x in V, R₁ x + R₂ x := by
  dsimp only
  have hp₁ : 1 ≤ ENNReal.ofReal (2 * (d : ℝ)) := one_le_two.trans (gauge_two_le_exp hd)
  refine ⟨exists_w1p_compact_gauge_test hV hp₁ hρ hwρ hDρ φ, ?_⟩
  obtain ⟨W, hW, hφW, hWV, hWc⟩ :=
    exists_open_between_and_isCompact_closure φ.hasCompactSupport hV φ.tsupport_subset
  have hsWV : W ⊆ V := subset_closure.trans hWV
  have hfin : volume W ≠ ⊤ := ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne
  obtain ⟨r, hr, hdr⟩ := exists_w1pFunction_on_compact_subdomain hW hWc hWV hρ hwρ hDρ
  obtain ⟨v, _, hdv⟩ := exists_w1pFunction_on_compact_subdomain hW hWc hWV hu hwu hDu
  let ψ := H10Function.ofContDiff hW φ.contDiff φ.hasCompactSupport hφW
  have hψt : ψ.toH1Function.toFun = φ.toFun := H10Function.ofContDiff_toFun ..
  have hψD : ψ.toH1Function.grad = fun x i => φ.partialDeriv i x :=
    H10Function.ofContDiff_grad ..
  have htop (f : Vec d → ℝ) (hf : W1pLoc V (ENNReal.ofReal (2 * d)) f) :
      MemLpOn W ∞ f := by
    have htop := memLpLocOn_top_of_w1pLoc (by omega) hV (by
      have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [hd']) hf
    exact (htop _ hWc hWV).mono_measure (Measure.restrict_mono_set _ subset_closure)
  have restrictLp {f : Vec d → ℝ} {q : ℝ≥0∞} (hf : MemLpLocOn V q f) : MemLpOn W q f :=
    (hf _ hWc hWV).mono_measure (Measure.restrict_mono_set _ subset_closure)
  have hmeas (i j : Fin d) : AEStronglyMeasurable (fun x => a x i j) (volumeOn W) :=
    (ha i j).mono_measure (Measure.restrict_mono_set _ hsWV)
  have hbound := hM.filter_mono (ae_mono (Measure.restrict_mono_set volume hsWV))
  have hresult := gauge_weak_identity_h10 hd hW hfin hmeas hbound r (hr ▸ htop ρ hρ)
    (fun j => restrictLp (hb j)) (fun i j => htop _ (hh i j))
    (fun i j => (hwh i j).restrict hW hsWV) (fun i j => restrictLp (hDh i j))
    (fun x hx => hs x (hsWV hx)) v.toH1Function ψ
  dsimp only [W1pFunction.toH1Function_grad] at hresult
  rw [hr, hdr, hdv, hψt, hψD] at hresult
  obtain ⟨_, _, hi₁, hi₂, hi₃, hi₄, he⟩ := hresult
  have htest0 (x : Vec d) (hx : x ∉ W) : φ.toFun x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy => hx (hφW hy))
  have hgrad0 (x : Vec d) (hx : x ∉ W) (i : Fin d) : φ.partialDeriv i x = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hy => hx (hφW (tsupport_fderiv_apply_subset ℝ (basisVec i) hy)))
  have hi {f : Vec d → ℝ} (hf : IntegrableOn f W) (hz : ∀ x ∉ W, f x = 0) :
      IntegrableOn f V :=
    hf.of_forall_sdiff_eq_zero hV.measurableSet (fun x hx => hz x hx.2)
  have hl {f : Vec d → ℝ} (hz : ∀ x ∉ W, f x = 0) :
      (∫ x in V, f x) = ∫ x in W, f x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hsWV
      (fun x hx => hz x hx.2)
  have z₁ (x : Vec d) (hx : x ∉ W) :
      vecDot (matVecMul (a x) (Du x))
        (fun i => φ.toFun x * Dρ x i + ρ x * φ.partialDeriv i x) = 0 := by
    simp only [vecDot, htest0 x hx, hgrad0 x hx, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  have z₂ (x : Vec d) (hx : x ∉ W) :
      vecDot (fun j => ρ x * φ.toFun x * b x j) (Du x) = 0 := by
    simp only [vecDot, htest0 x hx, zero_mul, mul_zero, Finset.sum_const_zero]
  have z₃ (x : Vec d) (hx : x ∉ W) :
      vecDot (matVecMul (gaugedCoeff a ρ h x) (Du x)) (fun i => φ.partialDeriv i x) = 0 := by
    simp only [vecDot, hgrad0 x hx, mul_zero, Finset.sum_const_zero]
  have z₄ (x : Vec d) (hx : x ∉ W) :
      vecDot (fun j => φ.toFun x * gaugedDrift a b ρ Dρ Dh x j) (Du x) = 0 := by
    simp only [vecDot, htest0 x hx, zero_mul, Finset.sum_const_zero]
  refine ⟨hi hi₁ z₁, hi hi₂ z₂, hi hi₃ z₃, hi hi₄ z₄, ?_⟩
  rw [hl (fun x hx => by simp only [z₁ x hx, z₂ x hx, add_zero]),
    hl (fun x hx => by simp only [z₃ x hx, z₄ x hx, add_zero])]
  exact he

end IsotropicDrift.Foundations
