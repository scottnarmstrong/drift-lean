/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.Change
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import IsotropicDrift.Foundations.Gauge.Representative

/-! # Changes of gauge with arbitrary representatives -/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Filter Set
open scoped ENNReal

/-- A continuous gauge density retains the chosen weak gradient and is
bounded pointwise on each compact subset of the open domain. -/
theorem exists_continuous_gauge_representative {d : ℕ} (hd : 3 ≤ d)
    {V : Set (Vec d)} (hV : IsOpen V) {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
    (hρ : W1pLoc V (ENNReal.ofReal (2 * d)) ρ) (hDρ : HasWeakGradientOn V ρ Dρ) :
    ∃ r : Vec d → ℝ, r =ᵐ[volumeOn V] ρ ∧ ContinuousOn r V ∧
      W1pLoc V (ENNReal.ofReal (2 * d)) r ∧ HasWeakGradientOn V r Dρ ∧
      ∀ K : Set (Vec d), IsCompact K → K ⊆ V → ∃ M : ℝ, ∀ x ∈ K, |r x| ≤ M := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨r, hre, hrc⟩ := exists_continuousOn_of_w1pLoc (by omega) hV
    (by linarith only [hd'] : (d : ℝ) < 2 * d) hρ
  refine ⟨r, hre, hrc, hρ.congr_ae hre.symm,
    SobolevAdapt.hasWeakGradientOn_congr_ae hDρ hre.symm EventuallyEq.rfl, ?_⟩
  intro K hK hKV
  obtain ⟨M, hM⟩ := hK.bddAbove_image ((hrc.mono hKV).norm)
  exact ⟨M, fun x hx => by simpa only [Real.norm_eq_abs] using hM (mem_image_of_mem _ hx)⟩

/-- Both gauge-change identities hold for the given density when its
continuous representative is positive. -/
theorem gauge_change_of_ae_positive_representative {d : ℕ} (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V)
    {a hp hm : Vec d → Mat d} {bp bm : Vec d → Vec d}
    {ρp ρm : Vec d → ℝ} {Dρp Dρm : Vec d → Vec d}
    {Dhp Dhm : Fin d → Fin d → Vec d → Vec d}
    (hρp : W1pLoc V (ENNReal.ofReal (2 * d)) ρp)
    (hρm : W1pLoc V (ENNReal.ofReal (2 * d)) ρm)
    (hwρp : HasWeakGradientOn V ρp Dρp) (hwρm : HasWeakGradientOn V ρm Dρm)
    (hDρp : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dρp x i))
    (hDρm : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dρm x i))
    (hpos : ∃ r : Vec d → ℝ, r =ᵐ[volumeOn V] ρm ∧
      ContinuousOn r V ∧ ∀ x ∈ V, 0 < r x)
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
  obtain ⟨r, hr, hrc, hrp⟩ := hpos
  have hρr := hρm.congr_ae hr.symm
  have hwr := SobolevAdapt.hasWeakGradientOn_congr_ae hwρm hr.symm EventuallyEq.rfl
  obtain ⟨Dχ, DJ, hχ, hwχ, hDχ, hJ, hwJ, hDJ, _, hidentity⟩ :=
    gauge_change (a := a) (bp := bp) (bm := bm) hd hV hρp hρr hwρp hwr hDρp hDρm
      hrc hrp hhp hhm hwhp hwhm hDhp hDhm hskp hskm
  have heχ : (fun x => ρp x / r x) =ᵐ[volumeOn V] (fun x => ρp x / ρm x) :=
    hr.mono fun x hx => congrArg (fun z => ρp x / z) hx
  have heJ (i j : Fin d) :
      (fun x => (hp x - (ρp x / r x) • hm x) i j) =ᵐ[volumeOn V]
        (fun x => (hp x - (ρp x / ρm x) • hm x) i j) :=
    heχ.mono fun x hx => congrArg (fun z : ℝ => (hp x - z • hm x) i j) hx
  refine ⟨Dχ, DJ, hχ.congr_ae heχ,
    SobolevAdapt.hasWeakGradientOn_congr_ae hwχ heχ EventuallyEq.rfl, hDχ,
    fun i j => (hJ i j).congr_ae (heJ i j),
    fun i j => SobolevAdapt.hasWeakGradientOn_congr_ae (hwJ i j) (heJ i j) EventuallyEq.rfl,
    hDJ, ?_, ?_⟩
  · intro x hx i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hskp x hx i j, hskm x hx i j]
    ring
  · filter_upwards [hr, hidentity] with x hx h
    simpa only [gaugedCoeff, gaugedDrift, hx] using h

end IsotropicDrift.Foundations
