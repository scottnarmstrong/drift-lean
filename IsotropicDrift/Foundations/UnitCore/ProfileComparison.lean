/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.UnitCore.BarrierFamily
import IsotropicDrift.Foundations.UnitCore.HarmonicSplit
import IsotropicDrift.Foundations.UnitCore.SplitComparison

/-!
# The two-barrier estimate on the core exterior

This is the a.e. comparison in Section 13. Use conductors
with collars around the removed sets. Their weak supersolution sign
allows comparison on the original domains. The amplitudes are
respectively the exterior cap from (i) and the cap on the forced correction.
-/

public section

open PDE MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

private theorem isBoundedCoercive_restrict {d : ℕ} {U W : Set (Vec d)} {a : CoeffField d} {κ M : ℝ}
    (ha : IsBoundedCoercive a W κ M) (hUW : U ⊆ W) : IsBoundedCoercive a U κ M := by
  have hm := Measure.restrict_mono_set volume hUW
  exact ⟨fun i j => (ha.meas i j).mono_measure hm, ha.bound_nonneg,
    ae_mono hm ha.bound, ae_mono hm ha.coercive⟩

/-- The comparison of Section 13, with supersolution barriers
from padded conductor potentials. The two conductor unions cover an open
collar of the closed cores and of the closed forcing support balls. -/
theorem ae_repair_le_weighted_potentials {d N J : ℕ} (hd : 3 ≤ d)
    {B W H G O₁ O₂ : Set (Vec d)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    (hW : IsOpen W) (hWB : W ⊆ B) (hH : IsCompact H) (hG : IsCompact G) (hHG : H ⊆ G)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hHO : H ⊆ O₁) (hGO : G ⊆ O₂)
    {a : CoeffField d} {κ M : ℝ} (hκ : 0 < κ) (ha : IsBoundedCoercive a B κ M)
    {F : Vec d → Vec d} (hF : ∀ᵐ x ∂volumeOn (W \ G), F x = 0)
    (u : H1Function W) (htrace : MemH10 W (fun x => u x - 1))
    (hu : IsWeakDivergenceFormH10SolutionOn a (W \ H)
      (u.restrict (hW.sdiff hH.isClosed) sdiff_subset) 0 F)
    (v : H10Function (W \ H)) (hv : IsWeakDivergenceFormH10SolutionOn a (W \ H) v.toH1Function 0 F)
    {A L : ℝ} (hA : 2 ≤ A) (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1)
    (huRange : ∀ᵐ x ∂volumeOn (W \ H), u x ∈ Icc (0 : ℝ) A)
    (hvRange : ∀ᵐ x ∂volumeOn (W \ H), |v x| ≤ L)
    (C : Fin N → Set (Vec d)) (hCB : ∀ i, C i ⊆ B) (hOC : O₁ ⊆ ⋃ i, C i)
    (p : Fin N → H10Function B)
    (hp : ∀ i, ∀ᵐ x ∂volumeOn (C i), p i x = 1)
    (hpRange : ∀ i, ∀ᵐ x ∂volumeOn B, p i x ∈ Icc (0 : ℝ) 1)
    (hpEq : ∀ i (φ : H10Function B), (∀ᵐ x ∂volumeOn (C i), φ x = 0) →
      ∫ x in B, vecDot (matVecMul (a x) ((p i).grad x)) (φ.grad x) = 0)
    (D : Fin J → Set (Vec d)) (hDB : ∀ j, D j ⊆ B) (hOD : O₂ ⊆ ⋃ j, D j)
    (q : Fin J → H10Function B)
    (hq : ∀ j, ∀ᵐ x ∂volumeOn (D j), q j x = 1)
    (hqRange : ∀ j, ∀ᵐ x ∂volumeOn B, q j x ∈ Icc (0 : ℝ) 1)
    (hqEq : ∀ j (φ : H10Function B), (∀ᵐ x ∂volumeOn (D j), φ x = 0) →
      ∫ x in B, vecDot (matVecMul (a x) ((q j).grad x)) (φ.grad x) = 0) :
    ∀ᵐ x ∂volumeOn (W \ H), |u x - 1| ≤ A * (∑ i, p i x) + L * (∑ j, q j x) := by
  let Ω := W \ H
  let V := W \ G
  have hWb : Bornology.IsBounded W := hBb.subset hWB
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
  have hA₀ : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 2).trans hA
  obtain ⟨w, v₀, hsum, hv₀, hwEq, hvEq⟩ :=
    exists_harmonic_forced_split hW hH.isClosed hG.isClosed hHG htrace hu hF v hv
  obtain ⟨b₁, hb₁, hpos₁, hcover₁, hsuper₁⟩ :=
    exists_weighted_conductor_barrier hB hBb.measure_lt_top.ne hW hWB hκ.le ha
      C hCB p hp hpRange hpEq hA₀
  obtain ⟨b₂, hb₂, hpos₂, hcover₂, hsuper₂⟩ :=
    exists_weighted_conductor_barrier hB hBb.measure_lt_top.ne hW hWB hκ.le ha
      D hDB q hq hqRange hqEq hL₀
  have hv₀cap : ∀ᵐ x ∂volumeOn W, |v₀ x| ≤ L := by
    have hΩ : MeasurableSet Ω := (hW.sdiff hH.isClosed).measurableSet
    have hcap := (ae_restrict_iff' hΩ).mp hvRange
    filter_upwards [ae_restrict_of_ae hcap] with x hx
    rw [hv₀]
    by_cases h : x ∈ Ω
    · rw [indicator_of_mem h]
      exact hx h
    · rw [indicator_of_notMem h, abs_zero]
      exact hL₀
  have hwcap : ∀ᵐ x ∂volumeOn Ω, |w x| ≤ A := by
    filter_upwards [huRange, ae_mono (Measure.restrict_mono_set volume (sdiff_subset : Ω ⊆ W)) hv₀cap]
      with x hx hy
    have h₁ : |u x - 1| ≤ A - 1 := abs_le.mpr ⟨by linarith only [hx.1, hA],
      sub_le_sub_right hx.2 1⟩
    have he : w x = u x - 1 - v₀ x := by rw [hsum, add_sub_cancel_right]
    rw [he]
    exact (abs_sub _ _).trans (by linarith only [h₁, hy, hL₁])
  have hcol₁ : ∀ᵐ x ∂volumeOn (Ω ∩ O₁), |w x| ≤ b₁ x := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (inter_subset_left : Ω ∩ O₁ ⊆ Ω)) hwcap,
      ae_mono (Measure.restrict_mono_set volume (inter_subset_right.trans hOC)) hcover₁] with x hx hy
    exact hx.trans hy
  have hcol₂ : ∀ᵐ x ∂volumeOn (V ∩ O₂), |v₀ x| ≤ b₂ x := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (inter_subset_left.trans
        (sdiff_subset : V ⊆ W))) hv₀cap,
      ae_mono (Measure.restrict_mono_set volume (inter_subset_right.trans hOD)) hcover₂] with x hx hy
    exact hx.trans hy
  have hGcap : ∀ᵐ x ∂volumeOn G, L ≤ b₂ x :=
    ae_mono (Measure.restrict_mono_set volume (hGO.trans hOD)) hcover₂
  have hbound := ae_abs_add_le_barrier_sum hd hW hWb hH hG hHG hO₁ hO₂ hHO hGO
    w v₀ b₁ b₂ hpos₁ hpos₂ hcol₁ hcol₂ hv₀cap hGcap hκ
    (isBoundedCoercive_restrict ha (sdiff_subset.trans hWB))
    (isBoundedCoercive_restrict ha (sdiff_subset.trans hWB)) hwEq
    (hsuper₁ Ω (hW.sdiff hH.isClosed) sdiff_subset) hvEq
    (hsuper₂ V (hW.sdiff hG.isClosed) sdiff_subset)
  filter_upwards [hbound] with x hx
  rwa [← hsum, hb₁, hb₂] at hx

end IsotropicDrift.Foundations.UnitCore
