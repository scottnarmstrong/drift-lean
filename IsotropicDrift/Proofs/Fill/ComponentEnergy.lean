/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ComponentSobolev
public import IsotropicDrift.Proofs.Fill.HierarchyGradient
public import IsotropicDrift.Proofs.Fill.HierarchyLinearity
import PDEFoundation.Measure.VectorForcingZeroExtension
import PDEFoundation.Sobolev.Ch4.Truncation
import Mathlib.Tactic.Positivity

/-!
# Energy off the inner balls on whole and cut components

Zero extension makes the cut fill a scalar iteration on the full
component union. Its forward field map annihilates the portion of the
incoming gradient supported on the inner balls.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fillVecMemLp_indicator {U E : Set (Vec d)} (hE : MeasurableSet E)
    {Y : Vec d → Vec d} (hY : VecMemLp 2 U Y) :
    VecMemLp 2 U (E.indicator Y) := by
  intro i
  have he : (fun x => E.indicator Y x i) = E.indicator (fun x => Y x i) := by
    funext x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, Pi.zero_apply]
  rw [he]
  exact (hY i).indicator hE

private theorem fillVecLpNorm_indicator {U E : Set (Vec d)} (hE : MeasurableSet E)
    (hEU : E ⊆ U) (Y : Vec d → Vec d) :
    vecLpNorm 2 U (E.indicator Y) = vecLpNorm 2 E Y := by
  rw [vecLpNorm, vecLpNorm, vecEuclideanNorm_indicator,
    eLpNorm_indicator_eq_eLpNorm_restrict hE, Measure.restrict_restrict_of_subset hEU]

private theorem fillVecLpNorm_congr {U : Set (Vec d)} {Y Z : Vec d → Vec d}
    (h : Y =ᵐ[volumeOn U] Z) : vecLpNorm 2 U Y = vecLpNorm 2 U Z :=
  eLpNorm_congr_ae (h.mono fun _ hx => congrArg vecEuclideanNorm hx)

/-- The component fill has the (C^{n+1}) energy bound in p.fill(ii)(a).
For an actual cut use its window (U), and for whole components use the
whole space as the window. -/
theorem hierarchyComponentFill_energy (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (U : Set (Vec d)), IsOpen U → Convex ℝ U → U.Nonempty →
          let D := U ∩ fillBalls (↑I) 3.6
          ∀ w : H1Function D, FillIIInput (↑I) D w →
            ∃ v : H1Function D, v.toFun = hierarchyComponentFill I n D w ∧
              vecLpNorm 2 D v.grad ≤ ENNReal.ofReal (C ^ (n + 1)) *
                vecLpNorm 2 (D \ fillBalls (↑I) 3.20) w.grad := by
  let Q := (358 : ℝ) ^ d
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨C, hC, hNorm⟩ := hierarchyFillL2_norm hd
    (p₁ := 3.30) (p₂ := 3.46) (p₃ := 3.50) (p₄ := 3.58)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hQ
  have hLinear := hierarchyFillL2_linearity hd
    (p₁ := 3.30) (p₂ := 3.46) (p₃ := 3.50) (p₄ := 3.58)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hQ
  have hGradient := hierarchyScalarFillThrough_gradient hd
    (p₁ := 3.30) (p₂ := 3.46) (p₃ := 3.50) (p₄ := 3.58)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hQ
  have hSupport := hierarchyFillL2_support hd
    (p₀ := 3.20) (p₁ := 3.30) (p₂ := 3.46) (p₃ := 3.50) (p₄ := 3.58)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation
    (forFillScales_and (forFillScales_and hNorm hLinear)
      (forFillScales_and hGradient
        (forFillScales_and hSupport (hierarchyComponentFillThrough_eq_zero_outside hd))))
  intro _ _ _ _ ⟨⟨hN, hL⟩, hG, hS, hZero⟩ n H I hH hI U hU hconv hne
  dsimp only
  let V := fillBalls (↑I : Set (Label d)) 3.6
  let D := U ∩ V
  let E := fillBalls (↑I : Set (Label d)) 3.20
  let anchor := componentFillAnchor U D
  let L := hierarchyFillL2 (by omega : 2 ≤ d) I (p₁ := 3.30) (p₄ := 3.58)
    (by norm_num) (by norm_num) 3.46 3.50 n anchor
  intro w hExt
  have hV := isOpen_fillBalls (↑I : Set (Label d)) 3.6
  have hD : IsOpen D := hU.inter hV
  have hE : IsOpen E := isOpen_fillBalls (↑I : Set (Label d)) 3.20
  have hVfin := volume_fillBalls_ne_top I.finite_toSet 3.6
  have hDV : D ⊆ V := inter_subset_right
  have hr (β : Label d) (hβ : β ∈ I) : 0 < β.radius := (hH.1.1 β (hI hβ)).1
  have hballs : fillBalls (↑I : Set (Label d)) 3.58 ⊆ V :=
    fillBalls_mono_radius (fun β hβ => (hr β hβ).le) (by norm_num)
  have hA (β : Label d) (hβ : β ∈ I) (Z : Set (Vec d)) (hZ : anchor β = some Z) :=
    componentFillAnchor_spec I.finite_toSet hU hconv hne hβ (hr β hβ) hZ
  have hA' (β : Label d) (hβ : β ∈ I) (Z : Set (Vec d)) (hZ : anchor β = some Z) :
      let A := eAnnulus β.center (3.30 * (cRad d * β.radius)) (3.58 * (cRad d * β.radius))
      Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ∞ ∧ volume A ≤ ENNReal.ofReal Q * volume Z :=
    ⟨(hA β hβ Z hZ).1, (hA β hβ Z hZ).2.1, (hA β hβ Z hZ).2.2.1, (hA β hβ Z hZ).2.2.2.1⟩
  obtain ⟨u, hu⟩ := FillIIInput.exists_exact_extension w hExt
  have hMean : annularFillMean 3.30 3.58 anchor = componentFillMean D := by
    classical
    funext β f
    by_cases h : closedEBall β.center (3.50 * (cRad d * β.radius)) ⊆ D
    · simp only [annularFillMean, anchor, componentFillAnchor, componentFillMean, h, ite_true]
    · simp only [annularFillMean, anchor, componentFillAnchor, componentFillMean, h, ite_false]
  have hΦ (j : ℕ) : hierarchyScalarFillThrough I 3.30 3.46 3.50 3.58 anchor j u =
      hierarchyComponentFillThrough I j D w := by
    rw [hierarchyScalarFillThrough, hMean, hu]
    rfl
  have hVan (j : ℕ) (β : Label d) (hβ : β ∈ I) (Z : Set (Vec d)) (hZ : anchor β = some Z) :
      ∀ᵐ x ∂volumeOn Z, hierarchyScalarFillThrough I 3.30 3.46 3.50 3.58 anchor j u x = 0 := by
    rw [hΦ]
    have hZU : Z ⊆ Uᶜ := fun _ hx hy => Set.disjoint_left.mp (hA β hβ Z hZ).2.2.2.2 hx hy
    apply ae_restrict_of_ae_restrict_of_subset hZU
    exact ae_restrict_of_forall_mem hU.measurableSet.compl fun x hx =>
      hZero n H I hH hI D w j x (fun hm => hx hm.1)
  obtain ⟨v, hv, hvGrad⟩ := hG n H I hH hI V hV hVfin hballs anchor hA' u
    (fun j β hβ _ Z hz => hVan j β hβ Z hz)
  have hv' : v.toFun = hierarchyComponentFill I n D w := hv.trans (hΦ (n + 1))
  let Y := u.grad
  let Yout := Eᶜ.indicator Y
  let Yin := E.indicator Y
  have hYout : VecMemLp 2 V Yout := fillVecMemLp_indicator hE.measurableSet.compl u.gradMemL2
  have hYin : VecMemLp 2 V Yin := fillVecMemLp_indicator hE.measurableSet u.gradMemL2
  have he : Yout + (1 : ℝ) • Yin = Y := by
    funext x
    by_cases hx : x ∈ E
    · simp only [Yout, Yin, Pi.add_apply, one_smul, indicator_of_mem hx,
        indicator_of_notMem (show x ∉ Eᶜ from fun h => h hx), zero_add]
    · simp only [Yout, Yin, Pi.add_apply, one_smul, indicator_of_mem
        (show x ∈ Eᶜ from hx), indicator_of_notMem hx, add_zero]
  have hKill : L Yin =ᵐ[volumeOn V] 0 := by
    have h := hS n H I hH hI V hballs anchor (fun β hβ Z hz => (hA' β hβ Z hz).1) Yin
    exact h.2.2 (Eventually.of_forall fun x hx => indicator_of_notMem hx Y)
  have hField : L Y =ᵐ[volumeOn V] L Yout := by
    have h := (hL n H I hH hI V hballs anchor hA').2 Yout Yin hYout hYin 1
    rw [he] at h
    filter_upwards [h, hKill] with x hx hy
    change L Y x = L Yout x + (1 : ℝ) • L Yin x at hx
    change L Yin x = (0 : Vec d) at hy
    simpa only [one_smul, hy, add_zero] using hx
  have huOut : ∀ᵐ x ∂volumeOn V, x ∉ D → Y x = 0 := by
    filter_upwards [grad_ae_zero_on_level_set hV hVfin u 0] with x hx hD'
    apply hx
    rw [hu, indicator_of_notMem hD']
  have heOut : Yout =ᵐ[volumeOn V] (D \ E).indicator Y := by
    filter_upwards [huOut] with x hx
    change Eᶜ.indicator Y x = (D \ E).indicator Y x
    by_cases hE' : x ∈ E
    · rw [indicator_of_notMem (show x ∉ Eᶜ from fun h => h hE'),
        indicator_of_notMem (show x ∉ D \ E from fun h => h.2 hE')]
    · rw [indicator_of_mem (show x ∈ Eᶜ from hE')]
      by_cases hD' : x ∈ D
      · rw [indicator_of_mem (show x ∈ D \ E from ⟨hD', hE'⟩)]
      · rw [indicator_of_notMem (show x ∉ D \ E from fun h => hD' h.1), hx hD']
  let ud := u.restrict hD hDV
  have hEq : ud.toFun =ᵐ[volumeOn D] w.toFun := by
    apply ae_restrict_of_forall_mem hD.measurableSet
    intro x hx
    change u.toFun x = w x
    rw [hu, indicator_of_mem hx]
  have hEqGrad := fillGrad_ae_eq_of_toFun_ae_eq hD ud w hEq
  have hnormY : vecLpNorm 2 V Yout = vecLpNorm 2 (D \ E) w.grad := by
    rw [fillVecLpNorm_congr heOut, fillVecLpNorm_indicator (hD.measurableSet.diff hE.measurableSet)
      (sdiff_subset.trans hDV)]
    exact fillVecLpNorm_congr (ae_restrict_of_ae_restrict_of_subset sdiff_subset hEqGrad)
  refine ⟨v.restrict hD hDV, hv', ?_⟩
  change vecLpNorm 2 D v.grad ≤ ENNReal.ofReal (C ^ (n + 1)) * _
  calc
    _ ≤ vecLpNorm 2 V v.grad := eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hDV)
    _ = vecLpNorm 2 V (L Yout) := by rw [hvGrad]; exact fillVecLpNorm_congr hField
    _ ≤ ENNReal.ofReal (C ^ (n + 1)) * vecLpNorm 2 V Yout :=
      (hN n H I hH hI V hballs anchor hA' Yout hYout).2
    _ = _ := by rw [hnormY]

end IsotropicDrift.Construction

end
