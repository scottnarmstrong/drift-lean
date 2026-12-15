/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ComponentGeometry
public import IsotropicDrift.Proofs.Fill.WindowTrace
import IsotropicDrift.Proofs.Fill.HierarchySupport
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.H1.ZeroExtension
import Mathlib.Tactic.Positivity

/-!
# Sobolev correction on whole and cut components

The scalar iteration is performed on the full component union. Its
correction has compact support there and is zero outside the data
window, so its restriction to the data domain has zero trace.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The Sobolev zero extension can be represented by the literal indicator
required as input to the scalar iteration. -/
theorem FillIIInput.exists_exact_extension {I : Set (Label d)} {D : Set (Vec d)}
    (w : H1Function D) (hExt : FillIIInput I D w) :
    ∃ u : H1Function (fillBalls I 3.6), u.toFun = D.indicator w := by
  have he : ∃ u : H1Function (fillBalls I 3.6), u.toFun =ᵐ[volumeOn (fillBalls I 3.6)] D.indicator w := by
    rcases hExt with hD | hExt
    · subst D
      exact ⟨w, ae_restrict_of_forall_mem (isOpen_fillBalls I 3.6).measurableSet
          (fun x hx => (indicator_of_mem hx _).symm)⟩
    · exact hExt
  obtain ⟨u, hu⟩ := he
  exact ⟨⟨D.indicator w, u.grad, MemLp.ae_eq hu u.memL2, u.gradMemL2,
    Foundations.SobolevAdapt.hasWeakGradientOn_congr_ae u.hasWeakGradient hu EventuallyEq.rfl⟩, rfl⟩

/-- Weak gradients agree on an open set for two Sobolev representatives
equal there almost everywhere. -/
theorem fillGrad_ae_eq_of_toFun_ae_eq {D : Set (Vec d)} (hD : IsOpen D) (u v : H1Function D)
    (he : u.toFun =ᵐ[volumeOn D] v.toFun) : u.grad =ᵐ[volumeOn D] v.grad := by
  have hweak := Foundations.SobolevAdapt.hasWeakGradientOn_congr_ae u.hasWeakGradient he EventuallyEq.rfl
  have h (i : Fin d) : (fun x => u.grad x i) =ᵐ[volumeOn D] fun x => v.grad x i :=
    (hweak i).ae_eq hD
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((u.gradMemL2 i).locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((v.gradMemL2 i).locallyIntegrable (by norm_num)))
      (v.hasWeakGradient i)
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact funext hx

private theorem closedFillUnion_isCompact (I : Finset (Label d)) (hRad : ∀ β ∈ I, 0 < β.radius) :
    IsCompact (⋃ β ∈ I, closedEBall β.center (3.50 * (cRad d * β.radius))) := by
  apply I.isCompact_biUnion
  intro β hβ
  have hr := hRad β hβ
  have hR : 0 ≤ 3.50 * (cRad d * β.radius) := by unfold cRad; positivity
  have he : closedEBall β.center (3.50 * (cRad d * β.radius)) =
      euclideanClosedBall β.center (3.50 * (cRad d * β.radius)) := by
    ext x
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR).symm
  rw [he]
  exact isCompact_euclideanClosedBall β.center hR

/-- The component map has a supported zero-trace correction and is
constant on the radius-(3.30) balls in both cases. For whole components
take the ambient window to be the whole space. -/
theorem hierarchyComponentFill_sobolev (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (U : Set (Vec d)), IsOpen U → Convex ℝ U → U.Nonempty →
        let D := U ∩ fillBalls (↑I) 3.6
        let Φ := hierarchyComponentFill I n D
        ∀ w : H1Function D, FillIIInput (↑I) D w →
          ∃ v : H1Function D, v.toFun = Φ w ∧
            IsW10pIn 2 D (fun x => Φ w x - w x) (fun x => v.grad x - w.grad x) ∧
            (∀ x ∈ D, x ∉ fillBalls (↑I) 3.50 → Φ w x = w x) ∧
            ∀ β ∈ I, ∃ c : ℝ, ∀ x ∈ eBall β.center (3.30 * (cRad d * β.radius)),
              (D.indicator (Φ w)) x = c := by
  apply forFillScales_fillSeparation
    (forFillScales_and (hierarchyScalarThrough_sobolev hd)
      (hierarchyComponentFill_eq_zero_outside hd))
  intro _ _ _ _ ⟨hSob, hZero⟩ n H I hH hI U hU hconv hne
  dsimp only
  let V := fillBalls (↑I : Set (Label d)) 3.6
  let D := U ∩ V
  let Φ := hierarchyComponentFill I n D
  intro w hw
  obtain ⟨c, hc⟩ := hne
  have hV := isOpen_fillBalls (↑I : Set (Label d)) 3.6
  have hD : IsOpen D := hU.inter hV
  have hVfin := volume_fillBalls_ne_top I.finite_toSet 3.6
  have hr (β : Label d) (hβ : β ∈ I) : 0 < β.radius := (hH.1.1 β (hI hβ)).1
  have hball : fillBalls (↑I : Set (Label d)) 3.58 ⊆ V :=
    fillBalls_mono_radius (fun β hβ => (hr β hβ).le) (by norm_num)
  obtain ⟨u, hu⟩ := hw.exists_exact_extension w
  obtain ⟨v, hv, _, hoff, hplat⟩ := hSob n H I hH hI 3.30 3.46 3.50 3.58
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    V hV hVfin hball (componentFillMean D) u
  have hv' : v.toFun = Φ w := by
    rw [hv, hu]
    rfl
  have hΦzero (x : Vec d) (hx : x ∉ D) : Φ w x = 0 := hZero n H I hH hI D w x hx
  let K := ⋃ β ∈ I, closedEBall β.center (3.50 * (cRad d * β.radius))
  have hK : IsCompact K := closedFillUnion_isCompact I hr
  have hKV : K ⊆ V := iUnion₂_subset fun β hβ => closedFillBall_subset_componentUnion hβ (hr β hβ)
  let f := v - u
  have hfk : ∀ x ∉ K, f x = 0 := by
    intro x hx
    have hz : x ∉ fillBalls (↑I : Set (Label d)) 3.50 := by
      intro hm
      obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hm
      exact hx (mem_iUnion₂.mpr ⟨β, hβ,
        (show vecEuclideanNorm (x - β.center) < 3.50 * (cRad d * β.radius) from hb).le⟩)
    change v x - u x = 0
    exact sub_eq_zero.mpr (hoff x hz)
  let f₀ := toH10OfCompact hV f hKV hK (fun x _ => hfk x)
  let F := f₀.zeroExtendToH1 isOpen_univ hV (subset_univ _)
  have hFval (x : Vec d) : F x = V.indicator f.toFun x := rfl
  have hFgrad (x : Vec d) : F.grad x = V.indicator f.grad x := rfl
  have hFs : tsupport F.toFun ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    apply hx
    rw [hFval]
    by_cases hxV : x ∈ V
    · rw [indicator_of_mem hxV]
      exact hfk x hxK
    · exact indicator_of_notMem hxV _
  have hFU : tsupport F.toFun ⊆ closure U := by
    apply closure_mono
    intro x hx
    by_contra hxU
    apply hx
    have hxD : x ∉ D := fun hm => hxU hm.1
    have hz : f x = 0 := by
      change v.toFun x - u.toFun x = 0
      rw [hv', hu, indicator_of_notMem hxD, hΦzero x hxD, sub_self]
    rw [hFval]
    by_cases hxV : x ∈ V
    · rw [indicator_of_mem hxV]
      exact hz
    · exact indicator_of_notMem hxV _
  obtain ⟨g, hg, hgVal, hgGrad⟩ := cutWindow_zeroTrace hU hV hconv hc F
    (hK.of_isClosed_subset isClosed_closure hFs) (fun x hx => ⟨hFU hx, hKV (hFs hx)⟩)
  let vd := v.restrict hD inter_subset_right
  let ud := u.restrict hD inter_subset_right
  have hEq : ud.toFun =ᵐ[volumeOn D] w.toFun := by
    apply ae_restrict_of_forall_mem hD.measurableSet
    intro x hx
    change u.toFun x = w x
    rw [hu, indicator_of_mem hx]
  have hgU := fillGrad_ae_eq_of_toFun_ae_eq hD ud w hEq
  refine ⟨vd, hv', ⟨g, hg, ?_, ?_⟩, ?_, ?_⟩
  · refine hgVal.trans ?_
    apply ae_restrict_of_forall_mem hD.measurableSet
    intro x hx
    rw [hFval, indicator_of_mem hx.2]
    change v.toFun x - u.toFun x = _
    rw [hv', hu, indicator_of_mem hx]
  · refine hgGrad.trans ?_
    filter_upwards [ae_restrict_mem hD.measurableSet, hgU] with x hx hgrad
    rw [hFgrad, indicator_of_mem hx.2]
    change v.grad x - u.grad x = v.grad x - w.grad x
    exact congrArg (fun z => v.grad x - z) hgrad
  · intro x hx hx'
    change Φ w x = w x
    rw [← hv', hoff x hx', hu, indicator_of_mem hx]
  · intro β hβ
    obtain ⟨k, hk⟩ := hplat β hβ
    refine ⟨k, fun x hx => ?_⟩
    have he : (D.indicator (Φ w)) x = Φ w x := by
      by_cases hx' : x ∈ D
      · exact indicator_of_mem hx' _
      · rw [indicator_of_notMem hx']
        exact (hΦzero x hx').symm
    rw [he, ← hv']
    exact hk x hx

end IsotropicDrift.Construction

end
