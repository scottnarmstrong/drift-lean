/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ComponentSobolev
public import IsotropicDrift.Proofs.Fill.ComponentDependence
import IsotropicDrift.Proofs.Fill.ComponentEnergy
import IsotropicDrift.Proofs.Fill.ComponentGradient
import IsotropicDrift.Proofs.Fill.ComponentRange
import IsotropicDrift.Proofs.Fill.ComponentSup
import IsotropicDrift.Proofs.Fill.HierarchySupport

/-!
# Component fills on explicit hierarchy data

This combines the Sobolev support, energy, off-hole dependence, range
and essential supremum estimates for the scalar representative.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The Sobolev and estimate clauses of p.fill(ii), simultaneously for
whole components and their intersections with an open convex window.
Taking the window to be the whole space gives the first case. -/
theorem hierarchyComponentFill_estimates (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (U : Set (Vec d)), IsOpen U → Convex ℝ U → U.Nonempty →
        let V := fillBalls (↑I) 3.6
        let D := U ∩ V
        let E := fillBalls (↑I) 3.20
        let Φ := hierarchyComponentFill I n D
        (∀ (w w' : H1Function D) (c : ℝ),
          Φ (fun x => w x + c * w' x) =ᵐ[volumeOn D] fun x => Φ w x + c * Φ w' x) ∧
        ∀ w : H1Function D, FillIIInput (↑I) D w →
          ∃ v : H1Function D, v.toFun = Φ w ∧
            IsW10pIn 2 D (fun x => Φ w x - w x) (fun x => v.grad x - w.grad x) ∧
            (∀ x ∈ D, x ∉ closure (fillBalls (↑I) 3.50) → Φ w x = w x) ∧
            vecLpNorm 2 D v.grad ≤ ENNReal.ofReal (C ^ (n + 1)) * vecLpNorm 2 (D \ E) w.grad ∧
            (∀ β ∈ I, ∃ c : ℝ, ∀ x ∈ eBall β.center (3.20 * (cRad d * β.radius)), D.indicator (Φ w) x = c) ∧
            (∀ w' : H1Function D, w.toFun =ᵐ[volumeOn (D \ E)] w'.toFun → Φ w =ᵐ[volumeOn D] Φ w') ∧
            (D = V → 0 < volume (D \ E) →
              (∀ m M : ℝ, (∀ᵐ x ∂volumeOn (D \ E), w x ∈ Icc m M) →
                ∀ᵐ x ∂volumeOn D, Φ w x ∈ Icc m M) ∧
              vecLpNorm ⊤ D v.grad ≤ ENNReal.ofReal C * vecLpNorm ⊤ D w.grad) ∧
            (D ≠ V → eLpNorm (Φ w) ⊤ (volumeOn D) ≤ eLpNorm w.toFun ⊤ (volumeOn D)) := by
  obtain ⟨C₂, hC₂, hEnergy⟩ := hierarchyComponentFill_energy hd
  obtain ⟨Ctop, hCtop, hGrad⟩ := hierarchyComponentFill_gradient_top hd
  let C := max C₂ Ctop
  have hC : 1 ≤ C := hC₂.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation
    (forFillScales_and (forFillScales_and hEnergy hGrad)
      (forFillScales_and (hierarchyComponentFill_sobolev hd)
        (forFillScales_and (hierarchyComponentFill_dependence hd)
          (forFillScales_and (hierarchyComponentFill_range hd) (hierarchyComponentFill_sup hd)))))
  intro _ _ _ _ ⟨⟨h₂, hTop⟩, hs, hdep, hRange, hSup⟩ n H I hH hI U hU hUc hUne V D E Φ
  have hV := isOpen_fillBalls (↑I : Set (Label d)) 3.6
  have hD : IsOpen D := hU.inter hV
  have hDV : D ⊆ V := inter_subset_right
  obtain ⟨hlin, hDep⟩ := hdep n H I hH hI D hD.measurableSet hDV
  refine ⟨?_, ?_⟩
  · intro w w' c
    exact ae_restrict_of_ae_restrict_of_subset hDV (hlin w w' c w.memL2 w'.memL2)
  · intro w hw
    obtain ⟨v, hv, hTrace, hOff, hConst⟩ := hs n H I hH hI U hU hUc hUne w hw
    obtain ⟨z, hz, hz₂⟩ := h₂ n H I hH hI U hU hUc hUne w hw
    have hEq := fillGrad_ae_eq_of_toFun_ae_eq hD v z (Eventually.of_forall fun x => congrFun (hv.trans hz.symm) x)
    have e₂ : vecLpNorm 2 D v.grad = vecLpNorm 2 D z.grad :=
      eLpNorm_congr_ae (hEq.mono fun _ hx => congrArg vecEuclideanNorm hx)
    refine ⟨v, hv, hTrace, fun x hx he => hOff x hx (fun hy => he (subset_closure hy)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [e₂]
      exact hz₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (zero_le_one.trans hC₂) (le_max_left C₂ Ctop) _)) _)
    · intro β hβ
      obtain ⟨c, hc⟩ := hConst β hβ
      have ha : 0 < cRad d * β.radius :=
        mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hβ)).1
      exact ⟨c, fun x hx => hc x ((show vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius) from hx).trans
        (mul_lt_mul_of_pos_right (by norm_num) ha))⟩
    · exact fun w' he => ae_restrict_of_ae_restrict_of_subset hDV (hDep w w' w.memL2 w'.memL2 he)
    · intro hWhole hExt
      change D = fillBalls (↑I : Set (Label d)) 3.6 at hWhole
      have hNow (D' : Set (Vec d)) (he : D' = fillBalls (↑I : Set (Label d)) 3.6)
          (w' v' : H1Function D') (hv' : v'.toFun = hierarchyComponentFill I n D' w')
          (hExt' : 0 < volume (D' \ E)) :
          (∀ m M : ℝ, (∀ᵐ x ∂volumeOn (D' \ E), w' x ∈ Icc m M) →
            ∀ᵐ x ∂volumeOn D', hierarchyComponentFill I n D' w' x ∈ Icc m M) ∧
          vecLpNorm ⊤ D' v'.grad ≤ ENNReal.ofReal C * vecLpNorm ⊤ D' w'.grad := by
        subst D'
        refine ⟨hRange n H I hH hI hExt' w' w'.memL2, ?_⟩
        exact (hTop n H I hH hI w' v' hv').trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right C₂ Ctop)) _)
      exact hNow D hWhole w v hv hExt
    · exact fun _ => hSup n H I hH hI D hD.measurableSet hDV w

end IsotropicDrift.Construction

end
