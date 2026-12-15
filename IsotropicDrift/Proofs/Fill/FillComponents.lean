/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ComponentFill
public import IsotropicDrift.Proofs.Fill.ScalarOperators
public import IsotropicDrift.Proofs.Fill.ScalarLocality
public import IsotropicDrift.Proofs.Fill.ScalarCovariance
public import IsotropicDrift.Construction.KitFill
import IsotropicDrift.Proofs.Fill.HierarchySupport

/-!
# p.fill(ii) for the component scalar fill

The component fill `fillPhiD` satisfies every clause of `FillIISpec`, with a constant depending
only on the dimension, beyond the threshold scales.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fillII_window_cases {I : Set (Label d)} {D : Set (Vec d)}
    (hD : D = fillBalls I 3.6 ∨ ∃ U : Set (Vec d), IsFillWindow U ∧ D = U ∩ fillBalls I 3.6) :
    ∃ U : Set (Vec d), IsOpen U ∧ Convex ℝ U ∧ U.Nonempty ∧ D = U ∩ fillBalls I 3.6 := by
  rcases hD with h | ⟨U, hU, h⟩
  · exact ⟨univ, isOpen_univ, convex_univ, univ_nonempty, by rw [univ_inter]; exact h⟩
  · exact ⟨U, hU.1, hU.convex_nonempty.1, hU.convex_nonempty.2, h⟩

/-- The fourth clause of `FillIISpec` for the gradient `DΦ`, with the square-integrability of the
filled value and of `DΦ` (Section 8). -/
@[expose] def FillIIBundle (C : ℝ) (n : ℕ) (I : Set (Label d)) (D : Set (Vec d))
    (w : H1Function D) (DΦ : Vec d → Vec d) : Prop :=
  (HasWeakGradientOn D (fillPhiD I D w) DΦ ∧
    IsW10pIn 2 D (fun x => fillPhiD I D w x - w x) (fun x => DΦ x - w.grad x) ∧
    (∀ x ∈ D, x ∉ closure (fillBalls I 3.50) → fillPhiD I D w x = w x) ∧
    vecLpNorm 2 D DΦ ≤ ENNReal.ofReal (C ^ (n + 1)) * vecLpNorm 2 (D \ fillBalls I 3.20) w.grad ∧
    (∀ β ∈ I, ∃ c : ℝ, ∀ᵐ x ∂volume, x ∈ eBall β.center (3.20 * (cRad d * β.radius)) →
      D.indicator (fillPhiD I D w) x = c) ∧
    (∀ w' : H1Function D, w =ᵐ[volume.restrict (D \ fillBalls I 3.20)] w' →
      fillPhiD I D w =ᵐ[volume.restrict D] fillPhiD I D w') ∧
    (D = fillBalls I 3.6 → 0 < volume (D \ fillBalls I 3.20) →
      (∀ m M : ℝ, (∀ᵐ x ∂volume.restrict (D \ fillBalls I 3.20), m ≤ w x ∧ w x ≤ M) →
        ∀ᵐ x ∂volume.restrict D, m ≤ fillPhiD I D w x ∧ fillPhiD I D w x ≤ M) ∧
      vecLpNorm ⊤ D DΦ ≤ ENNReal.ofReal C * vecLpNorm ⊤ D w.grad) ∧
    (D ≠ fillBalls I 3.6 →
      eLpNorm (fillPhiD I D w) ⊤ (volume.restrict D) ≤ eLpNorm w ⊤ (volume.restrict D))) ∧
  MemLp (fillPhiD I D w) 2 (volume.restrict D) ∧ VecMemLp 2 D DΦ

/-- The component fill satisfies the clauses of `FillIISpec` beyond the threshold scales. -/
theorem fillII_hierarchy (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun K α S =>
      ∀ (X : ExtraConstants d) (η Λ : ℝ) (κ : KitConstants d), C ≤ κ.C →
        FillIISpec κ ⟨K, X, α, S, η, Λ⟩ fillPhiD := by
  obtain ⟨C, hC, hEst⟩ := hierarchyComponentFill_estimates hd
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation
    (forFillScales_and hEst (hierarchyComponentFill_componentwise hd))
  intro K α S _ ⟨hE, hW⟩ X η Λ κ hκ
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hmainall : ∀ (n : ℕ) (I : Set (Label d)) (D : Set (Vec d)),
      FillHypII ⟨K, X, α, S, η, Λ⟩ n I D →
      ∀ w : H1Function D, FillIIInput I D w → ∃ DΦ, FillIIBundle κ.C n I D w DΦ := by
    intro n I D ⟨H, hH, hIH, hIfin, hcomp, _, hD⟩ w hw
    obtain ⟨F, rfl⟩ : ∃ F : Finset (Label d), (↑F : Set (Label d)) = I :=
      ⟨hIfin.toFinset, by simp⟩
    have hn : ∀ β ∈ F, β.generation ≤ n := fun β h => (hH.1.1 β (hIH h)).2.2
    obtain ⟨U, hU, hUc, hUne, rfl⟩ := fillII_window_cases hD
    obtain ⟨hlin, hmain⟩ := hE n H F hH hIH U hU hUc hUne
    obtain ⟨v, hv, hTr, hOff, hA, hConst, hDep, hCc, hDd⟩ := hmain w hw
    have hpow : ENNReal.ofReal (C ^ (n + 1)) ≤ ENNReal.ofReal (κ.C ^ (n + 1)) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hC0 hκ _)
    refine ⟨v.grad, ?_⟩
    unfold FillIIBundle
    simp only [fillPhiD_eq_stage F _ hn]
    refine ⟨⟨?_, hTr, hOff, hA.trans (mul_le_mul_left hpow _), ?_, hDep, ?_, hDd⟩, ?_, v.gradMemL2⟩
    · rw [← hv]
      exact v.hasWeakGradient
    · intro β hβ
      obtain ⟨c, hc⟩ := hConst β hβ
      exact ⟨c, Eventually.of_forall hc⟩
    · intro hWhole hpos
      obtain ⟨hr, hn'⟩ := hCc hWhole hpos
      exact ⟨hr, hn'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hκ) _)⟩
    · rw [← hv]
      exact v.memL2
  intro _ n I D hyp
  obtain ⟨H, hH, hIH, hIfin, hcomp, _, hD⟩ := hyp
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Label d), (↑F : Set (Label d)) = I :=
    ⟨hIfin.toFinset, by simp⟩
  have hn : ∀ β ∈ F, β.generation ≤ n := fun β h => (hH.1.1 β (hIH h)).2.2
  obtain ⟨U, hU, hUc, hUne, rfl⟩ := fillII_window_cases hD
  obtain ⟨hlin, hmain⟩ := hE n H F hH hIH U hU hUc hUne
  have hDo : IsOpen (U ∩ fillBalls (↑F : Set (Label d)) 3.6) := hU.inter (isOpen_fillBalls _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w w' c
    simp only [fillPhiD_eq_stage F _ hn]
    exact hlin w w' c
  · intro O hO z w
    have himg : Label.act O z '' (↑F : Set (Label d)) =
        ↑(F.map (fillLabelEmbedding hO z)) := by
      rw [Finset.coe_map]
      rfl
    rw [himg, fillPhiD_eq_stage (F.map (fillLabelEmbedding hO z)) _ (n := n) (by
      intro β hβ
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hβ
      exact hn γ hγ), fillPhiD_eq_stage F _ hn]
    exact EventuallyEq.of_eq (hierarchyComponentFill_act hO z F n _ w.toFun)
  · intro x hx C w w' _ _ hww
    classical
    have hJ : (↑(F.filter fun β => eBall β.center (3.6 * (cRad d * β.radius)) ⊆ C) :
        Set (Label d)) = labelsInside (↑F : Set (Label d)) 3.6 C := by
      rw [Finset.coe_filter]
      rfl
    rw [← hJ, fillPhiD_eq_stage F _ hn, fillPhiD_eq_stage _ _ (n := n) (fun β hβ => hn β (Finset.mem_filter.mp hβ).1)]
    exact hW n H F hH hIH x _ hJ _ hDo.measurableSet w.toFun w'.toFun hww
  · intro w hw
    obtain ⟨DΦ, h⟩ := hmainall n _ _ ⟨H, hH, hIH, hIfin, hcomp, ‹_›, hD⟩ w hw
    exact ⟨DΦ, h.2.1, h.2.2, h.1⟩

end IsotropicDrift.Construction

end
