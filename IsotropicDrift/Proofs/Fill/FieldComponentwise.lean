/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.FieldPairs
public import IsotropicDrift.Proofs.Fill.FieldMask
public import IsotropicDrift.Proofs.Fill.FieldLocality
import IsotropicDrift.Proofs.Fill.ComponentLocalGeometry
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Proofs.Fill.HierarchySupport

/-!
# Componentwise action of `ℒ` and `ℒ*`

On a component of the union of the dilated balls, the operators of a label set depend only on the
labels of the component and on the input there.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The labels of a component have exactly this component as their union of balls. -/
theorem fillBalls_labelsInside {I : Set (Label d)} {c : ℝ} (hr : ∀ β ∈ I, 0 < β.radius)
    (hc : 0 < c) (x : Vec d) :
    fillBalls (labelsInside I c (connectedComponentIn (fillBalls I c) x)) c =
      connectedComponentIn (fillBalls I c) x := by
  set C := connectedComponentIn (fillBalls I c) x with hC
  apply Subset.antisymm
  · intro y hy
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    exact hβ.2 hyβ
  · intro y hy
    have hyI : y ∈ fillBalls I c := connectedComponentIn_subset _ _ hy
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hyI
    have hpos : 0 < c * (cRad d * β.radius) :=
      mul_pos hc (mul_pos (by unfold cRad; positivity) (hr β hβ))
    exact mem_iUnion₂.mpr ⟨β, ⟨hβ, fillBall_subset_component_of_mem hβ hpos hy hyβ⟩, hyβ⟩

theorem labelsInside_labelsInside (I : Set (Label d)) (c : ℝ) (C : Set (Vec d)) :
    labelsInside (labelsInside I c C) c C = labelsInside I c C := by
  ext β
  exact ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩

/-- The component of the union of the labels of a component is that component. -/
theorem connectedComponentIn_labelsInside {I : Set (Label d)} {c : ℝ} (hr : ∀ β ∈ I, 0 < β.radius)
    (hc : 0 < c) {x : Vec d} (hx : x ∈ fillBalls I c) :
    connectedComponentIn (fillBalls (labelsInside I c (connectedComponentIn (fillBalls I c) x)) c) x =
      connectedComponentIn (fillBalls I c) x := by
  rw [fillBalls_labelsInside hr hc x]
  exact (isPreconnected_connectedComponentIn).connectedComponentIn
    (mem_connectedComponentIn hx)

/-- Transfer of the masked square-integrable identity to both operators. -/
theorem fillPair_mask (hd : 3 ≤ d) {Ω C : Set (Vec d)} (hΩm : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (hC : MeasurableSet C) (hCΩ : C ⊆ Ω) {I₁ I₂ : Set (Label d)}
    (h₁ : ∃ F A, FillFieldPair hd I₁ Ω F A) (h₂ : ∃ F A, FillFieldPair hd I₂ Ω F A)
    (hF : ∀ Y, VecMemLp 2 Ω Y →
      fillForwardForm hd I₁ Y =ᵐ[volumeOn C] fillForwardForm hd I₂ (C.indicator Y))
    (hA : ∀ Y, VecMemLp 2 Ω Y →
      fillReverseForm I₁ Y =ᵐ[volumeOn C] fillReverseForm I₂ (C.indicator Y))
    {Y : Vec d → Vec d} (hY : VecMemLp (conjExp (4 * d)) Ω Y) :
    fillL hd I₁ Ω Y =ᵐ[volumeOn C] fillL hd I₂ Ω (C.indicator Y) ∧
      fillLs hd I₁ Ω Y =ᵐ[volumeOn C] fillLs hd I₂ Ω (C.indicator Y) := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_restrict.mpr hfin
  have : Fact (1 ≤ conjExp (4 * d)) := ⟨one_le_conjExp_four_mul hd⟩
  obtain ⟨F₁, A₁, p₁⟩ := h₁
  obtain ⟨F₂, A₂, p₂⟩ := h₂
  obtain ⟨-, hag₁, ⟨K₁, hK₁, hb₁⟩, hl₁⟩ := fillFieldPair_choice hd hΩm hfin p₁
  obtain ⟨-, hag₂, ⟨K₂, hK₂, hb₂⟩, hl₂⟩ := fillFieldPair_choice hd hΩm hfin p₂
  have hmax {K : ℝ} (hK : K ≤ max K₁ K₂) {a b : ℝ≥0∞}
      (h : a ≤ ENNReal.ofReal K * b) : a ≤ ENNReal.ofReal (max K₁ K₂) * b :=
    h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) _)
  have hKm : 0 ≤ max K₁ K₂ := hK₁.trans (le_max_left _ _)
  have hmask (Z : Vec d → Vec d) (hZ : VecMemLp (conjExp (4 * d)) Ω Z) :
      VecMemLp (conjExp (4 * d)) Ω (C.indicator Z) := fill_vecMemLp_indicator hC hZ
  have h2mask (Z : Vec d → Vec d) (hZ : VecMemLp 2 Ω Z) : VecMemLp 2 Ω (C.indicator Z) :=
    fill_vecMemLp_indicator hC hZ
  refine ⟨?_, ?_⟩
  · refine fill_mask_transfer (conjExp_four_mul_ne_top) (conjExp_four_mul_le_two hd) hC hCΩ
      (fillL hd I₁ Ω) (fillL hd I₂ Ω) hKm
      (fun Y Z hY hZ c => (hl₁ Y Z hY hZ c).1) (fun Y Z hY hZ c => (hl₂ Y Z hY hZ c).1)
      (fun Y hY => ⟨(hb₁ Y hY).1.1, hmax (le_max_left _ _) (hb₁ Y hY).1.2⟩)
      (fun Y hY => ⟨(hb₂ Y hY).1.1, hmax (le_max_right _ _) (hb₂ Y hY).1.2⟩) ?_ hY
    intro Y hY2
    have e₁ := ae_restrict_of_ae_restrict_of_subset hCΩ (hag₁ Y hY2).1
    have e₂ := ae_restrict_of_ae_restrict_of_subset hCΩ (hag₂ _ (h2mask Y hY2)).1
    exact EventuallyEq.trans e₁ (EventuallyEq.trans (hF Y hY2) (EventuallyEq.symm e₂))
  · refine fill_mask_transfer (conjExp_four_mul_ne_top) (conjExp_four_mul_le_two hd) hC hCΩ
      (fillLs hd I₁ Ω) (fillLs hd I₂ Ω) hKm
      (fun Y Z hY hZ c => (hl₁ Y Z hY hZ c).2) (fun Y Z hY hZ c => (hl₂ Y Z hY hZ c).2)
      (fun Y hY => ⟨(hb₁ Y hY).2.1, hmax (le_max_left _ _) (hb₁ Y hY).2.2⟩)
      (fun Y hY => ⟨(hb₂ Y hY).2.1, hmax (le_max_right _ _) (hb₂ Y hY).2.2⟩) ?_ hY
    intro Y hY2
    have e₁ := ae_restrict_of_ae_restrict_of_subset hCΩ (hag₁ Y hY2).2
    have e₂ := ae_restrict_of_ae_restrict_of_subset hCΩ (hag₂ _ (h2mask Y hY2)).2
    exact EventuallyEq.trans e₁ (EventuallyEq.trans (hA Y hY2) (EventuallyEq.symm e₂))

theorem fillIndicator_ae_eq_of_component {C Ω : Set (Vec d)} (hC : MeasurableSet C) {Y Y' : Vec d → Vec d}
    (h : Y =ᵐ[volumeOn C] Y') : C.indicator Y =ᵐ[volumeOn Ω] C.indicator Y' := by
  classical
  have h' := (ae_restrict_iff' hC).mp h
  refine ae_restrict_of_ae ?_
  filter_upwards [h'] with x hx
  by_cases hxC : x ∈ C
  · simp only [indicator_of_mem hxC, hx hxC]
  · simp only [indicator_of_notMem hxC]

/-- The operators `ℒ`, `ℒ*` act componentwise on the components of the union of the `9`-balls. -/
theorem fillField_componentwise (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (Ω : Set (Vec d)), IsOpen Ω → volume Ω ≠ ⊤ → fillBalls (↑I) 9 ⊆ Ω →
        ∀ x ∈ fillBalls (↑I : Set (Label d)) 9, ∀ J : Finset (Label d),
          (↑J : Set (Label d)) = labelsInside (↑I) 9 (connectedComponentIn (fillBalls (↑I) 9) x) →
          ∀ Y Y' : Vec d → Vec d, VecMemLp (conjExp (4 * d)) Ω Y → VecMemLp (conjExp (4 * d)) Ω Y' →
            Y =ᵐ[volumeOn (connectedComponentIn (fillBalls (↑I) 9) x)] Y' →
            fillL hd (↑I) Ω Y =ᵐ[volumeOn (connectedComponentIn (fillBalls (↑I) 9) x)]
              fillL hd (↑J) Ω Y' ∧
            fillLs hd (↑I) Ω Y =ᵐ[volumeOn (connectedComponentIn (fillBalls (↑I) 9) x)]
              fillLs hd (↑J) Ω Y' := by
  obtain ⟨C₀, hC₀, hPair⟩ := hierarchyFillInterior_pair hd
  apply forFillScales_fillSeparation
    (forFillScales_and hPair (hierarchyFillField_componentwise hd))
  intro _ _ _ _ ⟨hP, hL⟩ n H I hH hI Ω hΩ hfin hballs x hx J hJ Y Y' hY hY' hYY
  set C := connectedComponentIn (fillBalls (↑I : Set (Label d)) 9) x with hCdef
  have hr : ∀ β ∈ (↑I : Set (Label d)), 0 < β.radius := fun β h => (hH.1.1 β (hI h)).1
  have hCm : MeasurableSet C := (isOpen_fillBalls _ _).connectedComponentIn.measurableSet
  have hCΩ : C ⊆ Ω := (connectedComponentIn_subset _ _).trans hballs
  have hJb : fillBalls (↑J : Set (Label d)) 9 = C := by
    rw [hJ]; exact fillBalls_labelsInside hr (by norm_num) x
  have hJI : (↑J : Set (Label d)) ⊆ ↑I := by rw [hJ]; exact fun β h => h.1
  have hJH : (↑J : Set (Label d)) ⊆ H := hJI.trans hI
  have hnI : ∀ β ∈ I, β.generation ≤ n := fun β h => (hH.1.1 β (hI h)).2.2
  have hnJ : ∀ β ∈ J, β.generation ≤ n := fun β h => hnI β (Finset.mem_coe.mp (hJI (Finset.mem_coe.mpr h)))
  obtain ⟨L₁, A₁, p₁, _⟩ := hP n H I hH hI Ω hΩ hfin hballs
  obtain ⟨L₂, A₂, p₂, _⟩ := hP n H J hH hJH Ω hΩ hfin (hJb ▸ hCΩ)
  have hCJ : connectedComponentIn (fillBalls (↑J : Set (Label d)) 9) x = C := by
    rw [hJb]
    exact (isPreconnected_connectedComponentIn).connectedComponentIn (mem_connectedComponentIn hx)
  have hxJ : x ∈ fillBalls (↑J : Set (Label d)) 9 := by rw [hJb]; exact mem_connectedComponentIn hx
  have hJJ : (↑J : Set (Label d)) = labelsInside (↑J) 9 (connectedComponentIn (fillBalls (↑J) 9) x) := by
    rw [hCJ]
    calc (↑J : Set (Label d)) = labelsInside (↑I) 9 C := hJ
      _ = labelsInside (labelsInside (↑I) 9 C) 9 C := (labelsInside_labelsInside _ _ _).symm
      _ = labelsInside (↑J) 9 C := by rw [← hJ]
  have hLocI := hL n H I hH hI x J hJ
  have hLocJ := hL n H J hH hJH x J hJJ
  simp only [hCJ] at hLocJ
  have hmeq (Z : Vec d → Vec d) : Z =ᵐ[volumeOn C] C.indicator Z := by
    classical
    filter_upwards [ae_restrict_mem hCm] with y hy
    rw [indicator_of_mem hy]
  have hFI (Z : Vec d → Vec d) (_ : VecMemLp 2 Ω Z) :
      fillForwardForm hd (↑I : Set (Label d)) Z =ᵐ[volumeOn C]
        fillForwardForm hd (↑J : Set (Label d)) (C.indicator Z) := by
    rw [fillForwardForm_coe hd I hnI, fillForwardForm_coe hd J hnJ]
    exact (hLocI Z _ (hmeq Z)).1
  have hAI (Z : Vec d → Vec d) (_ : VecMemLp 2 Ω Z) :
      fillReverseForm (↑I : Set (Label d)) Z =ᵐ[volumeOn C]
        fillReverseForm (↑J : Set (Label d)) (C.indicator Z) := by
    rw [fillReverseForm_coe I hnI, fillReverseForm_coe J hnJ]
    exact (hLocI Z _ (hmeq Z)).2
  have hFJ (Z : Vec d → Vec d) (_ : VecMemLp 2 Ω Z) :
      fillForwardForm hd (↑J : Set (Label d)) Z =ᵐ[volumeOn C]
        fillForwardForm hd (↑J : Set (Label d)) (C.indicator Z) := by
    rw [fillForwardForm_coe hd J hnJ]
    exact (hLocJ Z _ (hmeq Z)).1
  have hAJ (Z : Vec d → Vec d) (_ : VecMemLp 2 Ω Z) :
      fillReverseForm (↑J : Set (Label d)) Z =ᵐ[volumeOn C]
        fillReverseForm (↑J : Set (Label d)) (C.indicator Z) := by
    rw [fillReverseForm_coe J hnJ]
    exact (hLocJ Z _ (hmeq Z)).2
  have hi := fillPair_mask hd hΩ.measurableSet hfin hCm hCΩ ⟨_, _, p₁⟩ ⟨_, _, p₂⟩ hFI hAI hY
  have hj := fillPair_mask hd hΩ.measurableSet hfin hCm hCΩ ⟨_, _, p₂⟩ ⟨_, _, p₂⟩ hFJ hAJ hY'
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_restrict.mpr hfin
  have hM : C.indicator Y =ᵐ[volumeOn Ω] C.indicator Y' := fillIndicator_ae_eq_of_component hCm hYY
  obtain ⟨-, -, ⟨K, hK, hb⟩, hl⟩ := fillFieldPair_choice hd hΩ.measurableSet hfin p₂
  have hmask (Z : Vec d → Vec d) (hZ : VecMemLp (conjExp (4 * d)) Ω Z) :
      VecMemLp (conjExp (4 * d)) Ω (C.indicator Z) := fill_vecMemLp_indicator hCm hZ
  have ht0 : conjExp (4 * d) ≠ 0 := (zero_lt_one.trans_le (one_le_conjExp_four_mul hd)).ne'
  have hc₁ := fill_op_congr (Ω := Ω) ht0 (fillL hd (↑J) Ω) (K := K)
    (fun Y Z hY hZ c => (hl Y Z hY hZ c).1) (fun Y hY => ⟨(hb Y hY).1.1, (hb Y hY).1.2⟩)
    (hmask Y hY) (hmask Y' hY') hM
  have hc₂ := fill_op_congr (Ω := Ω) ht0 (fillLs hd (↑J) Ω) (K := K)
    (fun Y Z hY hZ c => (hl Y Z hY hZ c).2) (fun Y hY => ⟨(hb Y hY).2.1, (hb Y hY).2.2⟩)
    (hmask Y hY) (hmask Y' hY') hM
  refine ⟨EventuallyEq.trans hi.1 (EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hCΩ hc₁)
    (EventuallyEq.symm hj.1)), EventuallyEq.trans hi.2 (EventuallyEq.trans
    (ae_restrict_of_ae_restrict_of_subset hCΩ hc₂) (EventuallyEq.symm hj.2))⟩

end IsotropicDrift.Construction

end
