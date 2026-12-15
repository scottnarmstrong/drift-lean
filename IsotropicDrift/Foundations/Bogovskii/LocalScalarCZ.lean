/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.ScalarCZRaw
public import PDEFoundation.PDE.AffineChange
import PDEFoundation.PDE.DGNM.Scaling
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# Translated and dilated scalar-coefficient interior estimate

The gradient amplitude is preserved by the rescaling.
The three raw norms acquire only their exact volume factors.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Pull a weak equation back to a unit ball with gradient amplitude
preserved, at arbitrary centre and positive radius. -/
theorem exists_unitBall_pullback_solution {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    {a : CoeffField d} {u : H1Function U} {F : Vec d → Vec d}
    (hsol : IsWeakDivergenceFormSolutionOn a U u 0 F)
    (c : Vec d) {r : ℝ} (hr : 0 < r) (hSub : euclideanBall c r ⊆ U) :
    ∃ v : H1Function (euclideanBall (0 : Vec d) 1),
      (∀ y, v.grad y = u.grad (r • y + c)) ∧
      IsWeakDivergenceFormSolutionOn (fun y => a (r • y + c))
        (euclideanBall (0 : Vec d) 1) v 0 (fun y => F (r • y + c)) := by
  have hs := (hsol.translate (-c)).dilate_of_pos (inv_pos.mpr hr)
  have hT : IsOpen (translateSet (-c) U) := by
    have he : translateSet (-c) U = Set.image (Homeomorph.addRight (-c)) U := by
      ext x
      exact ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, he.symm⟩, fun ⟨y, hy, he⟩ => ⟨y, hy, he.symm⟩⟩
    rw [he]
    exact (Homeomorph.addRight (-c)).isOpenMap _ hU
  have hV := hT.smul₀ (inv_ne_zero hr.ne')
  let e := DGNM.unitBall_subset_dilate c hr hSub
  let v := ((u.translate (-c)).dilate (inv_pos.mpr hr)).restrict (isOpen_euclideanBall _ _) e
  have hs' := hs.restrict hV (isOpen_euclideanBall _ _) e
  refine ⟨v, ?_, ?_⟩
  · intro y
    simp only [v, H1Function.restrict_grad, H1Function.dilate_grad, H1Function.translate_grad,
      inv_inv, sub_neg_eq_add]
  · change IsWeakDivergenceFormSolutionOn (fun y => a (r • y + c))
      (euclideanBall (0 : Vec d) 1) v (fun _ => 0) (fun y => F (r • y + c))
    simpa only [v, inv_inv, sub_neg_eq_add, Pi.zero_apply, mul_zero] using hs'

/-- The fixed-radius raw interior estimate on a ball contained in
the weak-solution domain, with dimension and exponent constants. -/
theorem exists_scalarCZ_local {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 2 ≤ q) :
    let p := ENNReal.ofReal q
    ∃ η : ℝ, 0 < η ∧ ∀ (r : ℝ), 0 < r → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {U : Set (Vec d)}, IsOpen U →
      ∀ (k : Vec d → ℝ), AEMeasurable k (volumeOn U) → (∀ x ∈ U, 1 ≤ k x ∧ k x ≤ 1 + η) →
      ∀ (u : H1Function U) (F : Vec d → Vec d),
        AEMeasurable F (volumeOn U) →
        MemLp (fun x => vecEuclideanNorm (F x)) p (volumeOn U) →
        IsWeakDivergenceFormSolutionOn (fun x => k x • (1 : Mat d)) U u 0 F →
        ∀ c : Vec d, euclideanBall c r ⊆ U →
          MemLp (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn (euclideanBall c (r / 2))) ∧
          (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn (euclideanBall c (r / 2)))).toReal ≤
            K * ((eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal +
              (eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn U)).toReal) := by
  let p := ENNReal.ofReal q
  let U₀ := euclideanBall (0 : Vec d) 1
  obtain ⟨η, B, hη, hB, hest⟩ := exists_scalarCZ_unitBall hd hq
  refine ⟨η, hη, ?_⟩
  intro r hr
  let A (m : ℝ≥0∞) := ENNReal.ofReal ((r ^ d)⁻¹) ^ (1 / m).toReal
  have hA₀ (m : ℝ≥0∞) : A m ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr d))) ENNReal.ofReal_ne_top).ne'
  have hAtop (m : ℝ≥0∞) : A m ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  let K := B / (A p).toReal * ((A 2).toReal + (A p).toReal)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro U hU k hkm hk u F hFm hF hsol c hc
  obtain ⟨v, hv, hsol'⟩ := exists_unitBall_pullback_solution hU hsol c hr hc
  let k₀ := fun y : Vec d => k (r • y + c)
  let F₀ := fun y : Vec d => F (r • y + c)
  have hμ : Measure.map (fun y => r • y + c) (volumeOn U₀) =
      ENNReal.ofReal ((r ^ d)⁻¹) • volumeOn (euclideanBall c r) := by
    rw [DGNM.map_affineScale_volumeOn c hr, DGNM.translateSet_smul_euclideanBall c hr, mul_one]
  have hM := Measure.restrict_mono_set (volume : Measure (Vec d)) hc
  have ha : Measurable (fun y : Vec d => r • y + c) := (DGNM.affineScale c hr.ne').measurable
  have hmem (y : Vec d) (hy : y ∈ U₀) : r • y + c ∈ U := by
    apply hc
    have h := (DGNM.affineScale_mem_euclideanBall_iff c hr 1 y).mpr hy
    rwa [mul_one] at h
  have hkm' : AEMeasurable k (Measure.map (fun y => r • y + c) (volumeOn U₀)) := by
    rw [hμ]
    exact (hkm.mono_ac hM.absolutelyContinuous).smul_measure _
  have hFm' : AEMeasurable F (Measure.map (fun y => r • y + c) (volumeOn U₀)) := by
    rw [hμ]
    exact (hFm.mono_ac hM.absolutelyContinuous).smul_measure _
  have hF' : MemLp (fun x => vecEuclideanNorm (F x)) p
      (Measure.map (fun y => r • y + c) (volumeOn U₀)) := by
    rw [hμ]
    exact (hF.mono_measure hM).smul_measure ENNReal.ofReal_ne_top
  obtain ⟨hG, hBnd⟩ := hest k₀ (hkm'.comp_measurable ha) (fun y hy => hk _ (hmem y hy))
    v F₀ (hFm'.comp_measurable ha) (hF'.comp_of_map ha.aemeasurable) hsol'
  have hgscale (m : ℝ≥0∞) (ρ : ℝ) :
      eLpNorm (fun y => vecEuclideanNorm (v.grad y)) m (volumeOn (euclideanBall (0 : Vec d) ρ)) =
        A m * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) m (volumeOn (euclideanBall c (r * ρ))) := by
    simp_rw [hv]
    exact DGNM.eLpNorm_comp_affineScale_ball c hr ρ (fun x => vecEuclideanNorm (u.grad x)) m
  have hFscale :
      eLpNorm (fun y => vecEuclideanNorm (F₀ y)) p (volumeOn U₀) =
        A p * eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn (euclideanBall c r)) := by
    simpa only [mul_one] using DGNM.eLpNorm_comp_affineScale_ball c hr 1 (fun x => vecEuclideanNorm (F x)) p
  have hG' := hG.eLpNorm_ne_top
  rw [hgscale, show r * (1 / 2) = r / 2 by ring] at hG'
  refine ⟨lt_top_iff_ne_top.mpr (fun h => hG' (by rw [h, ENNReal.mul_top (hA₀ p)])), ?_⟩
  rw [hgscale, hgscale, hFscale, show r * (1 / 2) = r / 2 by ring, mul_one,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at hBnd
  have hgrad : MemLp (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U) := by
    have H := gradMemLpOn_iff_memLp_toHilbertVecField.mp u.toW1pFunction.gradMemLp
    have he : (fun x => vecEuclideanNorm (u.grad x)) = fun x => ‖toHilbertVecField u.grad x‖ := by
      funext x
      rw [HilbertVec.norm_eq_vecEuclideanNorm]
      rfl
    rw [he]
    exact H.norm
  have hmG := ENNReal.toReal_mono hgrad.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (p := (2 : ℝ≥0∞)) hM :
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn (euclideanBall c r)) ≤ _)
  have hmF := ENNReal.toReal_mono hF.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (p := p) hM :
      eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn (euclideanBall c r)) ≤ _)
  have hAp := ENNReal.toReal_pos (hA₀ p) (hAtop p)
  apply le_of_mul_le_mul_left _ hAp
  refine hBnd.trans ?_
  let X := (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal
  let Y := (eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn U)).toReal
  have hXY : 0 ≤ X ∧ 0 ≤ Y := ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
  calc
    _ ≤ B * ((A 2).toReal * X + (A p).toReal * Y) := by gcongr
    _ ≤ B * (((A 2).toReal + (A p).toReal) * (X + Y)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      nlinarith [mul_nonneg (show 0 ≤ (A 2).toReal from ENNReal.toReal_nonneg) hXY.2,
        mul_nonneg (show 0 ≤ (A p).toReal from ENNReal.toReal_nonneg) hXY.1]
    _ = _ := by
      change B * (((A 2).toReal + (A p).toReal) * (X + Y)) = (A p).toReal * (K * (X + Y))
      dsimp only [K]
      field_simp

end IsotropicDrift.Foundations.Bogovskii
