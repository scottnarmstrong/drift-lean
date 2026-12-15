/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.PoissonCollar
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.DirichletCore.CutoffEnergy
import IsotropicDrift.Foundations.Strips.PoissonStrip
import IsotropicDrift.Foundations.Strips.PoissonSubset
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The exceptional and strip contributions to the Poisson pairing

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra

namespace IsotropicDrift.Foundations.DirichletCore

private theorem isOpen_strip {d : ℕ} (z : Vec d) (R t : ℝ) :
    IsOpen (Strips.cubeBoundaryStrip z R t) :=
  (PoincareForms.isOpen_cube z R).inter
    (isOpen_lt (Metric.continuous_infDist_pt (frontier (cube z R))) continuous_const)

/-- The contribution from outside the retained cubes in Section 15, with
the exceptional set measured by its volume to the power 1/d. -/
theorem exists_abs_poisson_remainder_pairing_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R l σ : ℝ}, 0 < l → 3 * l ≤ R → 1 / 2 ≤ σ →
      let U := cube z R
      let S := Strips.cubeBoundaryStrip z R (3 * l)
      let T := Strips.cubeBoundaryStrip z R (2 * l)
      ∀ {O B : Set (Vec d)}, O ⊆ U → B ⊆ U → MeasurableSet B →
      (∀ᵐ x ∂volume.restrict O, x ∈ S ∪ B) →
      ∀ {ξ : Vec d → ℝ}, EucLip l⁻¹ ξ →
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) →
      (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ l⁻¹) →
      (∀ x ∈ U, x ∉ T → classicalGradient ξ x = 0) →
      ∀ {h : Vec d → ℝ}, MemLp h 2 (volume.restrict U) →
      ∀ φ : H10Function U,
      (∀ ψ : H10Function U,
        σ * (∫ x in U, vecDot (φ.grad x) (ψ.grad x)) = ∫ x in U, h x * ψ.toFun x) →
      ∀ {J : Vec d → Vec d}, MemVectorL2On O J →
      |∫ x in O, vecDot (J x) (ξ x • φ.grad x + φ.toFun x • classicalGradient ξ x)| ≤
        C * (Real.sqrt (l * R) + (volume B).toReal ^ (1 / (d : ℝ))) *
          Real.sqrt (∫ x in O, vecNormSq (J x)) * Real.sqrt (∫ x in U, h x ^ 2) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cs, hCs, hs⟩ := Strips.exists_cube_poisson_strip_bound d
  obtain ⟨Cb, hCb, hb⟩ := Strips.exists_cube_poisson_gradient_subset_bound d hd
  refine ⟨max (3 * Cs * Real.sqrt 3) Cb, hCb.trans (le_max_right _ _), ?_⟩
  intro z R l σ hl hlR hσ U S T O B hOU hBU hB hO ξ hξ hξr hgrad hgrad₀ h hh φ hφ J hJ
  have hR : 0 < R := (mul_pos (by norm_num) hl).trans_le hlR
  have hinv := inv_nonneg.mpr hl.le
  have hU := PoincareForms.isOpen_cube z R
  let N := Real.sqrt (∫ x in U, h x ^ 2)
  let A := Real.sqrt (∫ x in S, vecNormSq (φ.grad x))
  let V := Real.sqrt (∫ x in S, φ.toFun x ^ 2)
  have hD := cutoff_gradient_energy_on_remainder hU hOU (fun _ hx => hx.1) hBU
    (fun _ hx => hx.1) (isOpen_strip z R _).measurableSet hB (isOpen_strip z R _).measurableSet
    hO hinv hξ hξr hgrad hgrad₀ φ
  have hTS : T ⊆ S := fun x hx => ⟨hx.1, hx.2.trans (by linarith only [hl])⟩
  have hTval : Real.sqrt (∫ x in T, φ.toFun x ^ 2) ≤ V := by
    apply Real.sqrt_le_sqrt
    have hInt : IntegrableOn (fun x => φ.toFun x ^ 2) U := φ.toH1Function.memL2.integrable_sq
    exact setIntegral_mono_set
      (hInt.mono_set (show S ⊆ U from fun _ hx => hx.1))
      (.of_forall fun _ => sq_nonneg _) hTS.eventuallyLE
  have hS : A + (3 * l)⁻¹ * V ≤ Cs * Real.sqrt (3 * l * R) * N :=
    hs z (mul_pos (by norm_num) hl) hlR hσ hh φ hφ
  have hAS : A + l⁻¹ * V ≤ (3 * Cs * Real.sqrt 3) * Real.sqrt (l * R) * N := by
    have he : l⁻¹ = 3 * (3 * l)⁻¹ := by field_simp [hl.ne']
    have hv := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 3 by norm_num)
    have hA : 0 ≤ A := Real.sqrt_nonneg _
    rw [show 3 * l * R = 3 * (l * R) by ring, Real.sqrt_mul (by norm_num)] at hv
    rw [he]
    linarith only [hv, hA]
  have hBnd : Real.sqrt (∫ x in B, vecNormSq (φ.grad x)) ≤
      Cb * (volume B).toReal ^ (1 / (d : ℝ)) * N :=
    hb z hR hσ hh φ hφ B hB hBU
  let D := fun x => ξ x • φ.grad x + φ.toFun x • classicalGradient ξ x
  have hDmem : MemVectorL2On O D := by
    let ψ := mulLip hU φ.toH1Function hξ hinv
      (M := 1) (fun x => (abs_of_nonneg (hξr x).1).trans_le (hξr x).2)
    exact fun i => (ψ.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hOU)
  have hPair := abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul hJ hDmem
  refine hPair.trans ?_
  have hDT : Real.sqrt (∫ x in O, vecNormSq (D x)) ≤
      max (3 * Cs * Real.sqrt 3) Cb *
        (Real.sqrt (l * R) + (volume B).toReal ^ (1 / (d : ℝ))) * N := by
    refine hD.trans ?_
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTval hinv)).trans ?_
    change A + Real.sqrt (∫ x in B, vecNormSq (φ.grad x)) + l⁻¹ * V ≤ _
    let C := max (3 * Cs * Real.sqrt 3) Cb
    have hLead := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left (3 * Cs * Real.sqrt 3) Cb) (Real.sqrt_nonneg (l * R)))
      (show 0 ≤ N from Real.sqrt_nonneg _)
    have hTail := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right (3 * Cs * Real.sqrt 3) Cb)
        (Real.rpow_nonneg (show 0 ≤ (volume B).toReal from ENNReal.toReal_nonneg) (1 / (d : ℝ))))
      (show 0 ≤ N from Real.sqrt_nonneg _)
    calc
      _ = (A + l⁻¹ * V) + Real.sqrt (∫ x in B, vecNormSq (φ.grad x)) := by ring
      _ ≤ C * Real.sqrt (l * R) * N + C * (volume B).toReal ^ (1 / (d : ℝ)) * N :=
        add_le_add (hAS.trans hLead) (hBnd.trans hTail)
      _ = _ := by dsimp only [C]; ring
  exact (mul_le_mul_of_nonneg_left hDT (Real.sqrt_nonneg _)).trans_eq (by ring)

end IsotropicDrift.Foundations.DirichletCore
