/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapSup.Main
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateOverlapSup.Scales
import IsotropicDrift.Proofs.UpdateTrialCap.Scales

/-!
# `e.upd.overlap`: supremum and gradient, in the printed quantities

Section 11.  With the load bound `S ‖f_ν‖_{L̲^{2d}(B_{6S}(z))} ≤ C₁ l d_ν`
(the consequence of `e.upd.incoming`, in the form of `trials_pass_cap_of_incoming`):

* `ovSup_overlap_sup_incoming`: `‖u‖_{L^∞(V_{1.8})} + S ‖1_{V_ext}∇u‖_{L̲^{4d}(V_{1.5})}
  ≤ C (X + (1+l)^{-2} l d_ν)`;
* `ovSup_overlap_eov`: if moreover `‖1_{E_a} u‖_{L̲^q(V_2)} ≤ C_X e_ov`,
  `e_ov = r^{0.99 δ₁} l^{-1/2} d_ν`, then the left side is at most `C e_ov` (`e.upd.overlap`).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- The overlap bound with the load bound of `e.upd.incoming` (Section 11). -/
theorem ovSup_overlap_sup_incoming (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∀ C₁ : ℝ, 0 < C₁ → ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      ∀ (ν : ℕ) (z₀ z' : Fin d → ℤ),
      let S := substepScale p n (ν + 1)
      vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S →
      ∀ f : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall (latticePoint z₀) (6 * S)) f →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z') (6 * S)) f →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ holeUnion p st → f x = 0) →
      ∀ (φ₀ : Vec d → ℝ) (dφ₀ : Vec d → Vec d) (φ' : Vec d → ℝ) (dφ' : Vec d → Vec d),
      IsDirichletSolution (eBall (latticePoint z₀) (6 * S))
          (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ₀ dφ₀ →
      IsDirichletSolution (eBall (latticePoint z') (6 * S))
          (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ' dφ' →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z₀) (6 * S)) f ≤
        ENNReal.ofReal (C₁ * substepRatio p n ν * substepD p n ν) →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z') (6 * S)) f ≤
        ENNReal.ofReal (C₁ * substepRatio p n ν * substepD p n ν) →
      ∀ X : ℝ, 0 ≤ X →
      avgLpNorm (ENNReal.ofReal (ovSupQ d)) (eBall (latticePoint z₀) (2 * S))
          ((eBall (latticePoint z₀) (2 * S) \ ballUnion (3.6 * cRad d) st.labels).indicator
            (fun x => φ' x - φ₀ x)) ≤ ENNReal.ofReal X →
      VecMemLp (4 * d : ℕ) (eBall (latticePoint z₀) (3 / 2 * S))
          (vecIndicator (Vext p st.labels) (fun x => dφ' x - dφ₀ x)) ∧
        eLpNorm (fun x => φ' x - φ₀ x) ⊤
              (volume.restrict (eBall (latticePoint z₀) (9 / 5 * S))) +
            ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (3 / 2 * S))
              (vecIndicator (Vext p st.labels) (fun x => dφ' x - dφ₀ x)) ≤
          ENNReal.ofReal (C * (X + 1 / (1 + substepRatio p n ν) ^ 2 *
            (substepRatio p n ν * substepD p n ν))) := by
  obtain ⟨κ, C, hC, hmain⟩ := ovSup_overlap_sup hd
  refine ⟨κ, fun C₁ hC₁ => ⟨C * max 1 C₁, mul_pos hC (lt_max_of_lt_left one_pos), ?_⟩⟩
  refine ForHierarchyScales.mono hmain ?_
  intro K α T hmain E η Λ n σ Pm st ω p hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 ν z₀ z' S hz f hf₀
    hf' hfz φ₀ dφ₀ φ' dφ' h₀ h' hD₀ hD' X hX0 hX
  obtain ⟨hl, -, -, -⟩ := ovSup_substep_facts p n ν
  have hl0 := zero_le_one.trans hl
  have hdν := (trialCap_substepD_pos p n ν).le
  have hld := mul_nonneg hl0 hdν
  have hD : 0 ≤ C₁ * substepRatio p n ν * substepD p n ν :=
    mul_nonneg (mul_nonneg hC₁.le hl0) hdν
  obtain ⟨hmem, h⟩ := hmain E η Λ n σ Pm st ω hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 ν z₀
    z' hz f hf₀ hf' hfz φ₀ dφ₀ φ' dφ' h₀ h' _ hD hD₀ hD' X hX0 hX
  refine ⟨hmem, h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc C (max 1 C₁)]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h1 : X ≤ max 1 C₁ * X := le_mul_of_one_le_left hX0 (le_max_left _ _)
  have hfac : 0 ≤ 1 / (1 + substepRatio p n ν) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 C₁) (mul_nonneg hfac hld)
  linear_combination h1 + h2

/-- `(1+l)^{-2} l d ≤ r^{e} l^{-1/2} d` for `l ≥ 1`, `r ≥ 1`, `e ≥ 0`. -/
theorem ovSup_tail_le_eov {l r e dν : ℝ} (hl : 1 ≤ l) (hr : 1 ≤ r) (he : 0 ≤ e) (hd : 0 ≤ dν) :
    1 / (1 + l) ^ 2 * (l * dν) ≤ r ^ e * l ^ (-(1 / 2 : ℝ)) * dν := by
  have hl0 : 0 < l := lt_of_lt_of_le one_pos hl
  have h1 : 1 / (1 + l) ^ 2 * l ≤ l⁻¹ := by
    rw [one_div_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) hl0, one_mul]
    exact (sq l).symm.le.trans (pow_le_pow_left₀ hl0.le (le_add_of_nonneg_left zero_le_one) 2)
  have h2 : l⁻¹ ≤ l ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h3 : l ^ (-(1 / 2 : ℝ)) ≤ r ^ e * l ^ (-(1 / 2 : ℝ)) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hl0.le _) (Real.one_le_rpow hr he)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3)) hd

/-- **`e.upd.overlap`, supremum and gradient** (Section 11), from the bound
`X ≤ C_X e_ov` of the duality half. -/
theorem ovSup_overlap_eov (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∀ C₁ C_X : ℝ, 0 < C₁ → 0 ≤ C_X → ∃ C : ℝ, 0 < C ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      ∀ (ν : ℕ) (z₀ z' : Fin d → ℤ),
      let S := substepScale p n (ν + 1)
      vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S →
      ∀ f : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall (latticePoint z₀) (6 * S)) f →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z') (6 * S)) f →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ holeUnion p st → f x = 0) →
      ∀ (φ₀ : Vec d → ℝ) (dφ₀ : Vec d → Vec d) (φ' : Vec d → ℝ) (dφ' : Vec d → Vec d),
      IsDirichletSolution (eBall (latticePoint z₀) (6 * S))
          (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ₀ dφ₀ →
      IsDirichletSolution (eBall (latticePoint z') (6 * S))
          (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ' dφ' →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z₀) (6 * S)) f ≤
        ENNReal.ofReal (C₁ * substepRatio p n ν * substepD p n ν) →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z') (6 * S)) f ≤
        ENNReal.ofReal (C₁ * substepRatio p n ν * substepD p n ν) →
      avgLpNorm (ENNReal.ofReal (ovSupQ d)) (eBall (latticePoint z₀) (2 * S))
          ((eBall (latticePoint z₀) (2 * S) \ ballUnion (3.6 * cRad d) st.labels).indicator
            (fun x => φ' x - φ₀ x)) ≤
        ENNReal.ofReal (C_X * (T.r n ^ (0.99 * K.delta1 α) *
          substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν)) →
      VecMemLp (4 * d : ℕ) (eBall (latticePoint z₀) (3 / 2 * S))
          (vecIndicator (Vext p st.labels) (fun x => dφ' x - dφ₀ x)) ∧
        eLpNorm (fun x => φ' x - φ₀ x) ⊤
              (volume.restrict (eBall (latticePoint z₀) (9 / 5 * S))) +
            ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (3 / 2 * S))
              (vecIndicator (Vext p st.labels) (fun x => dφ' x - dφ₀ x)) ≤
          ENNReal.ofReal (C * (T.r n ^ (0.99 * K.delta1 α) *
            substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν)) := by
  obtain ⟨κ, hmain⟩ := ovSup_overlap_sup_incoming hd
  refine ⟨κ, fun C₁ C_X hC₁ hCX => ?_⟩
  obtain ⟨C, hC, hmain⟩ := hmain C₁ hC₁
  refine ⟨C * (C_X + 1), mul_pos hC (by linarith only [hCX]), ?_⟩
  refine ForHierarchyScales.mono hmain ?_
  intro K α T hmain E η Λ n σ Pm st ω p hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 ν z₀ z' S hz f hf₀
    hf' hfz φ₀ dφ₀ φ' dφ' h₀ h' hD₀ hD' hX
  obtain ⟨hl, -, -, -⟩ := ovSup_substep_facts p n ν
  have hdν := (trialCap_substepD_pos p n ν).le
  have hr : 1 ≤ T.r n := hierarchy_radius_one_le T n
  have hτ := hierarchy_tau_pos (K := K) T.one_lt_alpha
  have hδ : 0 ≤ 0.99 * K.delta1 α := by
    unfold DimensionalConstants.delta1
    positivity
  have htail := ovSup_tail_le_eov hl hr hδ hdν
  set eov := T.r n ^ (0.99 * K.delta1 α) *
    substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν
    with heov
  have he0 : 0 ≤ eov := mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)
    (Real.rpow_nonneg (zero_le_one.trans hl) _)) hdν
  obtain ⟨hmem, h⟩ := hmain E η Λ n σ Pm st ω hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 ν z₀
    z' hz f hf₀ hf' hfz φ₀ dφ₀ φ' dφ' h₀ h' hD₀ hD' (C_X * eov) (mul_nonneg hCX he0) hX
  refine ⟨hmem, h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc C (C_X + 1)]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linear_combination htail

end IsotropicDrift.UpdateOverlap

end
