/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.LabelCount
import IsotropicDrift.Proofs.ContractionStep2.GradientBounds
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.Deficit.ZeroExtension

/-! # The common sensitivity bound for the two cube coefficients (Section 10) -/

public section

open PDE Matrix Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- The near-identity estimate on each child gives the same estimate for
the pasted coefficient off the common parent obstacle. -/
theorem isNearIdentityOff_sum_indicator_of_tiling {ι : Type*} [Fintype ι]
    {W K : Set (Vec d)} {Q : ι → Set (Vec d)} {cEff : ℝ} (hK : IsClosed K)
    (hopen : ∀ i, IsOpen (Q i)) (hsub : ∀ i, Q i ⊆ W)
    (hdisj : Pairwise (Function.onFun Disjoint Q))
    (hfull : volume (W \ ⋃ i, Q i) = 0)
    (c : ι → Vec d → Mat d) (hc : ∀ i, IsNearIdentityOff cEff (Q i) K (c i))
    (hdata : IsCGData W (fun x => ∑ i, (Q i).indicator (c i) x)) :
    IsNearIdentityOff cEff W K (fun x => ∑ i, (Q i).indicator (c i) x) := by
  refine ⟨hdata.2.2.1, hdata.2.2.2.1, hdata.2.2.2.2, ?_⟩
  have he : W =ᵐ[volume] ⋃ i, Q i :=
    (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (iUnion_subset hsub), measure_empty], hfull⟩).symm
  have hs : W \ K =ᵐ[volume] ⋃ i, Q i \ K := by
    filter_upwards [he] with x hx
    have h := eq_iff_iff.mp hx
    simp only [mem_sdiff, mem_iUnion]
    exact propext ⟨fun ⟨hxW, hxK⟩ => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (h.mp hxW)
      exact ⟨i, hi, hxK⟩, fun ⟨i, hxQ, hxK⟩ => ⟨hsub i hxQ, hxK⟩⟩
  rw [Measure.restrict_congr_set hs, ae_restrict_iUnion_iff]
  intro i
  filter_upwards [(hc i).2.2.2, ae_restrict_mem (μ := volume) ((hopen i).measurableSet.diff hK.measurableSet)]
    with x hclose hx
  intro v
  rw [glued_apply_of_mem hdisj c hx.1]
  exact hclose v

private theorem load_sq_le_and_nonneg {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 2)
    (p q : Vec d) :
    0 ≤ loadEnergy σ p q ∧ vecNormSq p + vecNormSq q ≤ 2 * loadEnergy σ p q := by
  have he : loadEnergy σ p q = σ * vecNormSq p + σ⁻¹ * vecNormSq q :=
    Foundations.dotProduct_bSigma_mulVec σ p q
  rw [he]
  have hs : 0 < σ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hσ
  have hi : (1 / 2 : ℝ) ≤ σ⁻¹ := by
    rw [← one_div, le_div_iff₀ hs]
    linarith only [hσ']
  have hp := mul_le_mul_of_nonneg_right hσ (vecNormSq_nonneg p)
  have hq := mul_le_mul_of_nonneg_right hi (vecNormSq_nonneg q)
  exact ⟨add_nonneg (mul_nonneg hs.le (vecNormSq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hs.le) (vecNormSq_nonneg _)), by linarith only [hp, hq]⟩

/-- The two bounds of `p.faces(ii)` at a cube endpoint imply (S2) at the
stage reference scalar. The constants record the energy and gradient costs
separately before taking a common bound for both endpoints. -/
theorem gauge_endpoint_of_faces_bounds {Q K₁ K₂ : Set (Vec d)} {a : Vec d → Mat d}
    {A : Mat2 d} {cEff σ CE CG M : ℝ} (hc : 2 * cEff ≤ 1) (hK₂ : IsClosed K₂) (hK : K₁ ⊆ K₂)
    (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 2) (hE : 0 ≤ CE) (hG : 0 ≤ CG)
    (hME : 2 * CE ≤ M) (hMG : 10 * CG ≤ M)
    (hdata : IsCGData Q a) (hnear : IsNearIdentityOff cEff Q K₁ a) (hA : IsCoarseGrainedMatrix Q a A)
    (hFacesE : ∀ p q : Vec d, vec2 p q ⬝ᵥ A *ᵥ vec2 p q ≤ CE * (vecNormSq p + vecNormSq q))
    (hFacesG : ∀ (p q : Vec d) (φ : H10Function Q) (g : Vec d → Vec d), IsSolZero Q g →
      cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
        1 / 2 * (vec2 p q ⬝ᵥ A *ᵥ vec2 p q) →
      ∀ u v : H1Function Q,
      (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x) →
      (∀ᵐ x ∂volume.restrict Q, q + g x =
        matVecMul (a x) (u.grad x) - matVecMul (a x).transpose (v.grad x)) →
      avgLpNorm (4 * d : ℕ) Q ((Q \ K₂).indicator fun x =>
          Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))) ≤
        ENNReal.ofReal (CG * Real.sqrt (vecNormSq p + vecNormSq q))) :
    LoewnerLE A (M • Construction.bSigma σ) ∧
      (∀ᵐ x ∂volume.restrict (Q \ K₂), matOpNorm (a x) ≤ 2) ∧
      ∀ (p q : Vec d) (u v : H1Function Q), IsCGPotentials Q a p q u v →
        avgLpNorm (4 * d : ℕ) Q ((Q \ K₂).indicator fun x =>
            Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) +
              vecNormSq (u.grad x + v.grad x) +
              vecNormSq (matVecMul (a x) (u.grad x) -
                matVecMul (a x).transpose (v.grad x)))) ≤
          ENNReal.ofReal (M * Real.sqrt (loadEnergy σ p q)) := by
  have hnorm := ae_matOpNorm_le_two_of_nearIdentityOff hc hK hnear
  refine ⟨?_, hnorm, ?_⟩
  · intro v
    rw [← Sum.elim_comp_inl_inr v]
    let p := v ∘ Sum.inl
    let q := v ∘ Sum.inr
    change vec2 p q ⬝ᵥ A *ᵥ vec2 p q ≤ vec2 p q ⬝ᵥ (M • Construction.bSigma σ) *ᵥ vec2 p q
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    change _ ≤ M * loadEnergy σ p q
    obtain ⟨h₀, h₁⟩ := load_sq_le_and_nonneg hσ hσ' p q
    exact (hFacesE p q).trans ((mul_le_mul_of_nonneg_left h₁ hE).trans
      ((by rw [← mul_assoc, mul_comm CE 2]; exact mul_le_mul_of_nonneg_right hME h₀) :
        CE * (2 * loadEnergy σ p q) ≤ _))
  · intro p q u v hpot
    obtain ⟨φ, g, hg, hmin, hφ, hg'⟩ := hpot.exists_minimizing_fields hA
    have hgNorm := hFacesG p q φ g hg hmin u v hφ hg'
    have h := avgLpNorm_potential_fields_le hdata hK₂ hnorm u v (4 * d : ℕ)
    obtain ⟨h₀, h₁⟩ := load_sq_le_and_nonneg hσ hσ' p q
    have hroot : Real.sqrt (vecNormSq p + vecNormSq q) ≤ 2 * Real.sqrt (loadEnergy σ p q) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt h₀]
      linarith only [h₁, h₀]
    refine h.trans ((mul_le_mul_of_nonneg_left hgNorm zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 5 * (CG * (2 * Real.sqrt (loadEnergy σ p q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hG) (by norm_num)
      _ = (10 * CG) * Real.sqrt (loadEnergy σ p q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMG (Real.sqrt_nonneg _)

end IsotropicDrift.Construction
