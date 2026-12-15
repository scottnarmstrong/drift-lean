/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.InteriorL2
public import IsotropicDrift.Proofs.Fill.HierarchyAdjointLp
import IsotropicDrift.Proofs.Fill.HierarchyLinearity
import IsotropicDrift.Proofs.Fill.HierarchyHighLp
import IsotropicDrift.Proofs.Fill.FullLpOperators

/-!
# Interior field estimates on the full Hölder domains

The field operators extend from the explicit square-integrable
composition and its reverse adjoint, with one dimensional constant
for the three requested exponents.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fill_norm_pair_gain {A B N : ℝ≥0∞} {C₀ C₁ C : ℝ} (n : ℕ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC : 0 ≤ C)
    (h₀ : C₀ ≤ C) (h₁ : C₁ ≤ C)
    (ha : A ≤ ENNReal.ofReal (C₀ ^ (n + 1)) * N)
    (hb : B ≤ ENNReal.ofReal (C₁ ^ (n + 1)) * N) :
    A + B ≤ ENNReal.ofReal ((2 * C) ^ (n + 1)) * N := by
  have ha' := ha.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hC₀ h₀ _)) _)
  have hb' := hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hC₁ h₁ _)) _)
  have h2 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
    rw [pow_succ]
    have h := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)
    linarith only [h]
  refine (add_le_add ha' hb').trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (pow_nonneg hC _) (pow_nonneg hC _), ← two_mul, mul_pow]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2 (pow_nonneg hC _))) _

private theorem fill_transferLpNorm {U : Set (Vec d)} {t : ℝ≥0∞} {Y Z : Vec d → Vec d}
    (h : Y =ᵐ[volumeOn U] Z) :
    vecLpNorm t U Y = vecLpNorm t U Z :=
  eLpNorm_congr_ae (h.mono fun _ hx => congrArg vecEuclideanNorm hx)

private theorem fill_transferMemLp {U : Set (Vec d)} {t : ℝ≥0∞} {Y Z : Vec d → Vec d}
    (h : Y =ᵐ[volumeOn U] Z) (hZ : VecMemLp t U Z) : VecMemLp t U Y := fun i =>
  MemLp.ae_eq (h.symm.mono fun _ hx => congrArg (fun v : Vec d => v i) hx) (hZ i)

/-- The three simultaneous bounds and both Hölder pairings for the full
interior field operators, with their square-integrable representatives. -/
theorem hierarchyFillInterior_lp (hd : 3 ≤ d) {p q : ℝ}
    (hpq : q.HolderConjugate p) (hq2 : q ≤ 2) (hp2 : 2 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (Ω : Set (Vec d)), IsOpen Ω → volume Ω ≠ ⊤ → fillBalls (↑I) 9 ⊆ Ω →
        let L := hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) I
          (by norm_num) (by norm_num) 7.8 8 n (fun _ => none)
        let R := fillAdjointThrough I (hierarchyFillAdjointStep I 7 7.8 8 9) (n + 1)
        let t := ENNReal.ofReal q
        let s := ENNReal.ofReal p
        ∃ (F A : (Vec d → Vec d) → Vec d → Vec d),
          (∀ Y, VecMemLp 2 Ω Y → F Y =ᵐ[volumeOn Ω] L Y ∧ A Y =ᵐ[volumeOn Ω] R Y) ∧
          (∀ v ∈ ({2, s, t} : Set ℝ≥0∞), ∀ Y, VecMemLp v Ω Y →
            VecMemLp v Ω (F Y) ∧ VecMemLp v Ω (A Y) ∧
              vecLpNorm v Ω (F Y) + vecLpNorm v Ω (A Y) ≤
                ENNReal.ofReal (C ^ (n + 1)) * vecLpNorm v Ω Y) ∧
          (∀ Y Z, VecMemLp 2 Ω Y → VecMemLp 2 Ω Z →
            (∫ x in Ω, vecDot (F Y x) (Z x)) = ∫ x in Ω, vecDot (Y x) (A Z x)) ∧
          (∀ Y Z, VecMemLp t Ω Y → VecMemLp s Ω Z →
            (∫ x in Ω, vecDot (F Y x) (Z x)) = ∫ x in Ω, vecDot (Y x) (A Z x)) ∧
          (∀ Y Z, VecMemLp t Ω Y → VecMemLp s Ω Z →
            (∫ x in Ω, vecDot (A Y x) (Z x)) = ∫ x in Ω, vecDot (Y x) (F Z x)) ∧
          ∀ Y Z, VecMemLp t Ω Y → VecMemLp t Ω Z → ∀ c : ℝ,
            F (Y + c • Z) =ᵐ[volumeOn Ω] F Y + c • F Z ∧
            A (Y + c • Z) =ᵐ[volumeOn Ω] A Y + c • A Z := by
  obtain ⟨C₂, hC₂, hF2⟩ := hierarchyFillInterior_l2 hd
  obtain ⟨CL, hCL, hFhi⟩ := hierarchyFillL2_through_high_norm hd hp2
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨CR, hCR, hRhi⟩ := hierarchyFillAdjoint_through_high_norm hd hp2
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨CR₂, hCR₂, hR2⟩ := hierarchyFillAdjoint_through_high_norm hd (p := 2) le_rfl
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlin := hierarchyFillL2_linearity hd (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9)
    (Q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
  let C := max (max C₂ CR₂) (max CL CR)
  have h₂ : C₂ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hR₂ : CR₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hL : CL ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hR : CR ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 1 ≤ C := hC₂.trans h₂
  refine ⟨2 * C, by linarith only [hC], ?_⟩
  apply forFillScales_fillSeparation
    (forFillScales_and (forFillScales_and hF2 hFhi)
      (forFillScales_and (forFillScales_and hRhi hR2) hlin))
  intro _ _ _ _ ⟨⟨hf, hfh⟩, ⟨hrh, hr2⟩, hl⟩ n H I hH hI Ω hΩ hfin hballs L R t s
  let : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_restrict.mpr hfin
  have hNone (β : Label d) (Z : Set (Vec d))
      (h : (fun _ : Label d => (none : Option (Set (Vec d)))) β = some Z) : False := by
    cases h
  obtain ⟨hCongr, hLin⟩ := hl n H I hH hI Ω hballs (fun _ => none)
    (fun β _ Z h => (hNone β Z h).elim)
  have hF₂ := (hf n H I hH hI Ω hΩ hfin hballs).2.2
  have hFp := hfh n H I hH hI Ω hballs hfin (n + 1)
  have hTrans := (hrh n H I hH hI Ω hballs hfin).1 (n + 1)
  have hRp := (hrh n H I hH hI Ω hballs hfin).2 (n + 1)
  have hR₂' (Y : Vec d → Vec d) (hy : VecMemLp 2 Ω Y) :
      VecMemLp 2 Ω (R Y) ∧ vecLpNorm 2 Ω (R Y) ≤ ENNReal.ofReal (CR₂ ^ (n + 1)) * vecLpNorm 2 Ω Y := by
    simpa only [ENNReal.ofReal_ofNat] using (hr2 n H I hH hI Ω hballs hfin).2 (n + 1) Y
      (by simpa only [ENNReal.ofReal_ofNat] using hy)
  have hCL₀ := zero_le_one.trans hCL
  have hCR₀ := zero_le_one.trans hCR
  have hC₂₀ := zero_le_one.trans hC₂
  have hCR₂₀ := zero_le_one.trans hCR₂
  obtain ⟨F, A, hAgree, hq, hPair, hPair', hLinear⟩ :=
    exists_fillPairedLpOperators hfin hpq hq2 hp2
      (pow_nonneg hCL₀ _) (pow_nonneg hCR₀ _) (pow_nonneg hC₂₀ _)
      hCongr hLin hF₂ (fun Y hY => (hR₂' Y hY).1) hTrans hFp hRp
  refine ⟨F, A, hAgree, ?_, ?_, hPair, hPair', hLinear⟩
  · intro v hv Y hy
    have hc := zero_le_one.trans hC
    rcases (show v = 2 ∨ v = s ∨ v = t from hv) with he | he | he
    · subst v
      obtain ⟨he, he'⟩ := hAgree Y hy
      obtain ⟨hM, hN⟩ := hF₂ Y hy
      obtain ⟨hM', hN'⟩ := hR₂' Y hy
      refine ⟨fill_transferMemLp he hM, fill_transferMemLp he' hM', ?_⟩
      rw [fill_transferLpNorm he, fill_transferLpNorm he']
      exact fill_norm_pair_gain n hC₂₀ hCR₂₀ hc h₂ hR₂ hN hN'
    · subst v
      have hy₂ : VecMemLp 2 Ω Y := fun i =>
        (hy i).mono_exponent (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2)
      obtain ⟨he, he'⟩ := hAgree Y hy₂
      obtain ⟨hM, hN⟩ := hFp Y hy
      obtain ⟨hM', hN'⟩ := hRp Y hy
      refine ⟨fill_transferMemLp he hM, fill_transferMemLp he' hM', ?_⟩
      rw [fill_transferLpNorm he, fill_transferLpNorm he']
      exact fill_norm_pair_gain n hCL₀ hCR₀ hc hL hR hN hN'
    · subst v
      obtain ⟨hM, hM', hN, hN'⟩ := hq Y hy
      exact ⟨hM, hM', fill_norm_pair_gain n hCR₀ hCL₀ hc hR hL hN hN'⟩
  · intro Y Z hy hz
    obtain ⟨he, _⟩ := hAgree Y hy
    obtain ⟨_, he'⟩ := hAgree Z hz
    exact (integral_congr_ae (he.mono fun x hx => congrArg (fun t => vecDot t (Z x)) hx)).trans
      ((hTrans Y Z hy hz).trans (integral_congr_ae (he'.symm.mono fun x hx => congrArg (vecDot (Y x)) hx)))

end IsotropicDrift.Construction

end
