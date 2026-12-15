/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FieldPairs
import IsotropicDrift.Proofs.Fill.FieldOperators
import IsotropicDrift.Proofs.Fill.HierarchyHighLp
import IsotropicDrift.Proofs.Fill.HierarchyAdjointLp
import IsotropicDrift.Proofs.Fill.HierarchyLinearity
import IsotropicDrift.Proofs.Fill.FullLpOperators

/-!
# Realizing pairs for supported cutoffs

Whenever the cutoffs of a finite family of labels of an admissible hierarchy are supported, the
field operators of the interior fill exist on the conjugate exponent, at every scale. This is the
form needed for the Borel dependence of the fills (Section 8), which is not restricted to
large scales.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- For supported cutoffs there is a realizing pair on every open set of finite volume containing
the sampling balls, and it satisfies the formal adjoint identity. -/
theorem exists_fillFieldPair_of_supported (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    {n : ℕ} {H : Set (Label d)} {I : Finset (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hI : (↑I : Set (Label d)) ⊆ H)
    (hs : FillCutoffSupported (↑I : Set (Label d)) 7 7.8 8 9)
    {Ω : Set (Vec d)} (hfin : volume Ω ≠ ⊤) (hballs : fillBalls (↑I) 9 ⊆ Ω) :
    ∃ F A : (Vec d → Vec d) → Vec d → Vec d,
      FillFieldPair hd (↑I : Set (Label d)) Ω F A ∧
        ∀ Y Z, VecMemLp (conjExp (4 * d)) Ω Y → VecMemLp (4 * d : ℕ) Ω Z →
          (∫ x in Ω, vecDot (F Y x) (Z x)) = ∫ x in Ω, vecDot (Y x) (A Z x) := by
  let p : ℝ := 4 * (d : ℝ)
  let q := Real.conjExponent p
  have hp2 : 2 ≤ p := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
    change 2 ≤ 4 * (d : ℝ)
    linarith only [h]
  have hp : 1 < p := (by norm_num : (1 : ℝ) < 2).trans_le hp2
  have hpq : q.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hq2 : q ≤ 2 := (div_le_iff₀ (sub_pos.mpr hp)).mpr (by linarith only [hp2])
  have ht : conjExp (4 * d) = ENNReal.ofReal q := rfl
  have hsExp : (↑(4 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal p := by
    change (↑(4 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (4 * (d : ℝ))
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hNone (β : Label d) (Z : Set (Vec d))
      (h : (fun _ : Label d => (none : Option (Set (Vec d)))) β = some Z) : False := by
    cases h
  obtain ⟨C₂, hC₂, hF₂⟩ := hierarchyFillL2_through_norm_core hd
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (Q := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  obtain ⟨CL, hCL, hFhi⟩ := hierarchyFillL2_through_high_norm_core hd hp2
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨CR, hCR, hRhi⟩ := hierarchyFillAdjoint_through_high_norm_core hd hp2
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨CR₂, _, hR₂⟩ := hierarchyFillAdjoint_through_high_norm_core hd (p := 2) le_rfl
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlin := hierarchyFillL2_linearity_core hd (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9)
    (Q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl S n H I hH hI hs Ω hballs (fun _ => none)
    (fun β _ Z h => (hNone β Z h).elim)
  obtain ⟨hCongr, hLin⟩ := hlin
  have hL₂ (Y : Vec d → Vec d) (hY : VecMemLp 2 Ω Y) :=
    hF₂ S n H I hH hI hs Ω hballs (fun _ => none) (fun β _ Z h => (hNone β Z h).elim) (n + 1) Y hY
  have hRtwo (Y : Vec d → Vec d) (hY : VecMemLp 2 Ω Y) :=
    (hR₂ S n H I hH hI hs Ω hballs hfin).2 (n + 1) Y
      (by simpa only [ENNReal.ofReal_ofNat] using hY)
  have hTrans := (hRhi S n H I hH hI hs Ω hballs hfin).1 (n + 1)
  have hRp := (hRhi S n H I hH hI hs Ω hballs hfin).2 (n + 1)
  have hLp := hFhi S n H I hH hI hs Ω hballs hfin (n + 1)
  obtain ⟨F, A, hAgree, hBound, hPair, -, hLinear⟩ :=
    exists_fillPairedLpOperators hfin hpq hq2 hp2
      (pow_nonneg (zero_le_one.trans hCL) _) (pow_nonneg (zero_le_one.trans hCR) _)
      (pow_nonneg (zero_le_one.trans hC₂) _) hCongr hLin hL₂
      (fun Y hY => by simpa only [ENNReal.ofReal_ofNat] using (hRtwo Y hY).1) hTrans hLp hRp
  have hn : ∀ β ∈ I, β.generation ≤ n := fun β h => (hH.1.1 β (hI h)).2.2
  refine ⟨F, A, ⟨hs, ?_, ?_, ?_⟩, ?_⟩
  · intro Y hY
    rw [fillForwardForm_coe hd I hn, fillReverseForm_coe I hn]
    exact hAgree Y hY
  · let M := max (CL ^ (n + 1)) (CR ^ (n + 1))
    refine ⟨M, (pow_nonneg (zero_le_one.trans hCL) _).trans (le_max_left _ _), fun Y hY => ?_⟩
    rw [ht] at hY ⊢
    obtain ⟨mF, mA, nF, nA⟩ := hBound Y hY
    exact ⟨⟨mF, nF.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩,
      ⟨mA, nA.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)⟩⟩
  · intro Y Z hY hZ c
    rw [ht] at hY hZ
    exact hLinear Y Z hY hZ c
  · intro Y Z hY hZ
    rw [ht] at hY
    rw [hsExp] at hZ
    exact hPair Y Z hY hZ

end IsotropicDrift.Construction

end
