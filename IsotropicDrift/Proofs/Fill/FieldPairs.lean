/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.InteriorFill
public import IsotropicDrift.Proofs.Fill.FieldOperators

/-!
# Realizing pairs on explicit hierarchy data

The interior fill of p.fill(i) gives a pair of operators that realizes the explicit formulas of
`fillForwardForm`, `fillReverseForm` in the sense of `FillFieldPair`, together with all the
clauses of the proposition for that pair.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The clauses of p.fill(i) for the scalar fill `Φ` at stage `n` and a pair `(L, A)`. -/
@[expose] def FillInteriorRest (I : Finset (Label d)) (n : ℕ) (C : ℝ) (Ω : Set (Vec d))
    (L A : (Vec d → Vec d) → Vec d → Vec d) : Prop :=
  let Φ := hierarchyScalarFill I 7 7.8 8 9 n
  let E := fillBalls (↑I) 6
  let G := (closure (fillBalls (↑I) 8))ᶜ
  let t := conjExp (4 * d)
  let s : ℝ≥0∞ := (4 * d : ℕ)
  (∀ w : H1Function Ω, HasWeakGradientOn Ω (Φ w) (L w.grad) ∧
    IsW10pIn 2 Ω (fun x => Φ w x - w x) (fun x => L w.grad x - w.grad x) ∧
    ∀ x ∈ G, Φ w x = w x) ∧
  (∀ Y, VecMemLp t Ω Y →
    (∀ᵐ x ∂volumeOn Ω, x ∈ G → L Y x = Y x) ∧
    (∀ᵐ x ∂volumeOn Ω, x ∈ E → L Y x = 0 ∧ A Y x = 0) ∧
    ((∀ᵐ x ∂volumeOn Ω, x ∉ E → Y x = 0) →
      L Y =ᵐ[volumeOn Ω] 0 ∧ A Y =ᵐ[volumeOn Ω] 0)) ∧
  (∀ v ∈ ({2, s, t} : Set ℝ≥0∞), ∀ Y, VecMemLp v Ω Y →
    VecMemLp v Ω (L Y) ∧ VecMemLp v Ω (A Y) ∧
    vecLpNorm v Ω (L Y) + vecLpNorm v Ω (A Y) ≤
        ENNReal.ofReal (C ^ (n + 1)) * vecLpNorm v Ω Y) ∧
  (∀ Y Z, VecMemLp 2 Ω Y → VecMemLp 2 Ω Z →
    (∫ x in Ω, vecDot (L Y x) (Z x)) = ∫ x in Ω, vecDot (Y x) (A Z x)) ∧
  (∀ Y Z, VecMemLp t Ω Y → VecMemLp s Ω Z →
    (∫ x in Ω, vecDot (L Y x) (Z x)) = ∫ x in Ω, vecDot (Y x) (A Z x)) ∧
  (∀ Y q, VecMemLp 2 Ω Y →
    (∀ w : H1Function Ω, ∫ x in Ω, vecDot (Y x - q) (w.grad x) = 0) →
    ∀ w : H1Function Ω, ∫ x in Ω, vecDot (A Y x - q) (w.grad x) = 0) ∧
  (∀ Y q, VecMemLp 2 Ω Y →
    (∀ w : H10Function Ω, ∫ x in Ω, vecDot (Y x - q) (w.toH1Function.grad x) = 0) →
    ∀ w : H10Function Ω, ∫ x in Ω, vecDot (A Y x - q) (w.toH1Function.grad x) = 0)

theorem fillForwardForm_coe (hd : 3 ≤ d) (F : Finset (Label d)) {n : ℕ}
    (hn : ∀ β ∈ F, β.generation ≤ n) :
    fillForwardForm hd (↑F : Set (Label d)) =
      hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) F
        (by norm_num) (by norm_num) 7.8 8 n (fun _ => none) := by
  funext Y
  have hs : ∀ β ∈ F, β.generation < F.sup Label.generation + 1 := fun β h =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Label.generation) h)
  unfold fillForwardForm hierarchyFillL2
  simp only [fillFinset_coe, fillStage_coe]
  rw [fillThrough_stage F _ (F.sup Label.generation + 1) hs le_rfl,
    fillThrough_stage F _ (F.sup Label.generation + 1) hs (Nat.succ_le_succ (Finset.sup_le hn))]

theorem fillReverseForm_coe (F : Finset (Label d)) {n : ℕ}
    (hn : ∀ β ∈ F, β.generation ≤ n) :
    fillReverseForm (↑F : Set (Label d)) =
      fillAdjointThrough F (hierarchyFillAdjointStep F 7 7.8 8 9) (n + 1) := by
  funext Y
  have hs : ∀ β ∈ F, β.generation < F.sup Label.generation + 1 := fun β h =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Label.generation) h)
  unfold fillReverseForm
  simp only [fillFinset_coe, fillStage_coe]
  rw [fillAdjointThrough_stage F _ (F.sup Label.generation + 1) hs le_rfl,
    fillAdjointThrough_stage F _ (F.sup Label.generation + 1) hs (Nat.succ_le_succ (Finset.sup_le hn))]

/-- On explicit hierarchy data the interior fill is realized by a pair for the formulas, with all
the clauses of p.fill(i). -/
theorem hierarchyFillInterior_pair (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (Ω : Set (Vec d)), IsOpen Ω → volume Ω ≠ ⊤ → fillBalls (↑I) 9 ⊆ Ω →
        ∃ (L A : (Vec d → Vec d) → Vec d → Vec d),
          FillFieldPair hd (↑I : Set (Label d)) Ω L A ∧ FillInteriorRest I n C Ω L A := by
  obtain ⟨C, hC, h⟩ := hierarchyFillInterior_estimates hd
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation (forFillScales_and h (fillCutoffSupported_of_scales hd))
  intro _ _ _ _ ⟨h, hSup⟩ n H I hH hI Ω hΩ hfin hballs
  obtain ⟨L, A, hag, hΦ, hsupp, hnorm, hp2, hp, hd1, hd0, hlin⟩ := h n H I hH hI Ω hΩ hfin hballs
  have hn : ∀ β ∈ I, β.generation ≤ n := fun β h => (hH.1.1 β (hI h)).2.2
  have hpair : FillFieldPair hd (↑I : Set (Label d)) Ω L A := by
    unfold FillFieldPair
    refine ⟨hSup n H (↑I) hH hI I.finite_toSet 7 7.8 8 9 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), ?_, ⟨C ^ (n + 1), pow_nonneg (zero_le_one.trans hC) _, ?_⟩, hlin⟩
    · intro Y hY
      rw [fillForwardForm_coe hd I hn, fillReverseForm_coe I hn]
      exact hag Y hY
    · intro Y hY
      obtain ⟨m₁, m₂, hb⟩ := hnorm _ (by simp) Y hY
      have h1 : vecLpNorm (conjExp (4 * d)) Ω (L Y) ≤ _ := (le_self_add).trans hb
      have h2 : vecLpNorm (conjExp (4 * d)) Ω (A Y) ≤ _ := (le_add_self).trans hb
      exact ⟨⟨m₁, h1⟩, ⟨m₂, h2⟩⟩
  exact ⟨L, A, hpair, hΦ, hsupp, hnorm, hp2, hp, hd1, hd0⟩

end IsotropicDrift.Construction

end
