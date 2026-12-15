/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillInterior
public import IsotropicDrift.Proofs.Fill.FillComponents
import IsotropicDrift.Construction.KitNonVacuity
import IsotropicDrift.Proofs.KitMisc.Partition

/-!
# p.fill under the standing assumptions

Both parts of Proposition `p.fill` (Section 8) for every kit whose constant `C`, whose
separation threshold `R_⋆` and whose lower bound `mThr` on `m_{-2}` are large enough, and the
resulting statement with one choice of kit constants and of the four operators. The Borel
dependence of the operators on the labels and the input is proved in `Fill/FillBorel`.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Both parts of `p.fill` beyond the threshold scales, with one constant. -/
private theorem fillSpec_scales (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun K α S =>
      ∀ (X : ExtraConstants d) (η Λ : ℝ) (κ : KitConstants d), C ≤ κ.C →
        FillISpec κ ⟨K, X, α, S, η, Λ⟩ fillPhi (fillL hd) (fillLs hd) ∧
          FillIISpec κ ⟨K, X, α, S, η, Λ⟩ fillPhiD := by
  obtain ⟨C₁, hC₁, h₁⟩ := fillI_hierarchy hd
  obtain ⟨C₂, _, h₂⟩ := fillII_hierarchy hd
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  apply forFillScales_fillSeparation (forFillScales_and h₁ h₂)
  intro K α S _ ⟨hI, hII⟩ X η Λ κ hκ
  exact ⟨hI X η Λ κ ((le_max_left _ _).trans hκ), hII X η Λ κ ((le_max_right _ _).trans hκ)⟩

/-- **Proposition `p.fill`**, parts (i) and (ii), for every kit whose constant `C` is at least a
constant `C(d)`, whose `R_⋆` is at least a constant `R(d)` and whose lower bound on `m_{-2}` is at
least a threshold `M(d, K, α)`. -/
theorem fillSpec_of_thresholds (hd : 3 ≤ d) :
    ∃ C R : ℝ, 1 ≤ C ∧ 1 ≤ R ∧ ∃ M : DimensionalConstants d → ℝ → ℕ,
      ∀ κ : KitConstants d, C ≤ κ.C → R ≤ κ.RStar → (∀ K α, M K α ≤ κ.mThr K α) →
        ∀ p : ConstructionParams d,
          FillISpec κ p fillPhi (fillL hd) (fillLs hd) ∧ FillIISpec κ p fillPhiD := by
  classical
  obtain ⟨C, hC, R, hR⟩ := fillSpec_scales hd
  let B := 2 * cRad d * cAttach d
  have hB : 0 < B := by
    dsimp only [B]
    unfold cRad cAttach mAttach
    positivity
  let M : DimensionalConstants d → ℝ → ℕ := fun K α =>
    if h : R ≤ K.rSep ∧ 1 < α then (hR K h.1 α h.2).choose else 0
  refine ⟨C, max 1 (R / B), hC, le_max_left _ _, M, fun κ hκ hRs hM p => ?_⟩
  have key : κ.Standing p →
      FillISpec κ p fillPhi (fillL hd) (fillLs hd) ∧ FillIISpec κ p fillPhiD := by
    intro hSt
    obtain ⟨-, -, hStar, -, -, -, hm⟩ := hSt
    have hsep : R ≤ p.K.rSep := by
      have h1 : R / B + 1 ≤ p.K.rSep / B := by
        have h2 : R / B ≤ κ.RStar := (le_max_right _ _).trans hRs
        dsimp only [B] at h2 ⊢
        linarith only [h2, hStar]
      have h3 : R / B ≤ p.K.rSep / B := (le_add_of_nonneg_right zero_le_one).trans h1
      exact (div_le_div_iff_of_pos_right hB).mp h3
    have h : R ≤ p.K.rSep ∧ 1 < p.α := ⟨hsep, p.S.one_lt_alpha⟩
    have hN : (hR p.K h.1 p.α h.2).choose ≤ p.S.mBase := by
      have h' := (hM p.K p.α).trans hm
      simpa only [M, dite_eq_left h] using h'
    exact (hR p.K h.1 p.α h.2).choose_spec p.S hN p.E p.η p.Lam κ hκ
  exact ⟨fun hSt => (key hSt).1 hSt, fun hSt => (key hSt).2 hSt⟩

/-- **Proposition `p.fill`** (Section 8), parts (i) and (ii), under the standing assumptions of
Section 8. -/
theorem p_fill_spec (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∃ (Φf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ)
      (Lf Lsf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Vec d)
      (ΦD : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ), ∀ p,
        FillISpec κ p Φf Lf Lsf ∧ FillIISpec κ p ΦD := by
  obtain ⟨C, R, hC, hR, M, h⟩ := fillSpec_of_thresholds hd
  obtain ⟨Φ, hΦ⟩ := exists_mollifier d
  obtain ⟨π, hπ⟩ := IsotropicDrift.Proofs.KitMisc.exists_partitionProfile d
  let κ : KitConstants d :=
    { mollifier := Φ
      mollifier_spec := hΦ
      partition := π
      partition_spec := hπ
      C := C
      one_le_C := hC
      cStar := 1
      cStar_pos := one_pos
      RStar := R
      RStar_pos := one_pos.trans_le hR
      gStar := 1
      gStar_pos := one_pos
      vStar := 1
      vStar_pos := one_pos
      mThr := M }
  exact ⟨κ, fillPhi, fillL hd, fillLs hd, fillPhiD,
    h κ le_rfl le_rfl (fun _ _ => le_rfl)⟩

end IsotropicDrift.Construction

end
