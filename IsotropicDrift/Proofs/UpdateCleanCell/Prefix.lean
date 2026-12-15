/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Proofs.UpdateCleanCell.RealNumerics
import IsotropicDrift.Proofs.UpdateCleanCell.Scales
import IsotropicDrift.Proofs.UpdateCleanCell.Kappa
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# The parameter facts of the clean-cell estimate under the construction prefix

The clean-cell estimate (Section 11) uses, for the parameters `p` of the construction,
`Λ ≤ 1 + c₀`, `m_base ≥ 40`, the exponent inequalities of `UpdateCleanCell.ExpData` at every stage,
`δ₁ m_{n-2} ≥ 1`, `3 C_d^{n+1} ≤ r_n^{0.01 τ}`, and the geometry `𝒰_n ⊆ B_{1.51}[ℋ] ⊆ ⋃𝒟(ℋ)` of
`d.bigobstacle` (Section 7).  This file proves them as one `ForParameters` statement and joins it
with a `ForParamsK` statement under `ForConstructionsK`.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.UpdateCleanCell

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The scale facts used by the clean-cell estimate, as a predicate of the parameters. -/
@[expose] def CleanCellParams (p : ConstructionParams d) : Prop :=
  1 ≤ p.Lam ∧ p.Lam ≤ 1 + p.K.c0 ∧ 40 ≤ p.S.mBase ∧
    (∀ n : ℕ, ExpData (p.K.tau p.α) (p.S.mShifted n) (p.S.mShifted (n + 1))
        (p.S.mShifted (n + 2)) ∧
      1 ≤ p.K.delta1 p.α * (p.S.mShifted n : ℝ) ∧
      3 * p.E.cDepth ^ (n + 1) ≤ (p.S.r n) ^ (0.01 * p.K.tau p.α)) ∧
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      removedSet p n H ⊆ ballUnion 1.51 H ∧ ballUnion 1.51 H ⊆ ⋃ D ∈ holeSet H, D.carrier

private theorem forParameters_lam : ForParameters fun p : ConstructionParams d =>
    1 ≤ p.Lam ∧ p.Lam ≤ 1 + p.K.c0 := by
  unfold ForParameters EventuallyDim EventuallyScales
  iterate 8
    refine Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α _ _
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ K.c0 :=
    (eventually_le_nhds K.c0_pos).filter_mono nhdsWithin_le_nhds
  exact Eventually.of_forall fun _ => hη.mono fun η hη S _ Lam hL1 hL2 =>
    ⟨hL1, hL2.trans (by linarith only [hη])⟩

private theorem forParameters_scales (hd : 3 ≤ d) : ForParameters fun p : ConstructionParams d =>
    40 ≤ p.S.mBase ∧
    (∀ n : ℕ, ExpData (p.K.tau p.α) (p.S.mShifted n) (p.S.mShifted (n + 1))
        (p.S.mShifted (n + 2)) ∧
      1 ≤ p.K.delta1 p.α * (p.S.mShifted n : ℝ) ∧
      3 * p.E.cDepth ^ (n + 1) ≤ (p.S.r n) ^ (0.01 * p.K.tau p.α)) := by
  unfold ForParameters EventuallyDim EventuallyScales
  iterate 8
    refine Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α hα _
  obtain ⟨M, hM⟩ := exists_cleanCell_threshold hd hα E.one_le_cDepth
  filter_upwards [eventually_ge_atTop M] with m hm
  refine Eventually.of_forall fun η S hS Lam _ _ => ?_
  obtain ⟨h40, hall⟩ := hM S (hS ▸ hm)
  refine ⟨h40, fun n => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall n
  refine ⟨h1, h2, ?_⟩
  exact h3

private theorem forParameters_geometry (hd : 3 ≤ d) : ForParameters fun p : ConstructionParams d =>
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      removedSet p n H ⊆ ballUnion 1.51 H ∧ ballUnion 1.51 H ⊆ ⋃ D ∈ holeSet H, D.carrier := by
  have h := removed_subset_holes (d := d) hd
  unfold ForParameters ForHierarchyScales EventuallyDim EventuallyScales at *
  iterate 8
    refine h.mono fun _ h => ?_
  intro K h1 h2 h3 h4 h5 E h6 h7 h8 α hα hαd
  refine (h K h1 h2 h3 h4 h5 E h6 h7 h8 α hα hαd).mono fun m hm => ?_
  refine hm.mono fun η hη S hS Lam _ _ => ?_
  exact hη S hS

/-- The scale facts hold for all parameters under the prefix `ForParameters`. -/
theorem forParameters_cleanCellParams (hd : 3 ≤ d) : ForParameters (CleanCellParams (d := d)) := by
  have h12 := forParameters_imp₂ (forParameters_scales hd) (forParameters_geometry hd)
    (R := fun p : ConstructionParams d =>
      (40 ≤ p.S.mBase ∧
        (∀ n : ℕ, ExpData (p.K.tau p.α) (p.S.mShifted n) (p.S.mShifted (n + 1))
            (p.S.mShifted (n + 2)) ∧
          1 ≤ p.K.delta1 p.α * (p.S.mShifted n : ℝ) ∧
          3 * p.E.cDepth ^ (n + 1) ≤ (p.S.r n) ^ (0.01 * p.K.tau p.α))) ∧
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
        removedSet p n H ⊆ ballUnion 1.51 H ∧ ballUnion 1.51 H ⊆ ⋃ D ∈ holeSet H, D.carrier)
    (fun _ h1 h2 => ⟨h1, h2⟩)
  exact forParameters_imp₂ forParameters_lam h12
    (fun _ h1 h2 => ⟨h1.1, h1.2, h2.1.1, h2.1.2, h2.2⟩)

/-- A statement about the parameters joins a statement about the parameters and the kit under
`ForConstructionsK`; the constant of `ForParamsK` is forgotten. -/
theorem forConstructionsK_of_forParameters_forParamsK
    {Ψ₀ : ConstructionParams d → Prop} {Ψ₁ : ConstructionParams d → Kit d → Prop}
    (h₀ : ForParameters Ψ₀) (h₁ : ForParamsK fun _ _ p kit => Ψ₁ p kit) :
    ForConstructionsK fun p kit _ _ _ _ => Ψ₀ p ∧ Ψ₁ p kit := by
  intro κ
  obtain ⟨C, _, hC⟩ := h₁ κ
  unfold ForParameters EventuallyDim at h₀
  unfold EventuallyDim at hC ⊢
  filter_upwards [h₀, hC] with γA a b
  filter_upwards [a, b] with cEff a b
  filter_upwards [a, b] with rSep a b
  filter_upwards [a, b] with cShell a b
  filter_upwards [a, b] with cB a b
  filter_upwards [a, b] with cCap a b
  filter_upwards [a, b] with cDep a b
  filter_upwards [a, b] with c0 a b
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize a K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize b K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  unfold EventuallyScales at a b ⊢
  filter_upwards [a, b] with m a b
  filter_upwards [a, b] with η a b
  intro S hS Lam hL1 hL2 Ω _ P _ a' bs henv hst hell hsd hsym kit hkit
  exact ⟨a S hS Lam hL1 hL2, b S hS Lam hL1 hL2 kit hkit⟩

end IsotropicDrift.UpdateCleanCell

end