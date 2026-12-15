/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularL2Step
public import IsotropicDrift.Proofs.Fill.Generation

/-!
# Local field support and persistence of zero values

If the data vanish on the annulus, only multiplication by the
complementary cutoff remains. A plateau made at one generation
persists under all later updates.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A local field step annihilates inputs supported on its own plateau
when no other input is present in its sampling ball. -/
theorem annularFillL2Step_ae_zero_of_zero_off_plateau
    (hd : 2 ≤ d) (z : Vec d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {B C : Set (Vec d)} (hC : MeasurableSet C)
    (hAB : roundAnnulus z a b ⊆ B \ C)
    {ξ : Vec d → ℝ} (hξ : ∀ x, ξ x ≤ 1) (hOne : ∀ x ∈ C, ξ x = 1)
    (hOff : ∀ x ∉ roundAnnulus z a b, classicalGradient ξ x = 0)
    (anchor : Option (Set (Vec d))) (hZA : ∀ Z, anchor = some Z → Z ⊆ roundAnnulus z a b)
    {Y : Vec d → Vec d} (hY : ∀ᵐ x ∂volumeOn (B \ C), Y x = 0) :
    ∀ᵐ x ∂volumeOn B, annularFillL2Step hd z ha hab ξ anchor Y x = 0 := by
  let A := roundAnnulus z a b
  let P := annularNegativePotentialL2 hd z ha hab Y
  let P' := match anchor with | none => P | some Z => anchoredFillPotential Z P
  have hYA : Y =ᵐ[volumeOn A] 0 := ae_restrict_of_ae_restrict_of_subset hAB hY
  have hP : P =ᵐ[volumeOn A] 0 := annularNegativePotentialL2_ae_zero hd z ha hab hYA
  have hP' : P' =ᵐ[volumeOn A] 0 := by
    cases anchor with
    | none => exact hP
    | some Z =>
      have hPZ := ae_restrict_of_ae_restrict_of_subset (hZA Z rfl) hP
      have hmean : integralAverage Z P = 0 := by
        rw [integralAverage, integral_congr_ae hPZ]
        simp only [Pi.zero_apply, integral_zero, mul_zero]
      filter_upwards [hP] with y hy
      change P y - integralAverage Z P = 0
      exact sub_eq_zero.mpr (hy.trans hmean.symm)
  have hAC : A ⊆ B := hAB.trans sdiff_subset
  have hPB : ∀ᵐ x ∂volumeOn B, x ∈ A → P' x = 0 := by
    apply (ae_restrict_iff' (isOpen_roundAnnulus z a b).measurableSet).mp
    rw [show (volumeOn B).restrict A = volumeOn A from Measure.restrict_restrict_of_subset hAC]
    exact hP'
  have hYB : ∀ᵐ x ∂volumeOn B, x ∉ C → Y x = 0 := by
    apply (ae_restrict_iff' hC.compl).mp
    rw [volumeOn, Measure.restrict_restrict hC.compl, inter_comm]
    exact hY
  filter_upwards [hPB, hYB] with x hx hy
  change fillFieldStep ξ P' Y x = 0
  by_cases h : x ∈ C
  · exact fillFieldStep_eq_zero_of_cutoff_eq_one hξ (hOne x h)
  · rw [fillFieldStep, hy h, smul_zero, zero_add]
    by_cases hA : x ∈ A
    · rw [hx hA, zero_smul]
    · rw [hOff x hA, smul_zero]

/-- Once all generations have acted, the composed field vanishes on
every plateau, using pointwise persistence through later steps. -/
theorem fillThrough_zero_on_plateau {E : Type*} [AddCommGroup E]
    (I : Finset (Label d)) (step : Label d → (Vec d → E) → Vec d → E)
    (B C : Label d → Set (Vec d))
    (hCB : ∀ β ∈ I, C β ⊆ B β)
    (hdisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation → Disjoint (B β) (B γ))
    (hoff : ∀ β ∈ I, ∀ w x, x ∉ B β → step β w x = w x)
    (hplateau : ∀ β ∈ I, ∀ w x, x ∈ C β → step β w x = 0)
    (hpersist : ∀ β ∈ I, ∀ γ ∈ I, β.generation < γ.generation →
      ∀ w x, x ∈ C β → w x = 0 → step γ w x = 0)
    (w : Vec d → E) (j : ℕ) {β : Label d} (hβ : β ∈ I) (hj : β.generation < j) :
    ∀ x ∈ C β, fillThrough I step j w x = 0 := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ j ih =>
    intro x hx
    rw [fillThrough]
    let u := fillThrough I step j w
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hlt
    · subst j
      rw [fillGeneration_eq_step_on_sample I step B hoff hdisj u β hβ (hCB β hβ hx)]
      exact hplateau β hβ u x hx
    · have hu := ih hlt x hx
      rw [fillGeneration_eq_self I step j u x (fun γ hγ hγj =>
        (hpersist β hβ γ hγ (hlt.trans_eq hγj.symm) u x hx hu).trans hu.symm)]
      exact hu

end IsotropicDrift.Construction

end
