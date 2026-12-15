/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.Generation
public import IsotropicDrift.Frozen.Defs.EBall
public import PDEFoundation.Measure.BallVolume
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support propagation for the fill

Before each generation, a field initially supported on the inner balls
can only be supported on the inflated balls of labels still to be
processed. Each generation spends twice its largest sampling radius.
-/

public section

open Set MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Largest physical radius in generation `j`, zero for an empty generation. -/
@[expose] noncomputable def fillMaxRadius (I : Finset (Label d))
    (a : Label d → NNReal) (j : ℕ) : NNReal :=
  (I.filter fun β => β.generation = j).sup a

/-- Total radius of the largest balls in the generations strictly below `j`. -/
@[expose] noncomputable def fillRadiusSum (I : Finset (Label d))
    (a : Label d → NNReal) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, (fillMaxRadius I a i : ℝ)

theorem le_fillMaxRadius (I : Finset (Label d)) (a : Label d → NNReal)
    {β : Label d} (hβ : β ∈ I) :
    (a β : ℝ) ≤ fillMaxRadius I a β.generation :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_filter.mpr ⟨hβ, rfl⟩))

/-- The occupied-generation gap bounds the total earlier radius by a
geometric sum, including when there are gaps between occupied dates. -/
theorem fillRadiusSum_le (I : Finset (Label d)) (a : Label d → NNReal) {g : ℝ}
    (hg₀ : 0 ≤ g) (hg₁ : g < 1)
    (hgap : ∀ β ∈ I, ∀ γ ∈ I, β.generation < γ.generation → (a β : ℝ) ≤ g * a γ)
    (j : ℕ) {β : Label d} (hβ : β ∈ I) (hj : j ≤ β.generation) :
    fillRadiusSum I a j ≤ (g / (1 - g)) * a β := by
  classical
  have hpos : 0 < 1 - g := sub_pos.mpr hg₁
  have hcoeff : 0 ≤ g / (1 - g) := div_nonneg hg₀ hpos.le
  induction j generalizing β with
  | zero =>
    simp only [fillRadiusSum, Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg hcoeff (a β).coe_nonneg
  | succ j ih =>
    have hs : fillRadiusSum I a (j + 1) =
        fillRadiusSum I a j + fillMaxRadius I a j :=
      Finset.sum_range_succ _ _
    rw [hs]
    by_cases hne : (I.filter fun γ => γ.generation = j).Nonempty
    · obtain ⟨γ, hγ, hmax⟩ := Finset.sup_mem_of_nonempty (f := a) hne
      obtain ⟨hγI, hγj⟩ := Finset.mem_filter.mp hγ
      have hsum := ih hγI hγj.ge
      have hsmall := hgap γ hγI β hβ (hγj.trans_lt (Nat.lt_of_succ_le hj))
      rw [show (fillMaxRadius I a j : ℝ) = a γ from congrArg NNReal.toReal hmax.symm]
      calc
        _ ≤ (g / (1 - g) + 1) * a γ := by rw [add_mul, one_mul]; exact add_le_add_left hsum _
        _ = (a γ : ℝ) / (1 - g) := by field_simp; ring
        _ ≤ (g * a β) / (1 - g) := div_le_div_of_nonneg_right hsmall hpos.le
        _ = _ := by rw [div_mul_eq_mul_div]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [fillMaxRadius, he, Finset.sup_empty, NNReal.bot_eq_zero, NNReal.coe_zero, add_zero]
      exact ih hβ (Nat.le_of_succ_le hj)

private theorem norm_sub_le_via (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [show x - z = (x - y) + (y - z) by abel]
  exact vecEuclideanNorm_add_le _ _

private theorem measurableSet_eBall (z : Vec d) (r : ℝ) : MeasurableSet (eBall z r) :=
  (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

private theorem subset_next_ball {z₁ z₂ : Vec d} {r R D : ℝ}
    (hD : 2 * r ≤ D) (hmeet : (eBall z₁ r ∩ eBall z₂ R).Nonempty) :
    eBall z₁ r ⊆ eBall z₂ (R + D) := by
  obtain ⟨y, hy₁, hy₂⟩ := hmeet
  intro x hx
  change vecEuclideanNorm (x - z₂) < R + D
  change vecEuclideanNorm (x - z₁) < r at hx
  change vecEuclideanNorm (y - z₁) < r at hy₁
  change vecEuclideanNorm (y - z₂) < R at hy₂
  have hxy := norm_sub_le_via x z₁ y
  rw [vecEuclideanNorm_sub_comm z₁ y] at hxy
  have hy := norm_sub_le_via x y z₂
  linarith only [hD, hx, hy₁, hy₂, hxy, hy]

/-- Before generation `j`, the remaining inner balls with their inflation budget. -/
@[expose] noncomputable def fillInflated (I : Finset (Label d)) (a : Label d → NNReal)
    (p₀ p₄ : ℝ) (j : ℕ) (β : Label d) : Set (Vec d) :=
  eBall β.center (p₀ * a β + 2 * p₄ * fillRadiusSum I a j)

private theorem inflated_mono_succ (I : Finset (Label d)) (a : Label d → NNReal)
    (p₀ : ℝ) {p₄ : ℝ} (hp₄ : 0 ≤ p₄) (j : ℕ) (β : Label d) :
    fillInflated I a p₀ p₄ j β ⊆ fillInflated I a p₀ p₄ (j + 1) β := by
  have he : fillRadiusSum I a (j + 1) =
      fillRadiusSum I a j + fillMaxRadius I a j := Finset.sum_range_succ _ _
  intro x hx
  change vecEuclideanNorm (x - β.center) < _ at hx ⊢
  rw [he]
  have h := mul_nonneg (by positivity : 0 ≤ 2 * p₄) (fillMaxRadius I a j).coe_nonneg
  linarith only [hx, h, mul_add (2 * p₄) (fillRadiusSum I a j) (fillMaxRadius I a j)]

variable {E : Type*} [AddCommGroup E]

/-- Propagation across one generation. A sampling ball that meets a
later inflated ball is entirely absorbed into the latter at the next
generation. Every other ball sees zero data outside its own plateau. -/
theorem fillGeneration_ae_zero_off_inflated
    (I : Finset (Label d)) (a : Label d → NNReal)
    (step : Label d → (Vec d → E) → Vec d → E) (μ : Measure (Vec d))
    (p₀ p₁ p₄ : ℝ) (hp₁₄ : p₁ ≤ p₄) (hp₄ : 0 ≤ p₄)
    (j : ℕ) (w : Vec d → E)
    (hthin : ∀ β ∈ I, β.generation = j → p₀ * a β + 2 * p₄ * fillRadiusSum I a j ≤ p₁ * a β)
    (hdisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (p₄ * a β)) (eBall γ.center (p₄ * a γ)))
    (hstep : ∀ β ∈ I, ∀ x ∉ eBall β.center (p₄ * a β), step β w x = w x)
    (hkill : ∀ β ∈ I, (∀ᵐ x ∂μ.restrict
        (eBall β.center (p₄ * a β) \ eBall β.center (p₁ * a β)), w x = 0) →
      ∀ᵐ x ∂μ.restrict (eBall β.center (p₄ * a β)), step β w x = 0)
    (hw : ∀ᵐ x ∂μ, (∀ β ∈ I, j ≤ β.generation → x ∉ fillInflated I a p₀ p₄ j β) → w x = 0) :
    ∀ᵐ x ∂μ, (∀ β ∈ I, j < β.generation → x ∉ fillInflated I a p₀ p₄ (j + 1) β) →
      fillGeneration I step j w x = 0 := by
  let B := fun β : Label d => eBall β.center (p₄ * a β)
  let C := fun β : Label d => eBall β.center (p₁ * a β)
  let Z := fun β => fillInflated I a p₀ p₄ j β
  have hZC (β : Label d) (hβ : β ∈ I) (hβj : β.generation = j) : Z β ⊆ C β :=
    fun x hx => by
      change vecEuclideanNorm (x - β.center) < _ at hx ⊢
      exact hx.trans_le (hthin β hβ hβj)
  have hCB (β : Label d) : C β ⊆ B β :=
    fun x hx => by
      change vecEuclideanNorm (x - β.center) < _ at hx ⊢
      exact hx.trans_le (mul_le_mul_of_nonneg_right hp₁₄ (a β).coe_nonneg)
  have hkill' (β : Label d) (hβ : β ∈ I) :
      ∀ᵐ x ∂μ, β.generation = j →
        (∀ γ ∈ I, j < γ.generation → ¬ (B β ∩ Z γ).Nonempty) →
        x ∈ B β → step β w x = 0 := by
    by_cases hβj : β.generation = j
    · by_cases hnone : ∀ γ ∈ I, j < γ.generation → ¬ (B β ∩ Z γ).Nonempty
      · have hw' : ∀ᵐ x ∂μ.restrict (B β \ C β), w x = 0 := by
          rw [ae_restrict_iff' ((measurableSet_eBall _ _).diff (measurableSet_eBall _ _))]
          filter_upwards [hw] with x hx hmem
          apply hx
          intro γ hγ hγj hxγ
          rcases eq_or_lt_of_le hγj with he | hlt
          · by_cases hγβ : γ = β
            · subst γ
              exact hmem.2 (hZC β hβ hβj hxγ)
            · exact Set.disjoint_left.mp (hdisj γ hγ β hβ hγβ (he.symm.trans hβj.symm))
                (hCB γ (hZC γ hγ he.symm hxγ)) hmem.1
          · exact hnone γ hγ hlt ⟨x, hmem.1, hxγ⟩
        have hh := (ae_restrict_iff' (measurableSet_eBall _ _)).mp (hkill β hβ hw')
        exact hh.mono fun _ hx _ _ => hx
      · exact Filter.Eventually.of_forall fun _ _ h => (hnone h).elim
    · exact Filter.Eventually.of_forall fun _ h => (hβj h).elim
  filter_upwards [hw, I.eventually_all.mpr hkill'] with x hx hlocal hout
  have hfut (γ : Label d) (hγ : γ ∈ I) (hjγ : j < γ.generation) : x ∉ Z γ :=
    fun h => hout γ hγ hjγ (inflated_mono_succ I a p₀ hp₄ j γ h)
  by_cases hmem : ∃ β ∈ I, β.generation = j ∧ x ∈ B β
  · obtain ⟨β, hβ, hβj, hxβ⟩ := hmem
    have heq := fillGeneration_eq_step I step j w x β hβ hβj fun γ hγ hγj hne =>
      hstep γ hγ x fun hxγ => Set.disjoint_left.mp (hdisj γ hγ β hβ hne (hγj.trans hβj.symm)) hxγ hxβ
    rw [heq]
    apply hlocal β hβ hβj _ hxβ
    intro γ hγ hγj hmeet
    apply hout γ hγ hγj
    have hm := le_fillMaxRadius I a hβ
    rw [hβj] at hm
    have hbound : 2 * (p₄ * a β) ≤ 2 * p₄ * fillMaxRadius I a j := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hp₄) (by norm_num)
    have hh := subset_next_ball hbound hmeet hxβ
    change vecEuclideanNorm (x - γ.center) <
      p₀ * a γ + 2 * p₄ * fillRadiusSum I a j + 2 * p₄ * fillMaxRadius I a j at hh
    change vecEuclideanNorm (x - γ.center) < p₀ * a γ + 2 * p₄ * fillRadiusSum I a (j + 1)
    rw [fillRadiusSum, Finset.sum_range_succ, ← fillRadiusSum, mul_add, ← add_assoc]
    exact hh
  · rw [fillGeneration_eq_self I step j w x
      (fun β hβ hβj => hstep β hβ x fun hm => hmem ⟨β, hβ, hβj, hm⟩)]
    apply hx
    intro β hβ hj hxβ
    rcases eq_or_lt_of_le hj with he | hlt
    · exact hmem ⟨β, hβ, he.symm, hCB β (hZC β hβ he.symm hxβ)⟩
    · exact hfut β hβ hlt hxβ

/-- After the last generation, the composition annihilates data supported
on the inner balls. The bound on `g` is the margin used in Section 8. -/
theorem fillThrough_ae_zero_of_supported
    (I : Finset (Label d)) (a : Label d → NNReal)
    (step : Label d → (Vec d → E) → Vec d → E) (μ : Measure (Vec d))
    (p₀ p₁ p₄ : ℝ) (hp₁₄ : p₁ ≤ p₄) (hp₄ : 0 ≤ p₄)
    {g : ℝ} (hg₀ : 0 ≤ g) (hg₁ : g < 1) (hg : 2 * p₄ * (g / (1 - g)) ≤ p₁ - p₀)
    (hgap : ∀ β ∈ I, ∀ γ ∈ I, β.generation < γ.generation → (a β : ℝ) ≤ g * a γ)
    (hdisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (p₄ * a β)) (eBall γ.center (p₄ * a γ)))
    (hstep : ∀ β ∈ I, ∀ w x, x ∉ eBall β.center (p₄ * a β) → step β w x = w x)
    (hkill : ∀ β ∈ I, ∀ w, (∀ᵐ x ∂μ.restrict
        (eBall β.center (p₄ * a β) \ eBall β.center (p₁ * a β)), w x = 0) →
      ∀ᵐ x ∂μ.restrict (eBall β.center (p₄ * a β)), step β w x = 0)
    (n : ℕ) (hn : ∀ β ∈ I, β.generation ≤ n) (w : Vec d → E)
    (hw : ∀ᵐ x ∂μ, (∀ β ∈ I, x ∉ eBall β.center (p₀ * a β)) → w x = 0) :
    ∀ᵐ x ∂μ, fillThrough I step (n + 1) w x = 0 := by
  have hthin (j : ℕ) (β : Label d) (hβ : β ∈ I) (hβj : β.generation = j) :
      p₀ * a β + 2 * p₄ * fillRadiusSum I a j ≤ p₁ * a β := by
    have h := fillRadiusSum_le I a hg₀ hg₁ hgap j hβ hβj.ge
    calc
      _ ≤ p₀ * a β + 2 * p₄ * ((g / (1 - g)) * a β) :=
        add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _
      _ = p₀ * a β + (2 * p₄ * (g / (1 - g))) * a β := by ring
      _ ≤ p₀ * a β + (p₁ - p₀) * a β :=
        add_le_add_right (mul_le_mul_of_nonneg_right hg (a β).coe_nonneg) _
      _ = _ := by ring
  have hstage (j : ℕ) : ∀ᵐ x ∂μ, (∀ β ∈ I, j ≤ β.generation → x ∉ fillInflated I a p₀ p₄ j β) →
      fillThrough I step j w x = 0 := by
    induction j with
    | zero =>
      filter_upwards [hw] with x hx hout
      apply hx
      intro β hβ
      simpa only [fillInflated, fillRadiusSum, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        using hout β hβ (Nat.zero_le _)
    | succ j ih =>
      exact fillGeneration_ae_zero_off_inflated I a step μ p₀ p₁ p₄ hp₁₄ hp₄ j
        (fillThrough I step j w) (hthin j) hdisj
        (fun β hβ x hx => hstep β hβ _ x hx)
        (fun β hβ => hkill β hβ _) ih
  filter_upwards [hstage (n + 1)] with x hx
  exact hx fun β hβ hj => (Nat.not_succ_le_self n (hj.trans (hn β hβ))).elim

end IsotropicDrift.Construction

end
