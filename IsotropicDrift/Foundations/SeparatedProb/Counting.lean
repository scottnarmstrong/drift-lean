/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ProbIndep.FieldSigma
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counting separated occurrences

The count is a sum of indicators over the deterministic separated subfamilies.
-/

public section

open MeasureTheory ProbabilityTheory

namespace IsotropicDrift.SeparatedProb

variable {d : ℕ} {Ω : Type*}

private theorem cube_dist_le {c x : PDE.Vec d} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ cube c (60 * r)) : dist c x ≤ 30 * r := by
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) hr)).2
  intro i
  have hi := hx i (Set.mem_univ i)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [hi.1, hi.2]

private theorem window_sep {c c' x y : PDE.Vec d} {r : ℝ} (hr : 0 ≤ r)
    (hc : 64 * r ≤ dist c c') (hx : x ∈ cube c (60 * r))
    (hy : y ∈ cube c' (60 * r)) : 4 * r ≤ dist x y := by
  have h := dist_triangle c x c'
  have h' := dist_triangle x y c'
  rw [dist_comm y c'] at h'
  linarith only [h, h', hc, cube_dist_le hr hx, cube_dist_le hr hy]

private theorem window_open (c : PDE.Vec d) (r : ℝ) : IsOpen (cube c (60 * r)) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

/-- The count in Section 14, represented as a real-valued random variable. -/
@[expose] noncomputable def separatedSubsetCount
    (A : Finset (Fin d → ℤ)) (r : ℝ) (F : (Fin d → ℤ) → Set Ω) (k : ℕ) (ω : Ω) : ℝ := by
  classical
  exact ∑ B ∈ (A.powersetCard k).filter (fun (B : Finset (Fin d → ℤ)) => (B : Set (Fin d → ℤ)).Pairwise
      (fun w v => 64 * r ≤ dist (latticePoint w) (latticePoint v))),
    ∏ w ∈ B, (F w).indicator (fun _ => (1 : ℝ)) ω

/-- The separated-subset expectation bound, Section 14. -/
theorem expected_separated_subsets [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {lam η α : ℝ}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs)
    (A : Finset (Fin d → ℤ)) (m : ℕ) (r q : ℝ) (k : ℕ)
    (hr : (3 : ℝ) ^ m < 4 * r) (F : (Fin d → ℤ) → Set Ω)
    (hF : ∀ w ∈ A, MeasurableSet[fieldSigma a bs m (cube (latticePoint w) (60 * r))] (F w))
    (hq : ∀ w ∈ A, P.real (F w) ≤ q) :
    Measurable (separatedSubsetCount A r F k) ∧
      (∫ ω, separatedSubsetCount A r F k ω ∂P) ≤ (A.card * q) ^ k / k.factorial := by
  classical
  let T := (A.powersetCard k).filter (fun (B : Finset (Fin d → ℤ)) => (B : Set (Fin d → ℤ)).Pairwise
    (fun w v => 64 * r ≤ dist (latticePoint w) (latticePoint v)))
  let I := fun w => (F w).indicator (fun _ : Ω => (1 : ℝ))
  have hr' : 0 ≤ r := by
    have hp : 0 < (3 : ℝ) ^ m := by positivity
    linarith only [hp, hr]
  have hT {B} (hB : B ∈ T) := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1
  have hm (w) (hw : w ∈ A) : MeasurableSet (F w) :=
    Foundations.fieldSigma_le henv m _ _ (hF w hw)
  have hprod (B) (hB : B ∈ T) : Integrable (fun ω => ∏ w ∈ B, I w ω) P := by
    have heq : (fun ω => ∏ w ∈ B, I w ω) =
        (⋂ w ∈ B, F w).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : ω ∈ ⋂ w ∈ B, F w
      · rw [Set.indicator_of_mem h]
        simp only [Set.mem_iInter] at h
        exact Finset.prod_eq_one fun w hw => Set.indicator_of_mem (h w hw) _
      · have hh : ∃ w, ∃ _ : w ∈ B, ω ∉ F w := by simpa only [Set.mem_iInter, not_forall] using h
        obtain ⟨w, hw, hω⟩ := hh
        rw [Set.indicator_of_notMem h]
        exact Finset.prod_eq_zero hw (Set.indicator_of_notMem hω _)
    rw [heq]
    exact (integrable_const _).indicator (B.measurableSet_biInter fun w hw => hm w ((hT hB).1 hw))
  constructor
  · exact Finset.measurable_sum T fun B hB =>
      Finset.measurable_prod B fun w hw => measurable_const.indicator (hm w ((hT hB).1 hw))
  · change (∫ ω, ∑ B ∈ T, ∏ w ∈ B, I w ω ∂P) ≤ _
    rw [integral_finsetSum T hprod]
    rcases A.eq_empty_or_nonempty with hA | hA
    · subst A
      cases k with
      | zero =>
          have he : T = {∅} := by
            ext B
            simp only [T, Finset.powersetCard_zero, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨And.left, fun h => ⟨h, by subst B; simp⟩⟩
          simp [he]
      | succ k =>
          have he : (∅ : Finset (Fin d → ℤ)).powersetCard (k + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          simp [T, he]
    have hq0 := hA.elim fun w hw => measureReal_nonneg.trans (hq w hw)
    calc
      _ ≤ ∑ _ ∈ T, q ^ k := by
        apply Finset.sum_le_sum
        intro B hB
        have hsep := (Finset.mem_filter.mp hB).2
        simp only [← Finset.prod_coe_sort B]
        rw [Foundations.integral_prod_fieldSigma henv hscale m hr
          (fun w : B => cube (latticePoint w.1) (60 * r))
          (fun _ => window_open _ _) (fun i j hij _ hx _ hy =>
            window_sep hr' (hsep i.2 j.2 (fun he => hij (Subtype.ext he))) hx hy)
          (fun w => measurable_const.indicator (hF w.1 ((hT hB).1 w.2)))]
        have hi (w : B) : (∫ ω, I w.1 ω ∂P) = P.real (F w.1) :=
          integral_indicator_one (hm w.1 ((hT hB).1 w.2))
        change (∏ w : B, ∫ ω, I w.1 ω ∂P) ≤ _
        simp only [hi]
        calc
          _ ≤ ∏ _ : B, q := Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
            (fun w _ => hq w.1 ((hT hB).1 w.2))
          _ = q ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, (hT hB).2]
      _ = T.card * q ^ k := by simp
      _ ≤ (A.card.choose k : ℝ) * q ^ k := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 _)
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard _ _)
      _ ≤ _ := by
        rw [mul_pow, ← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k A.card) (pow_nonneg hq0 _)

end IsotropicDrift.SeparatedProb
end
