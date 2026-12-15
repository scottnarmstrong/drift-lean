/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import PDEFoundation.Ambient.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Admissibility of reflected auxiliary lists
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem reflect_involutive (y : PDE.Vec d) (h : ℝ) (ε : Fin d → SignType) :
    Function.Involutive (reflectPoint y h ε) := by
  intro x
  funext i
  by_cases hi : ε i = 0 <;> simp only [reflectPoint, hi, ite_true, ite_false] ; ring

private theorem reflect_abs_sub (y : PDE.Vec d) (h : ℝ) (ε : Fin d → SignType)
    (a b : PDE.Vec d) (i : Fin d) :
    |reflectPoint y h ε a i - reflectPoint y h ε b i| = |a i - b i| := by
  by_cases hi : ε i = 0
  · simp only [reflectPoint, hi, ite_true]
  · simp only [reflectPoint, hi, ite_false]
    rw [show 2 * y i + (ε i : ℝ) * h - a i - (2 * y i + (ε i : ℝ) * h - b i) =
      -(a i - b i) by ring, abs_neg]

private theorem reflect_mem_cube (y p x : PDE.Vec d) (h r : ℝ) (ε : Fin d → SignType) :
    reflectPoint y h ε x ∈ cube p r ↔ x ∈ cube (reflectPoint y h ε p) r := by
  simp only [cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
  constructor <;> intro hx i <;> specialize hx i <;>
    by_cases hi : ε i = 0 <;> simp only [reflectPoint, hi, ite_true, ite_false] at hx ⊢ <;>
    constructor <;> linarith only [hx.1, hx.2]

private theorem cube_margin {y a : PDE.Vec d} {h r : ℝ} (hr : 0 < r)
    (ha : eBall a r ⊆ cube y h) (i : Fin d) :
    y i - h / 2 + r ≤ a i ∧ a i ≤ y i + h / 2 - r := by
  have test (t : ℝ) (ht : |t| < r) :
      y i - h / 2 < a i + t ∧ a i + t < y i + h / 2 := by
    have hm : a + t • PDE.basisVec i ∈ eBall a r := by
      change PDE.vecEuclideanNorm (a + t • PDE.basisVec i - a) < r
      rw [add_sub_cancel_left, PDE.vecEuclideanNorm_smul, PDE.vecEuclideanNorm_basisVec, mul_one]
      exact ht
    simpa [PDE.basisVec] using (ha hm) i (Set.mem_univ i)
  obtain ⟨hl, hu⟩ := test 0 (by simpa using hr)
  constructor
  · by_contra! hf
    have he := test (y i - h / 2 - a i) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    linarith only [he.1]
  · by_contra! hf
    have he := test (y i + h / 2 - a i) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    linarith only [he.2]

private theorem reflect_coordinate_bounds (y a b : PDE.Vec d) (h r s : ℝ)
    (ε δ : Fin d → SignType) (i : Fin d)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : y i - h / 2 + r ≤ a i ∧ a i ≤ y i + h / 2 - r)
    (hb : y i - h / 2 + s ≤ b i ∧ b i ≤ y i + h / 2 - s) :
    (|a i - b i| ≤ |reflectPoint y h ε a i - reflectPoint y h δ b i|) ∧
    (ε i ≠ δ i → r + s ≤ |reflectPoint y h ε a i - reflectPoint y h δ b i|) := by
  by_cases he : ε i = δ i
  · have hre : reflectPoint y h δ b i = reflectPoint y h ε b i := by
      simp only [reflectPoint, he]
    rw [hre, reflect_abs_sub]
    exact ⟨le_rfl, fun hf => (hf he).elim⟩
  · have hh : r + r ≤ h := by linarith only [ha.1, ha.2]
    simp only [reflectPoint]
    revert he
    generalize ε i = e
    generalize δ i = f
    cases e <;> cases f <;> norm_num at *
    all_goals
      constructor
      · rw [abs_le']
        constructor
        all_goals
          first | (apply le_trans _ (le_abs_self _); linarith only [ha.1, ha.2, hb.1, hb.2, hh, hr, hs])
                | (apply le_trans _ (neg_le_abs _); linarith only [ha.1, ha.2, hb.1, hb.2, hh, hr, hs])
      · first | (apply le_trans _ (le_abs_self _); linarith only [ha.1, ha.2, hb.1, hb.2, hh, hr, hs])
              | (apply le_trans _ (neg_le_abs _); linarith only [ha.1, ha.2, hb.1, hb.2, hh, hr, hs])

private theorem reflect_isometry (y : PDE.Vec d) (h : ℝ) (ε : Fin d → SignType) :
    Isometry (reflectPoint y h ε) := by
  refine Isometry.of_dist_eq fun a b => le_antisymm ?_ ?_
  · exact (dist_pi_le_iff dist_nonneg).2 fun i => by
      rw [Real.dist_eq, reflect_abs_sub, ← Real.dist_eq]
      exact dist_le_pi_dist a b i
  · exact (dist_pi_le_iff dist_nonneg).2 fun i => by
      rw [Real.dist_eq, ← reflect_abs_sub y h ε a b i, ← Real.dist_eq]
      exact dist_le_pi_dist _ _ i

private theorem reflected_count {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {HQ : Set (Label d)} (hd : 3 ≤ d) (hc : LabelCountFive S HQ)
    (y : PDE.Vec d) (h : ℝ) (k : ℕ) (p : PDE.Vec d) :
    {β ∈ reflectedLabels y h HQ | β.generation = k ∧ β.center ∈ cube p (S.r k)}.encard ≤
      ((10 ^ d * (20 + S.capN (k + 3)) : ℕ) : ℕ∞) := by
  classical
  let T (ε : Fin d → SignType) : Set (Label d) :=
    {β ∈ HQ | β.generation = k ∧ β.center ∈ cube (reflectPoint y h ε p) (S.r k)}
  let U (ε : Fin d → SignType) := mapLabel (reflectPoint y h ε) '' T ε
  have hsub : {β ∈ reflectedLabels y h HQ | β.generation = k ∧ β.center ∈ cube p (S.r k)}
      ⊆ ⋃ ε, U ε := by
    rintro _ ⟨hm, hg, hp⟩
    obtain ⟨ε, β, hb, rfl⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨ε, β, ⟨hb, hg, (reflect_mem_cube y p β.center h _ ε).mp hp⟩, rfl⟩
  have hcSign : Fintype.card SignType = 3 := by decide
  have hcard : Fintype.card (Fin d → SignType) = 3 ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, hcSign]
  have hn : 5 * 3 ^ d ≤ 10 ^ d := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  calc
    _ ≤ (⋃ ε, U ε).encard := Set.encard_le_encard hsub
    _ ≤ ∑ ε, (U ε).encard := Set.encard_iUnion_le_of_fintype U
    _ ≤ ∑ _ε : Fin d → SignType, ((5 * (20 + S.capN (k + 3)) : ℕ) : ℕ∞) :=
      Finset.sum_le_sum fun ε _ =>
        (Set.encard_image_le _ _).trans (hc k (reflectPoint y h ε p))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      exact_mod_cast (show 3 ^ d * (5 * (20 + S.capN (k + 3))) ≤
        10 ^ d * (20 + S.capN (k + 3)) by
        rw [← mul_assoc, mul_comm (3 ^ d) 5]
        exact Nat.mul_le_mul_right _ hn)

private theorem reflected_admissible {K : DimensionalConstants d} {α : ℝ}
    (hd : 3 ≤ d) {S : ScaleParameters K α} {n : ℕ} {H HQ : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hQ : HQ ⊆ H)
    (y : PDE.Vec d) (h : ℝ) (hrSep : 0 < K.rSep)
    (hm : ∀ β ∈ HQ, eBall β.center (K.rSep * β.radius) ⊆ cube y h)
    (hc : LabelCountFive S HQ) :
    IsAdmissibleHierarchy S n (reflectedLabels y h HQ) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_, reflected_count hd hc y h⟩
  · intro _ hβ
    obtain ⟨ε, β, hb, rfl⟩ := Set.mem_iUnion.mp hβ
    exact hH.1.1 β (hQ hb)
  · intro W hW
    let T (ε : Fin d → SignType) :=
      {β ∈ H | β.center ∈ reflectPoint y h ε '' W}
    have hf (ε : Fin d → SignType) : (T ε).Finite :=
      hH.1.2 _ ((reflect_isometry y h ε).lipschitzWith.isBounded_image hW)
    refine (Set.finite_iUnion fun ε => (hf ε).image (mapLabel (reflectPoint y h ε))).subset ?_
    rintro _ ⟨hβ, hw⟩
    obtain ⟨ε, β, hb, rfl⟩ := Set.mem_iUnion.mp hβ
    exact Set.mem_iUnion.mpr ⟨ε, β,
      ⟨hQ hb, reflectPoint y h ε β.center, hw, reflect_involutive y h ε _⟩, rfl⟩
  · intro _ hβ _ hβ' hne hg
    obtain ⟨ε, a, ha, rfl⟩ := Set.mem_iUnion.mp hβ
    obtain ⟨δ, b, hb, rfl⟩ := Set.mem_iUnion.mp hβ'
    change K.rSep * (a.radius + b.radius) ≤
      PDE.vecEuclideanNorm (reflectPoint y h ε a.center - reflectPoint y h δ b.center)
    have haR := mul_pos hrSep (hH.1.1 a (hQ ha)).1
    have hbR := mul_pos hrSep (hH.1.1 b (hQ hb)).1
    have hcoord i := reflect_coordinate_bounds y a.center b.center h _ _ ε δ i
      haR.le hbR.le (cube_margin haR (hm a ha) i) (cube_margin hbR (hm b hb) i)
    by_cases hab : a = b
    · have he : ε ≠ δ := fun he => hne (by rw [hab, he])
      obtain ⟨i, hi⟩ : ∃ i, ε i ≠ δ i := by
        by_contra! hall
        exact he (funext hall)
      rw [mul_add]
      exact ((hcoord i).2 hi).trans (PDE.abs_apply_le_vecEuclideanNorm
        (reflectPoint y h ε a.center - reflectPoint y h δ b.center) i)
    · refine (hH.2.1 a (hQ ha) b (hQ hb) hab hg).trans ?_
      unfold PDE.vecEuclideanNorm
      apply Real.sqrt_le_sqrt
      rw [PDE.vecNormSq_eq_sum_sq, PDE.vecNormSq_eq_sum_sq]
      exact Finset.sum_le_sum fun i _ => (sq_le_sq).mpr (hcoord i).1
  · intro _ hβ
    obtain ⟨ε, β, hb, rfl⟩ := Set.mem_iUnion.mp hβ
    exact hH.2.2.1 β (hQ hb)

/-- **`l.closure`, admissibility** (Section 7). -/
theorem closure_admissible (hd : 3 ≤ d) :
    ForClosureLists d fun _ _ S n y h HQ =>
      IsAdmissibleHierarchy S n (reflectedLabels y h HQ) := by
  unfold ForClosureLists ForHierarchyScales EventuallyDim
  filter_upwards [] with γA
  filter_upwards [] with cEff
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with rSep hrSep
  filter_upwards [] with cShell
  filter_upwards [] with cB
  filter_upwards [] with cCap
  filter_upwards [] with cDep
  filter_upwards [] with c0
  intro K _ _ hk _ _ E _ _ _ α _ _
  unfold EventuallyScales
  filter_upwards [] with m
  filter_upwards [] with η
  intro S _ n H hH y h _ HQ hQ hm hc
  exact reflected_admissible hd hH hQ y h (hk ▸ hrSep) hm hc

end IsotropicDrift.Construction
