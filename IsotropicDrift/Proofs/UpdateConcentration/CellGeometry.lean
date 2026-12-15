/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.LatticePoint
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Geometry of the cell lattice of Section 11

Cells have centers `x₀ + H k`, `k ∈ ℤ^d`. This file records the facts used for the mass bound
`e.upd.mass` (Section 11): the number of centers near one center, the bounded overlap of the
enlarged cells `3/2 W`, and their inclusion in a ball of radius `3s`.
-/

public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace IsotropicDrift.UpdateConcentration

variable {d : ℕ}

/-- The number of cell centers within sup distance `δ ≥ 0` of one center. -/
theorem card_lattice_close_le {H δ : ℝ} (hH : 0 < H) (hδ : 0 ≤ δ) (x₀ : PDE.Vec d)
    (G : Finset (Fin d → ℤ)) (k₀ : Fin d → ℤ)
    (h : ∀ k ∈ G, ∀ i, |(x₀ + H • latticePoint k) i - (x₀ + H • latticePoint k₀) i| ≤ δ) :
    (G.card : ℝ) ≤ (2 * (δ / H) + 1) ^ d := by
  classical
  let q : ℤ := ⌊δ / H⌋
  have hq : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg hδ hH.le)
  have hsub : G ⊆ Fintype.piFinset (fun i => Finset.Icc (k₀ i - q) (k₀ i + q)) := by
    intro k hk
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi := h k hk i
    have he : (x₀ + H • latticePoint k) i - (x₀ + H • latticePoint k₀) i =
        H * ((k i - k₀ i : ℤ) : ℝ) := by
      simp only [latticePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub]
      ring
    rw [he, abs_mul, abs_of_pos hH, mul_comm, ← le_div_iff₀ hH, abs_le] at hi
    have h₁ : k i - k₀ i ≤ q := Int.le_floor.mpr hi.2
    have h₂ : -(k i - k₀ i) ≤ q := Int.le_floor.mpr (by
      rw [Int.cast_neg]
      linarith only [hi.1])
    omega
  have hcard (i : Fin d) :
      ((Finset.Icc (k₀ i - q) (k₀ i + q)).card : ℝ) ≤ 2 * (δ / H) + 1 := by
    have h' : (((Finset.Icc (k₀ i - q) (k₀ i + q)).card : ℤ) : ℝ) = 2 * (q : ℝ) + 1 := by
      rw [Int.card_Icc_of_le _ _ (by omega)]
      push_cast
      ring
    rw [Int.cast_natCast] at h'
    rw [h']
    linarith only [Int.floor_le (δ / H)]
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  rw [Fintype.card_piFinset, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hcard i).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin]

open scoped Classical in
/-- Each point lies in at most `2^d` of the enlarged cells `3/2 W`. -/
theorem card_filter_mem_cube_le {H : ℝ} (hH : 0 < H) (x₀ y : PDE.Vec d)
    (G : Finset (Fin d → ℤ)) :
    (G.filter fun k => y ∈ cube (x₀ + H • latticePoint k) (1.5 * H)).card ≤ 2 ^ d := by
  let t (i : Fin d) : ℝ := (y i - x₀ i) / H
  have hsub : (G.filter fun k => y ∈ cube (x₀ + H • latticePoint k) (1.5 * H)) ⊆
      Fintype.piFinset (fun i => Finset.Icc ⌈t i - 3 / 4⌉ (⌈t i - 3 / 4⌉ + 1)) := by
    intro k hk
    have hy := (mem_filter.mp hk).2
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi := hy i (Set.mem_univ i)
    simp only [latticePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at hi
    have h₁ : t i - 3 / 4 < k i := by
      have : t i < k i + 3 / 4 := by
        refine (div_lt_iff₀ hH).mpr ?_
        linarith only [hi.2]
      linarith only [this]
    have h₂ : (k i : ℝ) < t i + 3 / 4 := by
      have : (k i : ℝ) - 3 / 4 < t i := by
        refine (lt_div_iff₀ hH).mpr ?_
        linarith only [hi.1]
      linarith only [this]
    refine ⟨Int.ceil_le.mpr h₁.le, ?_⟩
    have h₃ : k i < ⌈t i - 3 / 4⌉ + 2 := by
      have h := Int.le_ceil (t i - 3 / 4)
      exact_mod_cast (show (k i : ℝ) < ⌈t i - 3 / 4⌉ + 2 by linarith only [h, h₂])
    omega
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Fintype.card_piFinset]
  have hcard (i : Fin d) :
      (Finset.Icc ⌈t i - 3 / 4⌉ (⌈t i - 3 / 4⌉ + 1)).card = 2 := by
    rw [Int.card_Icc]
    omega
  simp only [hcard, prod_const, card_univ, Fintype.card_fin]

/-- Sums over enlarged cells contained in `B` cost at most the overlap factor `2^d`. -/
theorem sum_setIntegral_cube_le {H : ℝ} (hH : 0 < H) (x₀ : PDE.Vec d)
    (G : Finset (Fin d → ℤ)) {B : Set (PDE.Vec d)}
    (hsub : ∀ k ∈ G, cube (x₀ + H • latticePoint k) (1.5 * H) ⊆ B)
    {g : PDE.Vec d → ℝ} (hg : IntegrableOn g B) (h0 : ∀ y, 0 ≤ g y) :
    ∑ k ∈ G, ∫ y in cube (x₀ + H • latticePoint k) (1.5 * H), g y ≤
      2 ^ d * ∫ y in B, g y := by
  classical
  let Q (k : Fin d → ℤ) := cube (x₀ + H • latticePoint k) (1.5 * H)
  have hQ (k : Fin d → ℤ) : MeasurableSet (Q k) :=
    (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  have hi (k : Fin d → ℤ) (hk : k ∈ G) : Integrable ((Q k).indicator g) (volume.restrict B) :=
    Integrable.indicator hg (hQ k)
  have he (k : Fin d → ℤ) (hk : k ∈ G) :
      ∫ y in Q k, g y = ∫ y in B, (Q k).indicator g y := by
    rw [setIntegral_indicator (hQ k), Set.inter_eq_right.mpr (hsub k hk)]
  rw [sum_congr rfl he, ← integral_finsetSum G hi, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum G hi) (hg.const_mul _) fun y => ?_
  have hsum : ∑ k ∈ G, (Q k).indicator g y = (G.filter fun k => y ∈ Q k).card * g y := by
    simp only [Set.indicator_apply]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hsum]
  refine mul_le_mul_of_nonneg_right ?_ (h0 y)
  have h := (Nat.cast_le (α := ℝ)).mpr (card_filter_mem_cube_le hH x₀ y G)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  dsimp only [Q]
  convert h

/-- `3/2 W ⊆ B_{3s}(x_{W₀})` for two cells whose centers are `s / (2 √d)`-close in sup
distance, when `2 √d H ≤ s` (Section 11). -/
theorem cube_subset_eBall_three {H s : ℝ} (hd : 0 < d) (hH : 0 < H)
    (hs : 2 * Real.sqrt d * H ≤ s) {x x₀ : PDE.Vec d}
    (hx : ∀ i, |x i - x₀ i| ≤ s / (2 * Real.sqrt d)) :
    cube x (1.5 * H) ⊆ eBall x₀ (3 * s) := by
  intro y hy
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hHs : H ≤ s / (2 * Real.sqrt d) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hs
  have hi (i : Fin d) : (y i - x₀ i) ^ 2 ≤ (2 * (s / Real.sqrt d)) ^ 2 := by
    have h := hy i (Set.mem_univ i)
    have h' := abs_le.mp (hx i)
    have he : s / (2 * Real.sqrt d) = s / Real.sqrt d / 2 := by ring
    have hq : 0 ≤ s / Real.sqrt d := by positivity
    rw [he] at h' hHs
    refine sq_le_sq' ?_ ?_
    · linarith only [h.1, h'.1, hHs, hq]
    · linarith only [h.2, h'.2, hHs, hq]
  have hsq : PDE.vecNormSq (y - x₀) ≤ (2 * s) ^ 2 := by
    unfold PDE.vecNormSq PDE.vecDot
    calc ∑ i, (y - x₀) i * (y - x₀) i
        ≤ ∑ _i : Fin d, (2 * (s / Real.sqrt d)) ^ 2 :=
          sum_le_sum fun i _ => by
            rw [← pow_two]
            exact hi i
      _ = (2 * s) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, div_pow,
            Real.sq_sqrt (Nat.cast_nonneg d)]
          have : (d : ℝ) ≠ 0 := by positivity
          field_simp
  have h : PDE.vecEuclideanNorm (y - x₀) ≤ 2 * s := by
    unfold PDE.vecEuclideanNorm
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  exact lt_of_le_of_lt h (by linarith only [hspos])

/-- The Euclidean ball is contained in the circumscribed cube. -/
theorem eBall_subset_cube_two (x : PDE.Vec d) (R : ℝ) : eBall x R ⊆ cube x (2 * R) := by
  intro y hy i _
  have h : |(y - x) i| ≤ PDE.vecEuclideanNorm (y - x) := by
    unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs, pow_two]
    exact single_le_sum (f := fun j => (y - x) j * (y - x) j)
      (fun j _ => mul_self_nonneg _) (mem_univ i)
  have h' := abs_lt.mp (lt_of_le_of_lt h hy)
  simp only [Pi.sub_apply] at h'
  exact ⟨by linarith only [h'.1], by linarith only [h'.2]⟩

/-- The volume of a ball of radius `R` is at most `(2R)^d`. -/
theorem volume_eBall_le (x : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
    volume (eBall x R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
  refine (measure_mono (eBall_subset_cube_two x R)).trans_eq ?_
  exact Foundations.PoincareForms.volume_cube x (by positivity)

end IsotropicDrift.UpdateConcentration

end
