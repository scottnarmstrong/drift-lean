/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.StripGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Counting integer phases of the face strips

The coordinates of the grid origin range over the integers from zero
through `l - 1`, as in Section 11.
-/

public section

open Set PDE MeasureTheory
open scoped Finset
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

/-- All coordinate strips of the lattice grid, including planes that do
not meet a retained cube. -/
@[expose] def gridFaceStrip {d : ℕ} (y : Fin d → ℤ) (l s : ℝ) : Set (Vec d) :=
  {x | ∃ i : Fin d, ∃ k : ℤ, |x i - (y i + l * k + l / 2)| < s}

/-- Every face-strip point of a grid cube lies in a coordinate strip of
the same grid (Section 11). -/
theorem faceStrip_subset_gridFaceStrip {d : ℕ} (y z : Fin d → ℤ) {l s : ℝ} (hl : 0 < l) :
    faceStrip (cube (latticePoint y + l • latticePoint z) l) s ⊆ gridFaceStrip y l s := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
  obtain ⟨i, hi⟩ := exists_coordinate_of_mem_frontier_cube hl hb
  have hxi : |x i - b i| < s := by
    apply (norm_le_pi_norm (x - b) i).trans_lt
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hxb
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · refine ⟨z i - 1, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticePoint] at hi
    rw [← show b i = (y i : ℝ) + l * ((z i - 1 : ℤ) : ℝ) + l / 2 by
      rw [hi, Int.cast_sub, Int.cast_one]
      ring]
    exact hxi
  · refine ⟨z i, ?_⟩
    exact hi ▸ hxi

/-- The grid-coordinate strip is open. -/
theorem isOpen_gridFaceStrip {d : ℕ} (y : Fin d → ℤ) (l s : ℝ) :
    IsOpen (gridFaceStrip y l s) := by
  let O (i : Fin d) (k : ℤ) := {x : Vec d | |x i - (y i + l * k + l / 2)| < s}
  have he : gridFaceStrip y l s = ⋃ i, ⋃ k, O i k := by
    ext x
    simp only [gridFaceStrip, mem_ofPred_eq, mem_iUnion, O]
  rw [he]
  exact isOpen_iUnion fun i => isOpen_iUnion fun k =>
    isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const

private noncomputable def residue {l : ℕ} (hl : 0 < l) (z : ℤ) : Fin l :=
  ⟨(z % (l : ℤ)).toNat, by
    have hp : (0 : ℤ) < l := by exact_mod_cast hl
    have ha := Int.emod_nonneg z hp.ne'
    have hb := Int.emod_lt_of_pos z hp
    omega⟩

private theorem residue_phase {l : ℕ} (hl : 0 < l) (a : Fin l) (k : ℤ) :
    residue hl ((a.val : ℤ) + (l : ℤ) * k) = a := by
  apply Fin.ext
  change ((a.val + (l : ℤ) * k) % (l : ℤ)).toNat = a.val
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private theorem card_coordinate_phases {l : ℕ} (hl : 0 < l) (x s : ℝ) (hs : 0 ≤ s)
    (a : Finset (Fin l)) (ha : ∀ j ∈ a, ∃ k : ℤ, |x - ((j.val : ℝ) + l * k + l / 2)| < s) :
    (a.card : ℝ) ≤ 2 * s + 2 := by
  classical
  let A := x - s - (l : ℝ) / 2
  let B := x + s - (l : ℝ) / 2
  let Z : Finset ℤ := Finset.Icc ⌊A⌋ ⌊B⌋
  have hsub : a ⊆ Z.image (residue hl) := by
    intro j hj
    obtain ⟨k, hk⟩ := ha j hj
    let z : ℤ := (j.val : ℤ) + (l : ℤ) * k
    refine Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ?_, residue_phase hl j k⟩
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hk
    have hz : (z : ℝ) = (j.val : ℝ) + (l : ℝ) * k := by push_cast [z]; rfl
    have hAz : A ≤ z := by
      rw [hz]
      dsimp only [A]
      linarith only [hhi]
    have hzB : (z : ℝ) ≤ B := by
      rw [hz]
      dsimp only [B]
      linarith only [hlo]
    exact ⟨Int.floor_le_iff.mpr (by linarith only [hAz]), Int.le_floor.mpr hzB⟩
  have hcard : (a.card : ℝ) ≤ (Z.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  refine hcard.trans ?_
  have hAB : A ≤ B := by dsimp only [A, B]; linarith only [hs]
  have hz : (Z.card : ℤ) = ⌊B⌋ + 1 - ⌊A⌋ :=
    Int.card_Icc_of_le _ _ ((Int.floor_mono hAB).trans (by omega))
  have hz' : (Z.card : ℝ) = (⌊B⌋ : ℝ) + 1 - (⌊A⌋ : ℝ) := by exact_mod_cast hz
  rw [hz']
  have hBa := Int.floor_le B
  have hAa := Int.lt_floor_add_one A
  dsimp only [A, B] at hBa hAa
  linarith only [hBa, hAa]

private theorem card_phase_coord {n l : ℕ} (i : Fin (n + 1)) (a : Finset (Fin l)) :
    #{y ∈ (Finset.univ : Finset (Fin (n + 1) → Fin l)) | y i ∈ a} =
      a.card * l ^ n := by
  classical
  let A := {y ∈ (Finset.univ : Finset (Fin (n + 1) → Fin l)) | y i ∈ a}
  have h : A = (a ×ˢ (Finset.univ : Finset (Fin n → Fin l))).map
      (i.insertNthEquiv (fun _ => Fin l)).toEmbedding := by
    ext y
    constructor
    · intro hy
      apply Finset.mem_map.mpr
      refine ⟨(y i, i.removeNth y), Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp hy).2, Finset.mem_univ _⟩, ?_⟩
      exact Fin.insertNth_self_removeNth i y
    · intro hy
      obtain ⟨⟨j, z⟩, hj, he⟩ := Finset.mem_map.mp hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← he]
      change Fin.insertNth (α := fun _ => Fin l) i j z i ∈ a
      rw [Fin.insertNth_apply_same]
      exact (Finset.mem_product.mp hj).1
  rw [show #{y ∈ (Finset.univ : Finset (Fin (n + 1) → Fin l)) | y i ∈ a} = A.card from rfl,
    h, Finset.card_map, Finset.card_product]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private theorem sum_gridFaceStrip_indicator_le {n l : ℕ} (hl : 0 < l)
    (x : Vec (n + 1)) {s : ℝ} (hs : 0 ≤ s) :
    (∑ y : Fin (n + 1) → Fin l,
        (gridFaceStrip (fun i => (y i).val) l s).indicator (fun _ => (1 : ℝ)) x) ≤
      (n + 1 : ℝ) * (2 * s + 2) * (l : ℝ) ^ n := by
  classical
  let K (i : Fin (n + 1)) : Finset (Fin l) := Finset.univ.filter
    fun j => ∃ k : ℤ, |x i - ((j.val : ℝ) + l * k + l / 2)| < s
  let A := (Finset.univ : Finset (Fin (n + 1) → Fin l)).filter
    fun y => x ∈ gridFaceStrip (fun i => (y i).val) l s
  let B (i : Fin (n + 1)) := (Finset.univ : Finset (Fin (n + 1) → Fin l)).filter
    fun y => y i ∈ K i
  have he : A = Finset.univ.biUnion B := by
    ext y
    simp only [A, B, K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      gridFaceStrip, mem_ofPred_eq, Int.cast_natCast]
  have hcard : (A.card : ℝ) ≤ ∑ i, ((B i).card : ℝ) := by
    exact_mod_cast (show A.card ≤ ∑ i, (B i).card by rw [he]; exact Finset.card_biUnion_le)
  have hsumeq : (∑ y : Fin (n + 1) → Fin l,
      (gridFaceStrip (fun i => (y i).val) l s).indicator (fun _ => (1 : ℝ)) x) = A.card := by
    rw [show (fun y : Fin (n + 1) → Fin l =>
      (gridFaceStrip (fun i => (y i).val) l s).indicator (fun _ => (1 : ℝ)) x) =
      fun y => if x ∈ gridFaceStrip (fun i => (y i).val) l s then 1 else 0 from
        funext fun _ => indicator_apply _ _ _]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, A]
  rw [hsumeq]
  refine hcard.trans ?_
  calc
    _ ≤ ∑ _i : Fin (n + 1), (2 * s + 2) * (l : ℝ) ^ n := by
      apply Finset.sum_le_sum
      intro i _
      have hK := card_coordinate_phases hl (x i) s hs (K i)
        (fun j hj => (Finset.mem_filter.mp hj).2)
      rw [show (B i).card = (K i).card * l ^ n from card_phase_coord i (K i)]
      push_cast
      exact mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_assoc]

/-- A single integer phase has small measure in the union of grid face
strips. The count is relative to the entire finite measure, as in Section 11. -/
theorem exists_integer_phase_gridFaceStrip_le {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s) :
    ∃ y : Fin d → Fin l,
      μ.real (gridFaceStrip (fun i => (y i).val) l s) ≤
        ((d : ℝ) * (2 * s + 2) / (l : ℝ)) * μ.real univ := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let S (y : Fin (n + 1) → Fin l) := gridFaceStrip (fun i => (y i).val) l s
  let f (y : Fin (n + 1) → Fin l) := (S y).indicator (fun _ => (1 : ℝ))
  let C := (n + 1 : ℝ) * (2 * s + 2)
  have hS (y : Fin (n + 1) → Fin l) : MeasurableSet (S y) :=
    (isOpen_gridFaceStrip _ _ _).measurableSet
  have hfi (y : Fin (n + 1) → Fin l) : Integrable (f y) μ :=
    (integrable_const _).indicator (hS y)
  have hEq (y : Fin (n + 1) → Fin l) : ∫ x, f y x ∂μ = μ.real (S y) := by
    change ∫ x, (S y).indicator (fun _ => (1 : ℝ)) x ∂μ = _
    rw [integral_indicator (hS y), setIntegral_const, smul_eq_mul, mul_one]
  have hAvg :
      ∑ y, μ.real (S y) ≤ (C * (l : ℝ) ^ n) * μ.real univ := by
    simp only [← hEq, ← integral_finsetSum _ (fun y _ => hfi y)]
    rw [mul_comm (C * (l : ℝ) ^ n), ← smul_eq_mul, ← integral_const]
    refine integral_mono (integrable_finsetSum _ fun y _ => hfi y) (integrable_const _) ?_
    exact fun x => sum_gridFaceStrip_indicator_le hl x hs
  by_contra! h
  have hlt : (∑ _y : Fin (n + 1) → Fin l, (C / (l : ℝ)) * μ.real univ) <
      ∑ y, μ.real (S y) := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun y _ => ?_
    · exact ⟨fun _ => ⟨0, hl⟩, Finset.mem_univ _⟩
    · simpa only [S, C, Nat.cast_add, Nat.cast_one] using h y
  have hleft : (∑ _y : Fin (n + 1) → Fin l, (C / (l : ℝ)) * μ.real univ) =
      (C * (l : ℝ) ^ n) * μ.real univ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [pow_succ]
    have hp : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
    field_simp
  exact (not_lt_of_ge hAvg) (hleft ▸ hlt)

end IsotropicDrift.Foundations.ConstitutiveCore
