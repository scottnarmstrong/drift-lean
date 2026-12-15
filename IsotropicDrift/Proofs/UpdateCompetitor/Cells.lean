/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitBumps
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The cell partition `π_W = π((· - x_W)/H)` (Section 11)

For a profile `π` satisfying `PartitionSpec` and cells with centres `x_W = c + H k`, `k ∈ ℤ^d`:
the partition identity `Σ_W π_W = 1`, the support inclusion `supp π_W ⊆ x_W + 1.4 H □₀`,
the overlap bound (at most `2^d` cells are active at a point), and the bounds
`|π_W| ≤ C`, `|∇π_W| ≤ C/H`, `|∇²π_W| ≤ C/H²` with `C` depending on `π` only.
-/

@[expose] public section

open Set PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-- The cell weight `π_W = π((· - x_W)/H)` of the cell with centre `x_W` (Section 11). -/
noncomputable def cmpCellWeight (π : Vec d → ℝ) (H : ℝ) (xW : Vec d) : Vec d → ℝ :=
  fun y => π (H⁻¹ • (y - xW))

theorem contDiff_cmpCellWeight {π : Vec d → ℝ} (hπ : PartitionSpec π) (H : ℝ) (xW : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (cmpCellWeight π H xW) :=
  hπ.1.comp ((contDiff_id.sub contDiff_const).const_smul H⁻¹)

private theorem cmp_mem_cube_iff {c y : Vec d} {R : ℝ} :
    y ∈ cube c R ↔ ∀ i, |y i - c i| < R / 2 := by
  simp only [cube, mem_univ_pi, mem_Ioo, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

/-- The cube of `Frozen/Defs/Cube` by its coordinates. -/
theorem cmp_mem_cube {c y : Vec d} {R : ℝ} : y ∈ cube c R ↔ ∀ i, |y i - c i| < R / 2 :=
  cmp_mem_cube_iff

/-- `π_W ≠ 0` only on `x_W + 1.4 H □₀`. -/
theorem mem_cube_of_cmpCellWeight_ne_zero {π : Vec d → ℝ} (hπ : PartitionSpec π) {H : ℝ}
    (hH : 0 < H) {xW y : Vec d} (hy : cmpCellWeight π H xW y ≠ 0) :
    y ∈ cube xW (1.4 * H) := by
  have h : H⁻¹ • (y - xW) ∈ cube (0 : Vec d) 1.4 :=
    hπ.2.2.1 (subset_tsupport _ hy)
  rw [cmp_mem_cube] at h ⊢
  intro i
  have hi := h i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, sub_zero, abs_mul,
    abs_inv, abs_of_pos hH] at hi
  rw [inv_mul_lt_iff₀ hH] at hi
  linarith only [hi]

/-- The support of `π_W` lies in `x_W + 1.4 H □₀` (Section 11). -/
theorem tsupport_cmpCellWeight_subset {π : Vec d → ℝ} (hπ : PartitionSpec π) {H : ℝ}
    (hH : 0 < H) (xW : Vec d) : tsupport (cmpCellWeight π H xW) ⊆ cube xW (1.4 * H) := by
  have hc : Continuous fun y : Vec d => H⁻¹ • (y - xW) := by fun_prop
  have h : tsupport (cmpCellWeight π H xW) ⊆
      (fun y : Vec d => H⁻¹ • (y - xW)) ⁻¹' tsupport π := tsupport_comp_subset_preimage π hc
  intro y hy
  have h' := hπ.2.2.1 (h hy)
  rw [cmp_mem_cube] at h' ⊢
  intro i
  have hi := h' i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, sub_zero, abs_mul,
    abs_inv, abs_of_pos hH] at hi
  rw [inv_mul_lt_iff₀ hH] at hi
  linarith only [hi]

private theorem cmp_closedCube_compact (c : Vec d) (r : ℝ) :
    IsCompact (Set.pi univ fun i => Icc (c i - r) (c i + r)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem hasCompactSupport_cmpCellWeight {π : Vec d → ℝ} (hπ : PartitionSpec π) {H : ℝ}
    (hH : 0 < H) (xW : Vec d) : HasCompactSupport (cmpCellWeight π H xW) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (cmp_closedCube_compact xW (1.4 * H / 2)) fun y hy => ?_
  have h := cmp_mem_cube.mp (mem_cube_of_cmpCellWeight_ne_zero hπ hH hy)
  refine mem_univ_pi.mpr fun i => ?_
  have hi := abs_lt.mp (h i)
  exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

/-- **The partition identity** `Σ_{W} π_W = 1` for the cells `x_W = c + H k` (Section 11). -/
theorem finsum_cmpCellWeight_eq_one {π : Vec d → ℝ} (hπ : PartitionSpec π) {H : ℝ}
    (hH : 0 < H) (c y : Vec d) :
    ∑ᶠ k : Fin d → ℤ, cmpCellWeight π H (c + H • latticePoint k) y = 1 := by
  rw [← hπ.2.2.2 (H⁻¹ • (y - c))]
  refine finsum_congr fun k => ?_
  unfold cmpCellWeight
  congr 1
  rw [sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ hH.ne']

/-- The cells which can be active at `y`: two consecutive integers in each coordinate. -/
noncomputable def cmpNearCells (H : ℝ) (c y : Vec d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i =>
    {⌊(y i - c i) / H - 0.7⌋ + 1, ⌊(y i - c i) / H - 0.7⌋ + 2}

theorem card_cmpNearCells_le (H : ℝ) (c y : Vec d) : (cmpNearCells H c y).card ≤ 2 ^ d := by
  unfold cmpNearCells
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_pow_card _ _ 2 fun i _ => Finset.card_le_two).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]

/-- Every cell with `π_W(y) ≠ 0` belongs to `cmpNearCells`. -/
theorem mem_cmpNearCells_of_ne_zero {π : Vec d → ℝ} (hπ : PartitionSpec π) {H : ℝ}
    (hH : 0 < H) {c y : Vec d} {k : Fin d → ℤ}
    (hk : cmpCellWeight π H (c + H • latticePoint k) y ≠ 0) : k ∈ cmpNearCells H c y := by
  unfold cmpNearCells
  rw [Fintype.mem_piFinset]
  intro i
  have h := cmp_mem_cube.mp (mem_cube_of_cmpCellWeight_ne_zero hπ hH hk) i
  have he : y i - (c + H • latticePoint k) i = (y i - c i) - H * (k i : ℝ) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticePoint]
    ring
  rw [he] at h
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  set a := (y i - c i) / H with ha
  have haH : a * H = y i - c i := div_mul_cancel₀ _ hH.ne'
  have hlo : a - 0.7 < (k i : ℝ) := by
    refine lt_of_mul_lt_mul_right ?_ hH.le
    nlinarith only [h2, haH]
  have hhi : (k i : ℝ) < a + 0.7 := by
    refine lt_of_mul_lt_mul_right ?_ hH.le
    nlinarith only [h1, haH]
  have hf1 := Int.floor_le (a - 0.7)
  have hf2 := Int.lt_floor_add_one (a - 0.7)
  have h3 : ⌊a - 0.7⌋ < k i := Int.floor_lt.mpr hlo
  have h4 : k i < ⌊a - 0.7⌋ + 3 := by
    have : (k i : ℝ) < (⌊a - 0.7⌋ : ℝ) + 3 := by linarith only [hhi, hf2]
    exact_mod_cast this
  rw [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The profile and its first and second partial derivatives are bounded. -/
theorem exists_cmpProfile_bound {π : Vec d → ℝ} (hπ : PartitionSpec π) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x, |π x| ≤ C) ∧ (∀ x, ‖fderiv ℝ π x‖ ≤ C) ∧
      ∀ i j : Fin d, ∀ x,
        |fderiv ℝ (fun z => fderiv ℝ π z (basisVec i)) x (basisVec j)| ≤ C := by
  have hcs : HasCompactSupport π := by
    refine HasCompactSupport.of_support_subset_isCompact
      (cmp_closedCube_compact (0 : Vec d) (1.4 / 2)) fun y hy => ?_
    have h := cmp_mem_cube.mp (hπ.2.2.1 (subset_tsupport _ hy))
    refine mem_univ_pi.mpr fun i => ?_
    have hi := abs_lt.mp (h i)
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  have h1 (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ π z (basisVec i)) :=
    (hπ.1.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  have h2 (i j : Fin d) : Continuous fun x =>
      fderiv ℝ (fun z => fderiv ℝ π z (basisVec i)) x (basisVec j) :=
    (((h1 i).fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_top)).clm_apply
      contDiff_const).continuous
  obtain ⟨C0, h0⟩ := hπ.1.continuous.bounded_above_of_compact_support hcs
  obtain ⟨C1, h1'⟩ := (hπ.1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv ℝ)
  have hb (q : Fin d × Fin d) : ∃ B, ∀ x,
      ‖fderiv ℝ (fun z => fderiv ℝ π z (basisVec q.1)) x (basisVec q.2)‖ ≤ B :=
    (h2 q.1 q.2).bounded_above_of_compact_support
      ((hcs.fderiv_apply ℝ (basisVec q.1)).fderiv_apply ℝ (basisVec q.2))
  choose B hB using hb
  have hB0 (q : Fin d × Fin d) : 0 ≤ B q := (norm_nonneg _).trans (hB q 0)
  have hS : 0 ≤ ∑ q, B q := Finset.sum_nonneg fun q _ => hB0 q
  refine ⟨|C0| + |C1| + ∑ q, B q, by positivity, fun x => ?_, fun x => ?_, fun i j x => ?_⟩
  · rw [← Real.norm_eq_abs]
    linarith only [(h0 x).trans (le_abs_self C0), abs_nonneg C1, hS]
  · linarith only [(h1' x).trans (le_abs_self C1), abs_nonneg C0, hS]
  · have h := Finset.single_le_sum (fun q _ => hB0 q) (Finset.mem_univ (i, j))
    rw [← Real.norm_eq_abs]
    linarith only [(hB (i, j) x).trans h, abs_nonneg C0, abs_nonneg C1]

private theorem cmp_fderiv_comp_affine {f : Vec d → ℝ} (hf : Differentiable ℝ f) (a : ℝ)
    (xW y : Vec d) :
    fderiv ℝ (fun z => f (a • (z - xW))) y = a • fderiv ℝ f (a • (y - xW)) := by
  have hg : HasFDerivAt (fun z : Vec d => a • (z - xW))
      (a • ContinuousLinearMap.id ℝ (Vec d)) y :=
    ((hasFDerivAt_id y).sub_const xW).const_smul a
  have h : HasFDerivAt (fun z => f (a • (z - xW)))
      ((fderiv ℝ f (a • (y - xW))).comp (a • ContinuousLinearMap.id ℝ (Vec d))) y :=
    (hf (a • (y - xW))).hasFDerivAt.comp y hg
  rw [h.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

/-- **The bounds of the cell partition** (Section 11, `|∇π| + |∇²π| ≤ C`): the constant depends
on the profile only. The second derivative is bounded entry by entry. -/
theorem exists_cmpCellWeight_bounds {π : Vec d → ℝ} (hπ : PartitionSpec π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∀ xW y : Vec d,
      |cmpCellWeight π H xW y| ≤ C ∧
      ‖fderiv ℝ (cmpCellWeight π H xW) y‖ ≤ C / H ∧
      ∀ i j : Fin d, |fderiv ℝ (fun z => fderiv ℝ (cmpCellWeight π H xW) z (basisVec i)) y
        (basisVec j)| ≤ C / H ^ 2 := by
  obtain ⟨C, hC, h0, h1, h2⟩ := exists_cmpProfile_bound hπ
  refine ⟨C, hC, fun H hH xW y => ?_⟩
  have hd : Differentiable ℝ π := hπ.1.differentiable (by simp)
  have he (z : Vec d) : fderiv ℝ (cmpCellWeight π H xW) z =
      H⁻¹ • fderiv ℝ π (H⁻¹ • (z - xW)) := cmp_fderiv_comp_affine hd H⁻¹ xW z
  refine ⟨h0 _, ?_, fun i j => ?_⟩
  · rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hH.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (h1 _) (inv_nonneg.mpr hH.le)
  · have hdi : Differentiable ℝ fun z => fderiv ℝ π z (basisVec i) :=
      ((hπ.1.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_top)).clm_apply
        contDiff_const).differentiable (by simp)
    have hfun : (fun z => fderiv ℝ (cmpCellWeight π H xW) z (basisVec i)) =
        fun z => H⁻¹ * fderiv ℝ π (H⁻¹ • (z - xW)) (basisVec i) := by
      funext z
      rw [he]
      rfl
    have haff : Differentiable ℝ fun z : Vec d =>
        fderiv ℝ π (H⁻¹ • (z - xW)) (basisVec i) :=
      hdi.comp ((differentiable_id.sub_const xW).const_smul H⁻¹)
    rw [hfun, fderiv_const_mul (haff y),
      cmp_fderiv_comp_affine (f := fun z => fderiv ℝ π z (basisVec i)) hdi H⁻¹ xW y]
    have hval : (H⁻¹ • H⁻¹ • fderiv ℝ (fun z => fderiv ℝ π z (basisVec i))
        (H⁻¹ • (y - xW))) (basisVec j) = H⁻¹ * (H⁻¹ *
          fderiv ℝ (fun z => fderiv ℝ π z (basisVec i)) (H⁻¹ • (y - xW)) (basisVec j)) := rfl
    rw [hval, abs_mul, abs_mul, abs_inv, abs_of_pos hH,
      show C / H ^ 2 = H⁻¹ * (H⁻¹ * C) by field_simp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h2 _ _ _) (inv_nonneg.mpr hH.le)) (inv_nonneg.mpr hH.le)

/-- `π_W` is Euclidean-Lipschitz with constant `C/H`; `C` depends on the profile only. -/
theorem exists_cmpCellWeight_eucLip {π : Vec d → ℝ} (hπ : PartitionSpec π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∀ xW : Vec d,
      EucLip (C / H) (cmpCellWeight π H xW) ∧ ∀ y, |cmpCellWeight π H xW y| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_cmpCellWeight_bounds hπ
  refine ⟨C, hC, fun H hH xW => ⟨?_, fun y => (h H hH xW y).1⟩⟩
  refine EucLip.of_norm (div_nonneg hC hH.le) fun x y => ?_
  have hd : Differentiable ℝ (cmpCellWeight π H xW) :=
    (contDiff_cmpCellWeight hπ H xW).differentiable (by simp)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
    (f := cmpCellWeight π H xW) (C := C / H) (fun z _ => hd z)
    (fun z _ => (h H hH xW z).2.1) convex_univ (mem_univ y) (mem_univ x)
  rwa [Real.norm_eq_abs] at this

/-- `Σ_W |π_W(y)| ≤ 2^d C` over any finite set of cells. -/
theorem sum_abs_cmpCellWeight_le {π : Vec d → ℝ} (hπ : PartitionSpec π) {H C : ℝ}
    (hH : 0 < H) (hC : ∀ x, |π x| ≤ C) (c y : Vec d) (t : Finset (Fin d → ℤ)) :
    ∑ k ∈ t, |cmpCellWeight π H (c + H • latticePoint k) y| ≤ 2 ^ d * C := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [← Finset.sum_filter_of_ne (s := t)
    (p := fun k => k ∈ cmpNearCells H c y) fun k _ hk =>
      mem_cmpNearCells_of_ne_zero hπ hH (abs_ne_zero.mp hk)]
  refine (Finset.sum_le_card_nsmul _ _ C fun k _ => hC _).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hC0
  have h : (t.filter fun k => k ∈ cmpNearCells H c y).card ≤ 2 ^ d :=
    (Finset.card_le_card fun k hk => (Finset.mem_filter.mp hk).2).trans
      (card_cmpNearCells_le H c y)
  exact_mod_cast h

end IsotropicDrift.UpdateCompetitor
