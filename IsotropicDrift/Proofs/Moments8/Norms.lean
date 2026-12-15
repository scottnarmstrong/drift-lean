/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Proofs.Moments6.Shift
public import IsotropicDrift.Proofs.Moments7.DriftSummands
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Proofs.Dirichlet.Finite
import IsotropicDrift.Proofs.Moments8.Tiles
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The norms of the tree of comparisons for the drift of a realization (Section 14)

The abstract norms of `Proofs/Moments6` for the fields of a realization:

* `mom8G F S ω j U = ‖Δ_j‖_{L̲^{2d}(4U)}`, `Δ_j = b_{m_{j+1}} - b_{m_j}`;
* `mom8Dbeta F S ω b U = ‖b_{m_b} - b_{m_h}‖_{L̲^{2d}(4U)}`, `h = i - 1` for a cube `U` of
  level `i`;
* `mom8Beta0 F S ω U = ‖b_{m_0}‖_{L̲^{2d}(4U)}`;
* `mom8Psi F S ω b h u = ∑_{j = h}^{b-1} r_h ‖Δ_j‖_{L̲^{2d}(4u)}`, `u` the cell of level `h` with
  index `u`.

On the realization space (`b_m ∈ L^{2d}_loc`):

* `mom8_overlap` (Section 14): "The cubes `4u`, `u ⊆ 2.6U`, lie in `4U` and overlap at
  most `4^d` times, so the `ℓ^{2d}` norm of `u ↦ r ‖Δ_j‖_{L̲^{2d}(4u)}` is at most
  `2 r L_U^{1/2} ‖Δ_j‖_{L̲^{2d}(4U)}`", over the cells of `5/2 U` as `transfer_step` consumes it
  (the factor `r` is common to both sides);
* `mom8_triangle` (Section 14): `‖b_{m_b} - b_{m_h}‖ ≤ ∑_{j ≥ h} ‖Δ_j‖`.
-/

public section

open MeasureTheory Set Finset PDE IsotropicDrift.DriftLimit
open scoped ENNReal

namespace IsotropicDrift.Moments8

open IsotropicDrift.Moments7 IsotropicDrift.Construction IsotropicDrift.Proofs.Moments6

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `G j U = ‖Δ_j‖_{L̲^{2d}(4U)}`. -/
@[expose] noncomputable def mom8G (F : Frame d) (S : ScaleParameters K α) (ω : Realization d)
    (j : ℕ) (U : LCube d) : ℝ :=
  mom7Norm (F.cx U) (4 * F.side U) (mom7Delta S ω j)

/-- `Dβ U = ‖b_{m_b} - b_{m_h}‖_{L̲^{2d}(4U)}` with `h = i - 1`, `i` the level of `U`. -/
@[expose] noncomputable def mom8Dbeta (F : Frame d) (S : ScaleParameters K α) (ω : Realization d)
    (b : ℕ) (U : LCube d) : ℝ :=
  mom7Norm (F.cx U) (4 * F.side U) fun y => ω.b (S.m b) y - ω.b (S.m (U.lev - 1)) y

/-- `β0 U = ‖b_{m_0}‖_{L̲^{2d}(4U)}`. -/
@[expose] noncomputable def mom8Beta0 (F : Frame d) (S : ScaleParameters K α) (ω : Realization d)
    (U : LCube d) : ℝ :=
  mom7Norm (F.cx U) (4 * F.side U) (ω.b (S.m 0))

/-- `ψ h u = ∑_{j = h}^{b-1} r_h ‖Δ_j‖_{L̲^{2d}(4u)}` for the cell `u` of level `h`. -/
@[expose] noncomputable def mom8Psi (F : Frame d) (S : ScaleParameters K α) (ω : Realization d)
    (b h : ℕ) (u : Fin d → ℤ) : ℝ :=
  ∑ j ∈ Finset.Ico h b, F.r h * mom8G F S ω j (F.cellCube h u)

/-- The norms are nonnegative. -/
theorem mom8_G_nonneg (F : Frame d) (S : ScaleParameters K α) (ω : Realization d) (j : ℕ)
    (U : LCube d) : 0 ≤ mom8G F S ω j U :=
  ENNReal.toReal_nonneg

/-- On a cell of level `h`, `G j` is the norm over the cube of side `4 r_h` about `r_h u`. -/
theorem mom8_G_cellCube (F : Frame d) (S : ScaleParameters K α) (ω : Realization d) {h : ℕ}
    (hF : F.r h = S.r h) (j : ℕ) (u : Fin d → ℤ) :
    mom8G F S ω j (F.cellCube h u) =
      mom7Norm (S.r h • latticePoint u) (4 * S.r h) (mom7Delta S ω j) := by
  have hc : F.cx (F.cellCube h u) = S.r h • latticePoint u := by
    funext k
    rw [F.cx_cellCube, hF]
    rfl
  rw [mom8G, hc, F.side_cellCube, hF]

/-- On a cell of level `0`, `β0` is the base norm of `Φ`. -/
theorem mom8_beta0_cellCube (F : Frame d) (S : ScaleParameters K α) (ω : Realization d)
    (hF : F.r 0 = S.r 0) (u : Fin d → ℤ) :
    mom8Beta0 F S ω (F.cellCube 0 u) =
      mom7Norm (S.r 0 • latticePoint u) (4 * S.r 0) (ω.b (S.m 0)) := by
  have hc : F.cx (F.cellCube 0 u) = S.r 0 • latticePoint u := by
    funext k
    rw [F.cx_cellCube, hF]
    rfl
  rw [mom8Beta0, hc, F.side_cellCube, hF]

section realization

variable {Lam : ℝ} {ω : Realization d}

/-- The components of every `b_m` of a realization are `L^{2d}` on every cube. -/
private theorem mom8_memLp_b (hω : InRealizationSpace Lam ω) (x : Vec d) (s : ℝ) (m : ℕ)
    (i : Fin d) : MemLp (fun y => ω.b m y i) (2 * d : ℕ) (volume.restrict (cube x s)) := by
  have hUb : Bornology.IsBounded (cube x s) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
  exact (hω.2.2 m _ hUb.isCompact_closure i).mono_measure
    (Measure.restrict_mono_set volume subset_closure)

private theorem mom8_memLp_diff (hω : InRealizationSpace Lam ω) (x : Vec d) (s : ℝ) (m m' : ℕ) :
    MemLp (fun y => vecEuclideanNorm (ω.b m' y - ω.b m y)) (2 * d : ℕ)
      (volume.restrict (cube x s)) :=
  Foundations.RoughGradient.memLp_vecEuclideanNorm
    (G := fun y => ω.b m' y - ω.b m y)
    fun i => (mom8_memLp_b hω x s m' i).sub (mom8_memLp_b hω x s m i)

/-- The norm of a difference of the drifts of a realization on a cube is finite. -/
theorem mom8_avgLpNorm_diff_ne_top (hω : InRealizationSpace Lam ω) (x : Vec d) {s : ℝ}
    (hs : 0 < s) (m m' : ℕ) :
    avgLpNorm (2 * d : ℕ) (cube x s) (fun y => vecEuclideanNorm (ω.b m' y - ω.b m y)) ≠ ⊤ :=
  Proofs.Dirichlet.avgLpNorm_ne_top_of_memLp x hs (mom8_memLp_diff hω x s m m')

/-- **The triangle inequality** `‖b_{m_n} - b_{m_h}‖ ≤ ∑_{j = h}^{n-1} ‖Δ_j‖` on a cube
(Section 14). -/
theorem mom8_norm_telescope (hd : 0 < d) (S : ScaleParameters K α)
    (hω : InRealizationSpace Lam ω) (x : Vec d) {s : ℝ} (hs : 0 < s) {h n : ℕ} (hhn : h ≤ n) :
    mom7Norm x s (fun y => ω.b (S.m n) y - ω.b (S.m h) y) ≤
      ∑ j ∈ Finset.Ico h n, mom7Norm x s (mom7Delta S ω j) := by
  have hfin (j : ℕ) : avgLpNorm (2 * d : ℕ) (cube x s)
      (fun y => vecEuclideanNorm (mom7Delta S ω j y)) ≠ ⊤ :=
    mom8_avgLpNorm_diff_ne_top hω x hs (S.m j) (S.m (j + 1))
  have hsumfin : ∑ j ∈ Finset.Ico h n, avgLpNorm (2 * d : ℕ) (cube x s)
      (fun y => vecEuclideanNorm (mom7Delta S ω j y)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => hfin j
  have hle : avgLpNorm (2 * d : ℕ) (cube x s)
        (fun y => vecEuclideanNorm (ω.b (S.m n) y - ω.b (S.m h) y)) ≤
      ∑ j ∈ Finset.Ico h n, avgLpNorm (2 * d : ℕ) (cube x s)
        (fun y => vecEuclideanNorm (mom7Delta S ω j y)) := by
    unfold avgLpNorm
    refine le_trans (eLpNorm_mono_real
      (g := ∑ j ∈ Finset.Ico h n, fun y => vecEuclideanNorm (mom7Delta S ω j y))
      ((mom8_memLp_diff hω x s (S.m h) (S.m n)).aestronglyMeasurable.smul_measure _)
      fun y => ?_) ?_
    · rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Finset.sum_apply]
      have htel : ω.b (S.m n) y - ω.b (S.m h) y =
          ∑ j ∈ Finset.Ico h n, mom7Delta S ω j y :=
        (Finset.sum_Ico_sub (fun j => ω.b (S.m j) y) hhn).symm
      rw [htel]
      exact Finset.le_sum_of_subadditive vecEuclideanNorm
        (by simp [vecEuclideanNorm, vecNormSq, vecDot]) vecEuclideanNorm_add_le _ _
    · exact eLpNorm_sum_le (exponent_one_le hd)
  unfold mom7Norm
  rw [← ENNReal.toReal_sum fun j _ => hfin j]
  exact ENNReal.toReal_mono hsumfin hle

/-- **Property F** (Section 14): `Dβ U ≤ ∑_{j = h}^{b-1} G j U`, `h = i - 1`. -/
theorem mom8_triangle (hd : 0 < d) (F : Frame d) (S : ScaleParameters K α)
    (hω : InRealizationSpace Lam ω) (b : ℕ) (U : LCube d) (hn : 0 < U.n)
    (hb : U.lev - 1 ≤ b) :
    mom8Dbeta F S ω b U ≤ ∑ j ∈ Finset.Ico (U.lev - 1) b, mom8G F S ω j U := by
  have hs : 0 < 4 * F.side U :=
    mul_pos (by norm_num) (mul_pos (by exact_mod_cast hn) (F.u_pos _))
  exact mom8_norm_telescope hd S hω (F.cx U) hs hb

end realization

/-- A point lies in at most `4^d` of the cubes `4u` of the cells of side `r`. -/
private theorem mom8_card_cells_le (s : Finset (Fin d → ℤ)) {r : ℝ} (hr : 0 < r) (x : Vec d)
    (hs : ∀ u ∈ s, x ∈ cube (fun k => r * (u k : ℝ)) (4 * r)) : s.card ≤ 4 ^ d := by
  classical
  have hsub : s ⊆ Fintype.piFinset fun k =>
      Finset.Ioc ⌊x k / r - 2⌋ (⌊x k / r - 2⌋ + 4) := by
    intro u hu
    rw [Fintype.mem_piFinset]
    intro k
    have h : x k ∈ Ioo (r * (u k : ℝ) - 4 * r / 2) (r * (u k : ℝ) + 4 * r / 2) :=
      hs u hu k (mem_univ k)
    have hx : x k = r * (x k / r) := by field_simp
    have h1 : r * (x k / r - 2) < r * (u k : ℝ) := by
      linarith only [h.2, hx]
    have h2 : r * (u k : ℝ) < r * (x k / r + 2) := by
      linarith only [h.1, hx]
    have h1' := lt_of_mul_lt_mul_left h1 hr.le
    have h2' := lt_of_mul_lt_mul_left h2 hr.le
    rw [Finset.mem_Ioc]
    refine ⟨Int.floor_lt.2 h1', ?_⟩
    have h3 := Int.lt_floor_add_one (x k / r - 2)
    have h4 : (u k : ℝ) < ((⌊x k / r - 2⌋ + 5 : ℤ) : ℝ) := by
      push_cast
      linarith only [h2', h3]
    have h5 : u k < ⌊x k / r - 2⌋ + 5 := by exact_mod_cast h4
    omega
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp

/-- The bounded overlap of the cubes `4u` inside `Q`, for a nonnegative integrand. -/
private theorem mom8_sum_lintegral_le {s : Finset (Fin d → ℤ)} {r : ℝ} (hr : 0 < r)
    {Q : Set (Vec d)} {g : Vec d → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict Q))
    (hsub : ∀ u ∈ s, cube (fun k => r * (u k : ℝ)) (4 * r) ⊆ Q) :
    ∑ u ∈ s, ∫⁻ x in cube (fun k => r * (u k : ℝ)) (4 * r), g x ≤
      (4 : ℝ≥0∞) ^ d * ∫⁻ x in Q, g x := by
  classical
  have hm (u : Fin d → ℤ) : MeasurableSet (cube (fun k => r * (u k : ℝ)) (4 * r)) :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).measurableSet
  have h1 : ∀ u ∈ s, ∫⁻ x in cube (fun k => r * (u k : ℝ)) (4 * r), g x =
      ∫⁻ x in Q, (cube (fun k => r * (u k : ℝ)) (4 * r)).indicator g x := by
    intro u hu
    rw [lintegral_indicator (hm u), Measure.restrict_restrict (hm u),
      inter_eq_left.2 (hsub u hu)]
  rw [Finset.sum_congr rfl h1, ← lintegral_finsetSum' s fun u _ => hg.indicator (hm u),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  refine lintegral_mono fun x => ?_
  have hsum : ∑ u ∈ s, (cube (fun k => r * (u k : ℝ)) (4 * r)).indicator g x =
      ((s.filter fun u => x ∈ cube (fun k => r * (u k : ℝ)) (4 * r)).card : ℝ≥0∞) * g x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ => by rw [indicator_apply]
  change ∑ u ∈ s, (cube (fun k => r * (u k : ℝ)) (4 * r)).indicator g x ≤ (4 : ℝ≥0∞) ^ d * g x
  rw [hsum]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  have hcard := mom8_card_cells_le
    (s.filter fun u => x ∈ cube (fun k => r * (u k : ℝ)) (4 * r)) hr x
    fun u hu => (Finset.mem_filter.1 hu).2
  exact_mod_cast hcard

/-- The cubes `4u` of the cells `u` of `5/2 U` lie in `4U`. -/
private theorem mom8_cube_cell_subset {r : ℝ} (hr : 0 < r) {c u : Fin d → ℤ} {n : ℕ}
    (hn : 2 ≤ n) (hu : ∀ k, 2 * |(u k : ℝ) - c k| + 1 ≤ 5 / 2 * n) :
    cube (fun k => r * (u k : ℝ)) (4 * r) ⊆ cube (fun k => r * (c k : ℝ)) (4 * (n * r)) := by
  intro x hx k _
  have h : x k ∈ Ioo (r * (u k : ℝ) - 4 * r / 2) (r * (u k : ℝ) + 4 * r / 2) :=
    hx k (mem_univ k)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have habs : |(u k : ℝ) - c k| ≤ 2 * n - 2 := by
    have := hu k
    linarith only [this, hn']
  rw [abs_le] at habs
  have h1 := mul_le_mul_of_nonneg_left habs.1 hr.le
  have h2 := mul_le_mul_of_nonneg_left habs.2 hr.le
  change x k ∈ Ioo (r * (c k : ℝ) - 4 * (n * r) / 2) (r * (c k : ℝ) + 4 * (n * r) / 2)
  constructor
  · linarith only [h.1, h1]
  · linarith only [h.2, h2]

/-- The overlap bound in normalized norms, in the extended reals:
`∑_u ‖f‖_{L̲^{2d}(4u)}^{2d} ≤ (4n)^d ‖f‖_{L̲^{2d}(4U)}^{2d}`. -/
private theorem mom8_sum_avgLp_pow_le (hd : 0 < d) {s : Finset (Fin d → ℤ)} {r : ℝ} (hr : 0 < r)
    {c : Fin d → ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hs : ∀ u ∈ s, ∀ k, 2 * |(u k : ℝ) - c k| + 1 ≤ 5 / 2 * n) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f
      (volume.restrict (cube (fun k => r * (c k : ℝ)) (4 * (n * r))))) :
    ∑ u ∈ s, avgLpNorm (2 * d : ℕ) (cube (fun k => r * (u k : ℝ)) (4 * r)) f ^ (2 * (d : ℝ)) ≤
      (4 * (n : ℝ≥0∞)) ^ d *
        avgLpNorm (2 * d : ℕ) (cube (fun k => r * (c k : ℝ)) (4 * (n * r))) f ^
          (2 * (d : ℝ)) := by
  set Q := cube (fun k => r * (c k : ℝ)) (4 * (n * r)) with hQ
  have hsub : ∀ u ∈ s, cube (fun k => r * (u k : ℝ)) (4 * r) ⊆ Q := fun u hu =>
    mom8_cube_cell_subset hr hn (hs u hu)
  have hg : AEMeasurable (fun x => ‖f x‖ₑ ^ (2 * (d : ℝ))) (volume.restrict Q) :=
    hf.enorm.pow_const _
  have h1 : ∀ u ∈ s,
      avgLpNorm (2 * d : ℕ) (cube (fun k => r * (u k : ℝ)) (4 * r)) f ^ (2 * (d : ℝ)) =
        (ENNReal.ofReal (4 * r) ^ d)⁻¹ *
          ∫⁻ x in cube (fun k => r * (u k : ℝ)) (4 * r), ‖f x‖ₑ ^ (2 * (d : ℝ)) := by
    intro u hu
    rw [mom8_avgLpNorm_pow hd _ (hf.mono_measure (Measure.restrict_mono_set volume (hsub u hu))),
      volume_cube]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hvQ : volume Q = (n : ℝ≥0∞) ^ d * ENNReal.ofReal (4 * r) ^ d := by
    rw [hQ, volume_cube, ← mul_pow, show 4 * ((n : ℝ) * r) = n * (4 * r) by ring,
      ENNReal.ofReal_mul hn0.le, ENNReal.ofReal_natCast]
  have h4r : ENNReal.ofReal (4 * r) ^ d ≠ 0 :=
    (ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by linarith only [hr])) _).ne'
  have h4top : ENNReal.ofReal (4 * r) ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hn1 : (n : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show n ≠ 0 by omega))
  have hn2 : (n : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hcoef : (4 * (n : ℝ≥0∞)) ^ d * (volume Q)⁻¹ =
      (ENNReal.ofReal (4 * r) ^ d)⁻¹ * 4 ^ d := by
    rw [hvQ, ENNReal.mul_inv (Or.inl hn1) (Or.inl hn2), mul_pow, mul_assoc,
      ← mul_assoc ((n : ℝ≥0∞) ^ d), ENNReal.mul_inv_cancel hn1 hn2, one_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, mom8_avgLpNorm_pow hd _ hf, ← mul_assoc, hcoef,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (mom8_sum_lintegral_le hr hg hsub) bot_le

/-- **Property E** (Section 14): the overlap bound `hnorm` of `transfer_step`, for the
cells of `5/2 U`, `U` a cube of level `i + 1`: the `ℓ^{2d}` norm of `u ↦ ‖Δ_j‖_{L̲^{2d}(4u)}` is at
most `2 L_U^{1/2} ‖Δ_j‖_{L̲^{2d}(4U)}`. -/
theorem mom8_overlap {Lam : ℝ} {ω : Realization d} (hd : 0 < d) (F : Frame d)
    (S : ScaleParameters K α) (hω : InRealizationSpace Lam ω) (i j : ℕ) (U : LCube d)
    (hU : U.lev = i + 1) (hn : 2 ≤ U.n) :
    (∑ u ∈ cellsIn (5 / 2) U, mom8G F S ω j (F.cellCube i u) ^ (2 * (d : ℝ))) ^
        (1 / (2 * (d : ℝ))) ≤
      2 * (U.n : ℝ) ^ (1 / 2 : ℝ) * mom8G F S ω j U := by
  have hr := F.r_pos i
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 ≤ 2 * (d : ℝ) := by positivity
  have hn0 : (0 : ℝ) < U.n := by exact_mod_cast (show 0 < U.n by omega)
  set f : Vec d → ℝ := fun y => vecEuclideanNorm (mom7Delta S ω j y) with hf
  set N : (Fin d → ℤ) → ℝ≥0∞ := fun u =>
    avgLpNorm (2 * d : ℕ) (cube (fun k => F.r i * (u k : ℝ)) (4 * F.r i)) f with hN
  set M : ℝ≥0∞ := avgLpNorm (2 * d : ℕ)
    (cube (fun k => F.r i * (U.c k : ℝ)) (4 * (U.n * F.r i))) f with hM
  have hu : F.u U.lev = F.r i := by rw [hU]; rfl
  have hG : mom8G F S ω j U = M.toReal := by
    have hc : F.cx U = fun k => F.r i * (U.c k : ℝ) := by
      funext k; rw [Frame.cx, hu]
    have hside : F.side U = U.n * F.r i := by rw [Frame.side, hu]
    rw [mom8G, hc, hside]
    rfl
  have hGu (u : Fin d → ℤ) : mom8G F S ω j (F.cellCube i u) = (N u).toReal := by
    have hc : F.cx (F.cellCube i u) = fun k => F.r i * (u k : ℝ) := by
      funext k; rw [F.cx_cellCube]
    rw [mom8G, hc, F.side_cellCube]
    rfl
  have hNtop (u : Fin d → ℤ) : N u ≠ ⊤ :=
    mom8_avgLpNorm_diff_ne_top hω _ (by linarith only [hr]) (S.m j) (S.m (j + 1))
  have hMtop : M ≠ ⊤ :=
    mom8_avgLpNorm_diff_ne_top hω _ (mul_pos (by norm_num) (mul_pos hn0 hr)) (S.m j)
      (S.m (j + 1))
  have hfm : AEStronglyMeasurable f
      (volume.restrict (cube (fun k => F.r i * (U.c k : ℝ)) (4 * (U.n * F.r i)))) :=
    (mom8_memLp_diff hω _ _ (S.m j) (S.m (j + 1))).aestronglyMeasurable
  have key := mom8_sum_avgLp_pow_le hd (s := cellsIn (5 / 2) U) hr (c := U.c) hn
    (fun u hu => (mem_cellsIn (by norm_num)).1 hu) hfm
  have hreal : ∑ u ∈ cellsIn (5 / 2) U, (N u).toReal ^ (2 * (d : ℝ)) ≤
      (4 * (U.n : ℝ)) ^ d * M.toReal ^ (2 * (d : ℝ)) := by
    have hfin : (4 * (U.n : ℝ≥0∞)) ^ d * M ^ (2 * (d : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)))
        (ENNReal.rpow_ne_top_of_nonneg hD hMtop)
    have h := ENNReal.toReal_mono hfin key
    rw [ENNReal.toReal_sum fun u _ => ENNReal.rpow_ne_top_of_nonneg hD (hNtop u),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat] at h
    simpa only [ENNReal.toReal_rpow] using h
  simp only [hGu, hG]
  have h0 : 0 ≤ ∑ u ∈ cellsIn (5 / 2) U, (N u).toReal ^ (2 * (d : ℝ)) :=
    Finset.sum_nonneg fun u _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine (Real.rpow_le_rpow h0 hreal (by positivity)).trans (le_of_eq ?_)
  have h4n : (0 : ℝ) ≤ 4 * U.n := by positivity
  rw [Real.mul_rpow (pow_nonneg h4n _) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_natCast (4 * (U.n : ℝ)) d, ← Real.rpow_mul h4n,
    ← Real.rpow_mul ENNReal.toReal_nonneg,
    show 2 * (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 by field_simp,
    show (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 by field_simp, Real.rpow_one,
    Real.mul_rpow (by norm_num) hn0.le]
  have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]

end IsotropicDrift.Moments8

end
