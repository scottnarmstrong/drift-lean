/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Proofs.Moments2.Cells
import IsotropicDrift.Proofs.UnitB.HarnackGeom
import PDEFoundation.Measure.BallVolume

/-!
# Volume-normalized norms on covered sets (Section 14)

* `momRatio_avgLpNorm_le_of_cover`: if `A` is covered a.e. by finitely many sets `Q_j` of total
  volume at most `C^p |A|` and `‖f‖_{L̲^p(Q_j)} ≤ M`, then `‖f‖_{L̲^p(A)} ≤ C M`.
* `momRatio_avgLpNorm_le_of_cells`: "covering `U'` by its cells" (Section 14) — for a ball `B_{2s}(x₀)`
  with `s ≥ r/100`, a bound on each cell of side `r` meeting it gives the bound `51√d M` on the
  ball.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The `p`-th power of the normalized norm is the average of the `p`-th power. -/
private theorem momRatio_avgLpNorm_pow {p : ℕ} (hp : p ≠ 0) {U : Set (Vec d)}
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U)) :
    avgLpNorm p U f ^ p = (volume U)⁻¹ * ∫⁻ x in U, ‖f x‖ₑ ^ p := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume U)⁻¹ • volume.restrict U) (f := f)
    (p := (p : NNReal)) (by exact_mod_cast hp) (hf.smul_measure _)
  simp only [NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.coe_natCast] at h
  rw [avgLpNorm, h, lintegral_smul_measure, smul_eq_mul]

/-- A finite bound on the normalized norm bounds the integral of the `p`-th power. -/
private theorem momRatio_lintegral_le {p : ℕ} (hp : p ≠ 0) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ∞) {f : Vec d → ℝ} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : avgLpNorm p U f ≤ M) : ∫⁻ x in U, ‖f x‖ₑ ^ p ≤ volume U * M ^ p := by
  have hfm : AEStronglyMeasurable f ((volume U)⁻¹ • volume.restrict U) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hM h)
  have hfm' : AEStronglyMeasurable f (volume.restrict U) :=
    hfm.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hU))
  have h1 := pow_le_pow_left₀ zero_le h p
  rw [momRatio_avgLpNorm_pow hp hfm'] at h1
  have h2 := mul_le_mul_right h1 (volume U)
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hU0 hU, one_mul] at h2

private theorem momRatio_lintegral_biUnion_le {ι : Type*} (J : Finset ι) (Q : ι → Set (Vec d))
    (g : Vec d → ℝ≥0∞) :
    ∫⁻ x in ⋃ j ∈ J, Q j, g x ≤ ∑ j ∈ J, ∫⁻ x in Q j, g x := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert i J hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le g _ _).trans (add_le_add le_rfl ih)

/-- **Norms on a covered set.** If `A` is covered a.e. by the sets `Q_j`, `j ∈ J`, whose total
volume is at most `C^p |A|`, and `‖f‖_{L̲^p(Q_j)} ≤ M` for each `j`, then
`‖f‖_{L̲^p(A)} ≤ C M`. -/
theorem momRatio_avgLpNorm_le_of_cover {ι : Type*} {p : ℕ} (hp : p ≠ 0) {A : Set (Vec d)}
    (hA0 : volume A ≠ 0) (hA : volume A ≠ ∞) (J : Finset ι) (Q : ι → Set (Vec d))
    (hQ0 : ∀ j ∈ J, volume (Q j) ≠ 0) (hQ : ∀ j ∈ J, volume (Q j) ≠ ∞)
    (hcover : A ≤ᵐ[volume] (⋃ j ∈ J, Q j : Set (Vec d))) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict A)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hMQ : ∀ j ∈ J, avgLpNorm p (Q j) f ≤ M) {C : ℝ≥0∞}
    (hvol : ∑ j ∈ J, volume (Q j) ≤ C ^ p * volume A) : avgLpNorm p A f ≤ C * M := by
  refine (ENNReal.pow_le_pow_left_iff hp).mp ?_
  rw [momRatio_avgLpNorm_pow hp hf, mul_pow]
  have h1 : ∫⁻ x in A, ‖f x‖ₑ ^ p ≤ (C ^ p * volume A) * M ^ p := by
    refine (lintegral_mono_set' hcover).trans ((momRatio_lintegral_biUnion_le J Q _).trans ?_)
    refine (Finset.sum_le_sum fun j hj =>
      momRatio_lintegral_le hp (hQ0 j hj) (hQ j hj) hM (hMQ j hj)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_left hvol _
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [show C ^ p * volume A * M ^ p = volume A * (C ^ p * M ^ p) by ring, ← mul_assoc,
    ENNReal.inv_mul_cancel hA0 hA, one_mul]

/-- The volume of an open cube. -/
theorem momRatio_volume_cube (x : Vec d) {R : ℝ} (hR : 0 ≤ R) :
    volume (cube x R) = ENNReal.ofReal (R ^ d) := by
  rw [cube, Real.volume_pi_Ioo]
  have h : ∀ i : Fin d, x i + R / 2 - (x i - R / 2) = R := fun i => by ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hR]

/-- The cube of side `2t/√d` about `x` lies in the Euclidean ball `B_t(x)`. -/
theorem momRatio_cube_subset_eBall (hd : 0 < d) (x : Vec d) {t : ℝ} (ht : 0 < t) :
    cube x (2 * t / Real.sqrt d) ⊆ eBall x t := by
  intro y hy
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd'
  have hco : ∀ i : Fin d, (y - x) i * (y - x) i < (t / Real.sqrt d) ^ 2 := by
    intro i
    have h := hy i (mem_univ i)
    have e : 2 * t / Real.sqrt d / 2 = t / Real.sqrt d := by ring
    rw [mem_Ioo, e] at h
    have habs : |(y - x) i| < t / Real.sqrt d := by
      rw [Pi.sub_apply, abs_lt]
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    rw [← pow_two, ← sq_abs]
    exact pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
  have hsum : vecNormSq (y - x) < t ^ 2 := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have h := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun i _ => hco i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hd'.le, mul_div_cancel₀ _ hd'.ne'] at h
    exact h
  change vecEuclideanNorm (y - x) < t
  rw [← vecEuclideanNorm_sq] at hsum
  exact lt_of_pow_lt_pow_left₀ 2 ht.le hsum

/-- `|B_t(x)| ≥ (2t/√d)^d`. -/
theorem momRatio_le_volume_eBall (hd : 0 < d) (x : Vec d) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal ((2 * t / Real.sqrt d) ^ d) ≤ volume (eBall x t) := by
  rw [← momRatio_volume_cube x (by positivity)]
  exact measure_mono (momRatio_cube_subset_eBall hd x ht)

theorem momRatio_volume_eBall_ne_top (x : Vec d) {t : ℝ} (ht : 0 < t) :
    volume (eBall x t) ≠ ∞ := by
  rw [← harnack_euclideanBall_eq_eBall ht]
  exact ((measure_mono (euclideanBall_subset_euclideanClosedBall x t)).trans_lt
    (isCompact_euclideanClosedBall x ht.le).measure_lt_top).ne

/-- The open cube is a.e. equal to the closed cell. -/
private theorem momRatio_cell_ae_eq {r : ℝ} (hr : 0 < r) (j : Fin d → ℤ) :
    momCell r j =ᵐ[volume] cube (r • latticePoint j) r := by
  have e : cube (r • latticePoint j) r = univ.pi fun i =>
      Ioo (r * ((j i : ℝ) - 1 / 2)) (r * ((j i : ℝ) + 1 / 2)) := by
    refine pi_congr rfl fun i _ => ?_
    change Ioo (r * (j i : ℝ) - r / 2) (r * (j i : ℝ) + r / 2) = _
    congr 1 <;> ring
  rw [momCell_eq_pi hr, e]
  rw [Set.pi_univ_Icc, volume_pi]
  exact (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))).symm

/-- The cells of side `r` meeting `B_t(x₀)`: finitely many, at most `(2t/r + 2)^d`. -/
private theorem momRatio_meeting_cells {r : ℝ} (hr : 0 < r) (x₀ : Vec d) {t : ℝ}
    (ht : 0 < t) :
    ∃ J : Finset (Fin d → ℤ), (∀ j ∈ J, (momCell r j ∩ eBall x₀ t).Nonempty) ∧
      eBall x₀ t ⊆ (⋃ j ∈ J, momCell r j) ∧ (J.card : ℝ) ≤ (2 * t / r + 2) ^ d := by
  classical
  let I (i : Fin d) : Finset ℤ :=
    Finset.Icc ⌈(x₀ i - t) / r - 1 / 2⌉ ⌊(x₀ i + t) / r + 1 / 2⌋
  refine ⟨(Fintype.piFinset I).filter fun j => (momCell r j ∩ eBall x₀ t).Nonempty,
    fun j hj => (Finset.mem_filter.mp hj).2, fun x hx => ?_, ?_⟩
  · have hmem := mom_mem_cell_index hr x
    refine mem_iUnion₂.mpr ⟨momCellIndex r x, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => ?_, ⟨x, hmem, hx⟩⟩, hmem⟩
    have hi : |x i - x₀ i| < t := lt_of_le_of_lt (abs_apply_le_vecEuclideanNorm (x - x₀) i) hx
    rw [abs_lt] at hi
    rw [momCell_eq_pi hr] at hmem
    have hc := hmem i (mem_univ i)
    refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · have h : (x₀ i - t) / r ≤ (momCellIndex r x i : ℝ) + 1 / 2 := by
        rw [div_le_iff₀ hr, mul_comm]
        linarith only [hi.1, hc.2]
      linarith only [h]
    · have h : (momCellIndex r x i : ℝ) - 1 / 2 ≤ (x₀ i + t) / r := by
        rw [le_div_iff₀ hr, mul_comm]
        linarith only [hi.2, hc.1]
      linarith only [h]
  · have hI (i : Fin d) : ((I i).card : ℝ) ≤ 2 * t / r + 2 := by
      have h1 := Int.le_ceil ((x₀ i - t) / r - 1 / 2)
      have h2 := Int.floor_le ((x₀ i + t) / r + 1 / 2)
      have e : (x₀ i + t) / r - (x₀ i - t) / r = 2 * t / r := by ring
      have hnn : (0 : ℝ) ≤ 2 * t / r + 2 := by positivity
      rw [Int.card_Icc]
      rcases le_total (⌊(x₀ i + t) / r + 1 / 2⌋ + 1 - ⌈(x₀ i - t) / r - 1 / 2⌉) 0 with h | h
      · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
        exact hnn
      · have hc : (((⌊(x₀ i + t) / r + 1 / 2⌋ + 1 -
              ⌈(x₀ i - t) / r - 1 / 2⌉).toNat : ℕ) : ℝ) =
            ((⌊(x₀ i + t) / r + 1 / 2⌋ + 1 - ⌈(x₀ i - t) / r - 1 / 2⌉ : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h
        rw [hc]
        push_cast
        linarith only [h1, h2, e]
    refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => hI i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Covering a ball by its cells** (Section 14). Let `s ≥ r/100` and suppose
`‖f‖_{L̲^p(q)} ≤ M`, `p = 2d`, on every cell `q` of side `r` meeting `B_{2s}(x₀)`. Then
`‖f‖_{L̲^p(B_{2s}(x₀))} ≤ 51 √d M`. -/
theorem momRatio_avgLpNorm_le_of_cells (hd : 0 < d) {r s : ℝ} (hr : 0 < r)
    (hs : r / 100 ≤ s) (x₀ : Vec d) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (eBall x₀ (2 * s)))) {M : ℝ}
    (h : ∀ j : Fin d → ℤ, (momCell r j ∩ eBall x₀ (2 * s)).Nonempty →
      avgLpNorm (2 * d : ℕ) (cube (r • latticePoint j) r) f ≤ ENNReal.ofReal M) :
    avgLpNorm (2 * d : ℕ) (eBall x₀ (2 * s)) f ≤
      ENNReal.ofReal (51 * Real.sqrt d * M) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h2s : (0 : ℝ) < 2 * s := by positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd'
  have hsd0 : 0 < Real.sqrt d := lt_of_lt_of_le one_pos hsd
  obtain ⟨J, hJ, hcov, hcard⟩ := momRatio_meeting_cells hr x₀ h2s
  have hlow := momRatio_le_volume_eBall hd x₀ h2s
  have hcube (j : Fin d → ℤ) : volume (cube (r • latticePoint j) r) =
      ENNReal.ofReal (r ^ d) := momRatio_volume_cube _ hr.le
  have hC : (1 : ℝ) ≤ 51 * Real.sqrt d := by linarith only [hsd]
  have hA0 : volume (eBall x₀ (2 * s)) ≠ 0 := by
    refine (lt_of_lt_of_le ?_ hlow).ne'
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hae : (⋃ j ∈ J, momCell r j : Set (Vec d)) =ᵐ[volume]
      (⋃ j ∈ J, cube (r • latticePoint j) r : Set (Vec d)) :=
    Filter.EventuallyEqSet.countable_bUnion J.countable_toSet
      fun j _ => momRatio_cell_ae_eq hr j
  rw [ENNReal.ofReal_mul (zero_le_one.trans hC)]
  refine momRatio_avgLpNorm_le_of_cover (by omega) hA0 (momRatio_volume_eBall_ne_top x₀ h2s)
    J (fun j => cube (r • latticePoint j) r)
    (fun j _ => by rw [hcube]; exact (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne')
    (fun j _ => by rw [hcube]; exact ENNReal.ofReal_ne_top)
    (hcov.eventuallyLE.trans hae.le) hf ENNReal.ofReal_ne_top (fun j hj => h j (hJ j hj)) ?_
  refine le_trans ?_ (mul_le_mul_right hlow _)
  simp only [hcube, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast J.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_pow (zero_le_one.trans hC),
    ← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hC) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbase : (2 * (2 * s) / r + 2) * r ≤
      51 * Real.sqrt d * (51 * Real.sqrt d) * (2 * (2 * s) / Real.sqrt d) := by
    have e1 : (2 * (2 * s) / r + 2) * r = 4 * s + 2 * r := by
      field_simp
      ring
    have e2 : 51 * Real.sqrt d * (51 * Real.sqrt d) * (2 * (2 * s) / Real.sqrt d) =
        10404 * s * Real.sqrt d := by
      field_simp
      ring
    rw [e1, e2]
    have h1 : s * 1 ≤ s * Real.sqrt d := mul_le_mul_of_nonneg_left hsd hs0.le
    linarith only [h1, hs, hs0]
  calc (J.card : ℝ) * r ^ d ≤ (2 * (2 * s) / r + 2) ^ d * r ^ d :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg hr.le d)
    _ = ((2 * (2 * s) / r + 2) * r) ^ d := (mul_pow _ _ _).symm
    _ ≤ (51 * Real.sqrt d * (51 * Real.sqrt d) * (2 * (2 * s) / Real.sqrt d)) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase d
    _ = (51 * Real.sqrt d) ^ (2 * d) * (2 * (2 * s) / Real.sqrt d) ^ d := by
        rw [mul_pow, pow_mul, pow_two]

end IsotropicDrift.Construction

end
