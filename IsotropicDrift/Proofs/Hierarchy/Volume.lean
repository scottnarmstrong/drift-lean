/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Foundations.GeomCount.CubeCover
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.NormNum

/-!
# Volume ratios and finite generation counts
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem volume_eBall_pos (y : PDE.Vec d) {s : ℝ} (hs : 0 < s) :
    volume (eBall y s) ≠ 0 := by
  have ho : IsOpen (eBall y s) :=
    isOpen_lt ((PDE.continuous_vecEuclideanNorm (d := d)).comp (continuous_id.sub continuous_const))
      continuous_const
  have hy : y ∈ eBall y s := by
    change PDE.vecEuclideanNorm (y - y) < s
    rw [sub_self, (PDE.vecEuclideanNorm_eq_zero_iff).2 rfl]
    exact hs
  exact ho.measure_ne_zero volume ⟨y, hy⟩

theorem volume_eBall_ne_top (y : PDE.Vec d) (s : ℝ) :
    volume (eBall y s) ≠ ∞ := by
  refine ne_top_of_le_ne_top (measure_closedBall_lt_top (μ := (volume : Measure (PDE.Vec d))) (x := y) (r := s)).ne ?_
  apply measure_mono
  intro x hx
  exact (PDE.norm_le_vecEuclideanNorm (x - y)).trans (show _ ≤ s from le_of_lt hx)

theorem volume_eBall_scale (y z : PDE.Vec d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    volume (eBall z t) = ENNReal.ofReal ((t / s) ^ d) * volume (eBall y s) := by
  have htranslate (x : PDE.Vec d) (r : ℝ) :
      volume (eBall x r) = volume (eBall (0 : PDE.Vec d) r) := by
    have he : eBall x r = (fun w => w - x) ⁻¹' eBall (0 : PDE.Vec d) r := by
      ext w
      change _ ↔ PDE.vecEuclideanNorm (w - x - 0) < r
      rw [sub_zero]
      rfl
    rw [he]
    simpa only [sub_eq_add_neg] using
      (measure_preimage_add_right (μ := (volume : Measure (PDE.Vec d))) (-x) (eBall 0 r))
  have hpos : 0 < t / s := div_pos ht hs
  have hmul : (t / s) * s = t := div_mul_cancel₀ _ hs.ne'
  have he : eBall (0 : PDE.Vec d) t = (t / s) • eBall (0 : PDE.Vec d) s := by
    ext w
    change PDE.vecEuclideanNorm (w - 0) < t ↔ w ∈ (t / s) • eBall (0 : PDE.Vec d) s
    rw [sub_zero, mem_smul_set]
    constructor
    · intro hw
      refine ⟨(t / s)⁻¹ • w, ?_, smul_inv_smul₀ hpos.ne' w⟩
      change PDE.vecEuclideanNorm ((t / s)⁻¹ • w - 0) < s
      rwa [sub_zero, PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_lt_iff₀ hpos, hmul]
    · rintro ⟨v, hv, rfl⟩
      change PDE.vecEuclideanNorm (v - 0) < s at hv
      rw [sub_zero] at hv
      rw [PDE.vecEuclideanNorm_smul, abs_of_pos hpos]
      exact (mul_lt_mul_of_pos_left hv hpos).trans_eq hmul
  rw [htranslate z, htranslate y, he, Measure.addHaar_smul_of_nonneg volume hpos.le]
  simp only [PDE.Vec, Module.finrank_pi, Fintype.card_fin]

/-- The labels of a fixed generation in a finite union of scale cubes. -/
theorem finite_generation_in_cubes {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (k : ℕ) (Q : Finset (PDE.Vec d)) :
    ∃ F : Finset (Label d),
      (↑F : Set (Label d)) =
        {β ∈ H | β.generation = k ∧ β.center ∈ ⋃ q ∈ Q, cube q (S.r k)} ∧
      F.card ≤ Q.card * (10 ^ d * (20 + S.capN (k + 3))) := by
  classical
  let T (q : PDE.Vec d) := {β ∈ H | β.generation = k ∧ β.center ∈ cube q (S.r k)}
  have hT q : (T q).encard ≤ ((10 ^ d * (20 + S.capN (k + 3)) : ℕ) : ℕ∞) :=
    hH.2.2.2 k q
  let F (q : PDE.Vec d) := (Set.finite_of_encard_le_coe (hT q)).toFinset
  have hF (q : PDE.Vec d) : (↑(F q) : Set (Label d)) = T q :=
    Set.Finite.coe_toFinset _
  refine ⟨Q.biUnion F, ?_, ?_⟩
  · ext β
    simp only [Finset.mem_coe, Finset.mem_biUnion, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq, hβ⟩
      change β ∈ (↑(F q) : Set (Label d)) at hβ
      rw [hF] at hβ
      exact ⟨hβ.1, hβ.2.1, q, hq, hβ.2.2⟩
    · rintro ⟨hβ, hk, q, hq, hqc⟩
      refine ⟨q, hq, ?_⟩
      change β ∈ (↑(F q) : Set (Label d))
      rw [hF]
      exact ⟨hβ, hk, hqc⟩
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _q ∈ Q, (10 ^ d * (20 + S.capN (k + 3))) := by
        apply Finset.sum_le_sum
        intro q _
        have hq := hT q
        rw [(Set.finite_of_encard_le_coe hq).encard_eq_coe_toFinset_card] at hq
        exact_mod_cast hq
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

end IsotropicDrift.Construction

end
