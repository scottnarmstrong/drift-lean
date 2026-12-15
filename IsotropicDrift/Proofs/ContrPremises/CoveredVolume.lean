/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Volume covered by balls of a hierarchy (`l.hierarchy`(c), Section 7)

If the coverage fractions `v_k` of `B_s(x)` satisfy `v_k ≤ r_{k-9}^{-dτ/8}` for the generations
`9 ≤ k ≤ n` of an admissible hierarchy `ℋ`, then the part of `B_s(x)` covered by the balls
`B_{6 C_attach r̂_β}(x_β)`, `β ∈ J ⊆ ℋ`, has volume at most `f_* |B_s(x)|`, with
`f_* = Σ_j r_j^{-dτ/8}` (Section 10).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem radius_power_summable' (S : ScaleParameters K α) (hd : 0 < d) :
    Summable (fun j => S.r j ^ (-((d : ℝ) * K.tau α / 8))) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
  obtain ⟨hsum, _⟩ := Scales.summable_radius_rpow_neg hτ S.one_le_mBase
    (show 0 < (d : ℝ) * K.tau α / 8 by positivity)
  simpa only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent, Scales.radius] using
    (summable_nat_add_iff 2).mpr hsum

/-- The volume of the part of `B_s(x)` covered by the balls `B_{6 C_attach r̂_β}(x_β)` of the
labels of a subfamily of `ℋ` is at most `f_*` times the volume of the ball. -/
theorem covered_volume_le (hd : 3 ≤ d) {S : ScaleParameters K α} {n : ℕ} {H J : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hJ : J ⊆ H) (x : PDE.Vec d) {s : ℝ} (hs : 0 < s)
    (hscale : S.r n ≤ s)
    (hcover : ∀ k ≥ 9, S.r k ≤ s → coveredFraction H x s k ≤
        ENNReal.ofReal (S.r (k - 9) ^ (-((d : ℝ) * K.tau α / 8)))) :
    volume.real (eBall x s ∩ ⋃ β ∈ J, eBall β.center (6 * cAttach d * (cRad d * β.radius))) ≤
      (∑' j, S.r j ^ (-((d : ℝ) * K.tau α / 8))) * volume.real (eBall x s) := by
  let B := eBall x s
  let w (j : ℕ) := S.r j ^ (-((d : ℝ) * K.tau α / 8))
  let E (k : ℕ) := B ∩ ⋃ β ∈ {β ∈ H | β.generation = k},
    eBall β.center (6 * cAttach d * (cRad d * β.radius))
  have hsub : B ∩ ⋃ β ∈ J, eBall β.center (6 * cAttach d * (cRad d * β.radius)) ⊆
      ⋃ k ∈ Finset.Icc 9 n, E k := by
    intro y ⟨hyB, hy⟩
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    obtain ⟨hr, hβlo, hβhi⟩ := hH.1.1 β (hJ hβ)
    exact mem_iUnion₂.mpr ⟨β.generation, Finset.mem_Icc.mpr ⟨hβlo, hβhi⟩, hyB,
      mem_iUnion₂.mpr ⟨β, ⟨hJ hβ, rfl⟩, hyβ⟩⟩
  have hE (k : ℕ) (hk : k ∈ Finset.Icc 9 n) :
      volume.real (E k) ≤ w (k - 9) * volume.real B := by
    have hv := hcover k (Finset.mem_Icc.mp hk).1
      (((holeScale_radius_mono S) (Finset.mem_Icc.mp hk).2).trans hscale)
    change volume (E k) / volume B ≤ ENNReal.ofReal (w (k - 9)) at hv
    have hBt := volume_eBall_ne_top x s
    have hEn := (ENNReal.div_le_iff_le_mul (Or.inl (volume_eBall_pos x hs)) (Or.inl hBt)).mp hv
    have hw : 0 ≤ w (k - 9) := Real.rpow_nonneg (hierarchy_radius_pos S _).le _
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) hEn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw] at ht
  have hsum : ∑ k ∈ Finset.Icc 9 n, volume.real (E k) ≤ (∑' j, w j) * volume.real B := by
    refine (Finset.sum_le_sum hE).trans ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    classical
    let jMap : {k // k ∈ Finset.Icc 9 n} → ℕ := fun k => k.val - 9
    have hinj : Function.Injective jMap := by
      intro i j h
      apply Subtype.ext
      have hi := (Finset.mem_Icc.mp i.property).1
      have hj := (Finset.mem_Icc.mp j.property).1
      change i.val - 9 = j.val - 9 at h
      omega
    let F := (Finset.Icc 9 n).attach.image jMap
    have heq : ∑ k ∈ Finset.Icc 9 n, w (k - 9) = ∑ j ∈ F, w j := by
      rw [Finset.sum_image (fun _ _ _ _ e => hinj e)]
      exact (Finset.sum_attach (Finset.Icc 9 n) (fun k => w (k - 9))).symm
    rw [heq]
    exact (radius_power_summable' S (by omega)).sum_le_tsum F
      (fun j _ => Real.rpow_nonneg (hierarchy_radius_pos S j).le _)
  have hm := (measure_mono hsub).trans (measure_biUnion_finset_le (μ := volume) (Finset.Icc 9 n) E)
  have ht (k : ℕ) (_ : k ∈ Finset.Icc 9 n) : volume (E k) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_eBall_ne_top x s) (measure_mono inter_subset_left)
  have hm' := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr ht) hm
  rw [ENNReal.toReal_sum ht] at hm'
  exact hm'.trans hsum

end IsotropicDrift.Construction

end
