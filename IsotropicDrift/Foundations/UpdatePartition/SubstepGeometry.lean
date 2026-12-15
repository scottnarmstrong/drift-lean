/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# Scale margins for the update partition

The geometric margins in Section 11 follow from the
substep scales in the paper and the hierarchy's radius bounds.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem substep_exponent_ge_seven (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (T : ScaleParameters K α) (hbase : (7 * (nSub d : ℝ)) ≤ K.tau α / 2 * T.mBase)
    (n ν : ℕ) :
    7 ≤ ((ν + 1) * (T.m (n + 1) - T.m n) / nSub d : ℕ) := by
  have ht := hierarchy_tau_pos (K := K) T.one_lt_alpha
  have hm : T.mBase ≤ T.m n := by
    unfold ScaleParameters.m
    rw [mShifted_eq_exponent]
    exact (Scales.base_add_le_exponent ht T.one_le_mBase (n + 2)).trans' (Nat.le_add_right _ _)
  have hn := (Scales.exponent_step_bounds (m₀ := T.mBase) ht.le (n + 2)).1
  have hstep : (1 + K.tau α / 2) * (T.m n : ℝ) ≤ T.m (n + 1) := by
    simpa only [ScaleParameters.m, mShifted_eq_exponent, Nat.add_assoc] using hn
  have hbase' : 7 * (nSub d : ℝ) ≤ K.tau α / 2 * T.m n :=
    hbase.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity))
  have hincrease : (T.m n : ℝ) ≤ T.m (n + 1) := by
    refine le_trans ?_ hstep
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [ht])
  have hN : T.m n ≤ T.m (n + 1) := by exact_mod_cast hincrease
  have hlin : (7 : ℝ) * (nSub d : ℝ) ≤ ((T.m (n + 1) - T.m n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN]
    linarith only [hstep, hbase']
  have hNat : 7 * nSub d ≤ T.m (n + 1) - T.m n := by exact_mod_cast hlin
  apply (Nat.le_div_iff_mul_le (by unfold nSub; omega)).mpr
  exact hNat.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos ν))

/-- The hierarchy radii and the substep radius satisfy the margins
used for the update partition and annulus index (Section 11). -/
theorem update_partition_scale_margins (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (n : ℕ) (st : State d), IsAdmissibleHierarchy T n st.labels → ∀ ν : ℕ,
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      1 ≤ S ∧ T.r n ≤ S / 1000 ∧
        (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ T.r n) ∧
        ∀ i ∈ oldRoots p st, 0 < i.radius ∧ i.generation ≤ n ∧ i.radius ≤ T.r n := by
  have hbase : ForHierarchyScales d fun K α T =>
      7 * (nSub d : ℝ) ≤ K.tau α / 2 * T.mBase := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    have ht := hierarchy_tau_pos (K := K) hα
    refine ⟨⌈(7 * (nSub d : ℝ)) / (K.tau α / 2)⌉₊, fun T hT => ?_⟩
    rw [mul_comm (K.tau α / 2), ← div_le_iff₀ (by positivity : 0 < K.tau α / 2)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hT)
  apply ForHierarchyScales.mono (ForHierarchyScales.and hbase
    (ForHierarchyScales.and (holeScale_small (by norm_num : (0 : ℝ) < 1 / 4))
      (oldRoots_subset_dilated_nominal hd)))
  intro K α T ⟨hbase, ⟨hg, _⟩, hroots⟩ E η Λ n st hH ν
  dsimp only
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  have hr : 1 ≤ T.r n := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have hpow : (1000 : ℝ) ≤ (3 : ℝ) ^ ((ν + 1) * (T.m (n + 1) - T.m n) / nSub d : ℕ) :=
    (by norm_num : (1000 : ℝ) ≤ 3 ^ (7 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) (substep_exponent_ge_seven hd T hbase n ν))
  have hS : 1000 * T.r n ≤ S := by
    unfold S p substepScale
    rw [mul_comm 1000]
    exact mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hr)
  have hγ : gammaStar T ≤ 1 / 4 := by
    have hc : (6 : ℝ) ≤ cRad d := by
      unfold cRad
      linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    have hC : (1 : ℝ) ≤ 2 * cRad d * cAttach d := by
      exact (by linarith only [hc] : (1 : ℝ) ≤ 2 * cRad d).trans
        (le_mul_of_one_le_right (by positivity) (one_le_cAttach d))
    exact (le_mul_of_one_le_left (gammaStar_pos T).le hC).trans hg.le
  have hβcap (β : Label d) (hβ : β ∈ st.labels) : 4 * (cRad d * β.radius) ≤ T.r n := by
    have hbound := (label_radius_le_stage_mul T hH hβ).trans
      (mul_le_mul_of_nonneg_left ((holeScale_radius_mono T) (hH.1.1 β hβ).2.2)
        (gammaStar_pos T).le)
    have h := mul_le_mul_of_nonneg_right hγ (zero_le_one.trans hr)
    linarith only [hbound, h]
  refine ⟨by linarith only [hS, hr], (le_div_iff₀ (by norm_num)).mpr
    (by rwa [mul_comm]), hβcap, ?_⟩
  intro i hi
  obtain ⟨β, hβ, rfl⟩ := hroots n st hH p hi
  have hC : (2.50 : ℝ) ≤ 4 * cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  refine ⟨mul_pos (by norm_num) (hH.1.1 β hβ).1, (hH.1.1 β hβ).2.2, ?_⟩
  calc
    _ ≤ (4 * cRad d) * β.radius := mul_le_mul_of_nonneg_right hC (hH.1.1 β hβ).1.le
    _ = _ := mul_assoc 4 _ _
    _ ≤ _ := hβcap β hβ

/-- The outer-ball version of the annulus margin at Section 11. -/
theorem mem_annIndex_of_outer_ball_meets
    (p : ConstructionParams d) (st : State d) {S : ℝ} (hS : 0 < S)
    (z : Fin d → ℤ) {i : Label d} (hi : i ∈ oldRoots p st)
    (hsmall : i.radius ≤ S / 1000)
    (hmeets : (eBall i.center (1.62 * i.radius) ∩ eBall (latticePoint z) (1.1 * S)).Nonempty) :
    i ∈ annIndex p st S z := by
  obtain ⟨y, hyI, hyz⟩ := hmeets
  refine ⟨hi, ?_⟩
  intro x hx
  have hclosed : IsClosed (closedEBall i.center (1.62 * i.radius)) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hxI : vecEuclideanNorm (x - i.center) ≤ 1.62 * i.radius :=
    show x ∈ closedEBall i.center (1.62 * i.radius) from
      closure_minimal (fun w hw => (show vecEuclideanNorm (w - i.center) < 1.62 * i.radius from hw).le)
        hclosed hx
  have hyI' : vecEuclideanNorm (y - i.center) < 1.62 * i.radius := hyI
  have hyz' : vecEuclideanNorm (y - latticePoint z) < 1.1 * S := hyz
  have h₁ := euclidean_dist_triangle x i.center (latticePoint z)
  have h₂ := euclidean_dist_triangle i.center y (latticePoint z)
  rw [vecEuclideanNorm_sub_comm i.center y] at h₂
  change vecEuclideanNorm (x - latticePoint z) < 4 * S
  linarith only [h₁, h₂, hxI, hyI', hyz', hsmall, hS]

/-- The annulus margin of Section 11. -/
theorem mem_annIndex_of_clearAplus_meets
    (p : ConstructionParams d) (st : State d) {S : ℝ} (hS : 0 < S)
    (z : Fin d → ℤ) {i : Label d} (hi : i ∈ oldRoots p st)
    (hsmall : i.radius ≤ S / 1000)
    (hmeets : (clearAplus i.center i.radius ∩ eBall (latticePoint z) (1.1 * S)).Nonempty) :
    i ∈ annIndex p st S z := by
  obtain ⟨x, hx, hxz⟩ := hmeets
  exact mem_annIndex_of_outer_ball_meets p st hS z hi hsmall ⟨x, hx.2, hxz⟩

end IsotropicDrift.Construction

end
