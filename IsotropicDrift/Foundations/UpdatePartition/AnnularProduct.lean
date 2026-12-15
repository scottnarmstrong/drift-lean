/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The exterior multiplier of the annular cutoffs

The multiplier of Section 11 is a locally finite product and
vanishes on the closed old obstacle, as used at Section 11.
-/

public section

open Set Filter
open scoped Topology BigOperators

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- A finite product represents the factors in the annular partition
locally, also when the product is restricted to higher-generation roots. -/
theorem annular_product_locally_finite (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d)
        (I : Set (Label d)), I ⊆ oldRoots p st → ∀ x : Vec d,
        ∃ t : Finset (Label d), (↑t : Set (Label d)) ⊆ I ∧
          ∀ y ∈ Metric.ball x 1,
            I ∩ Function.mulSupport (fun i => 1 - annularRamp p st i y) ⊆ t := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and
    (oldRoots_subset_dilated_nominal hd) (annularRamp_tsupport_subset hd))
  intro K α S ⟨hroots, hsupp⟩ n st hH p I hI x
  let D (β : Label d) : Label d := ⟨β.center, 2.50 * β.radius, β.generation⟩
  let R := 2.50 * (gammaStar S * S.r n / cRad d)
  let B := Metric.closedBall x (Real.sqrt d + 1.39 * R)
  let T := {i ∈ I | i.center ∈ B}
  have hT : T.Finite := by
    refine ((hH.1.2 B Metric.isBounded_closedBall).image D).subset ?_
    rintro i ⟨hi, hB⟩
    obtain ⟨β, hβ, hβi⟩ := hroots n st hH p (hI hi)
    exact ⟨β, ⟨hβ, (congrArg Label.center hβi).symm ▸ hB⟩, hβi⟩
  refine ⟨hT.toFinset, fun i hi => (hT.mem_toFinset.mp hi).1, ?_⟩
  intro y hy i hi
  have hi' := hI hi.1
  have hnonzero : annularRamp p st i y ≠ 0 := fun hz =>
    hi.2 (by simp only [hz, sub_zero])
  have hyi : vecEuclideanNorm (y - i.center) < 1.39 * i.radius :=
    hsupp n st hH p i hi' (subset_tsupport _ hnonzero)
  obtain ⟨β, hβ, hβi⟩ := hroots n st hH p hi'
  have hβr : i.radius ≤ R := by
    rw [← hβi]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (le_div_iff₀ (cRad_pos d)).mpr
    rw [mul_comm]
    have hmono := (holeScale_radius_mono S) (hH.1.1 β hβ).2.2
    exact (label_radius_le_stage_mul S hH hβ).trans
      (mul_le_mul_of_nonneg_left hmono (gammaStar_pos S).le)
  apply hT.mem_toFinset.mpr
  refine ⟨hi.1, ?_⟩
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  have hyn : ‖y - x‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)
  have hyx : vecEuclideanNorm (y - x) ≤ Real.sqrt d := by
    have h := (vecEuclideanNorm_le_sqrt_natCast_mul_norm (y - x)).trans
      (mul_le_mul_of_nonneg_left hyn (Real.sqrt_nonneg _))
    simpa only [mul_one] using h
  have htri := euclidean_dist_triangle i.center y x
  rw [vecEuclideanNorm_sub_comm i.center y] at htri
  have h := mul_le_mul_of_nonneg_left hβr (by norm_num : (0 : ℝ) ≤ 1.39)
  exact (norm_le_vecEuclideanNorm _).trans (by linarith only [htri, hyi, hyx, h])

/-- The bounds on the product in Section 11 hold also on
the closure of the obstacle. -/
theorem piAnn_continuous_and_bounds (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d),
      Continuous (piAnn p st) ∧
      (∀ x, piAnn p st x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ Vext p st.labels, piAnn p st x = 0) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and
    (annular_product_locally_finite hd) (oldObstacle_subset_root_inner_balls hd))
  intro K α S ⟨hfin, hrootCover⟩ n st hH p
  have hlocal (x : Vec d) :
      ∃ t : Finset (Label d), (↑t : Set (Label d)) ⊆ oldRoots p st ∧
        ∀ y ∈ Metric.ball x 1, piAnn p st y = ∏ i ∈ t, (1 - annularRamp p st i y) := by
    obtain ⟨t, ht, hsub⟩ := hfin n st hH p (oldRoots p st) le_rfl x
    exact ⟨t, ht, fun y hy => finprod_mem_eq_prod_of_subset _ (hsub y hy) ht⟩
  have hcont : Continuous (piAnn p st) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨t, _, ht⟩ := hlocal x
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x 1 := Metric.ball_mem_nhds x zero_lt_one
    refine (continuousAt_congr (hnear.mono ht)).mpr ?_
    exact (continuous_finsetProd _ fun i _ =>
      continuous_const.sub (annularRamp_continuous_and_mem_Icc p st i).1).continuousAt
  refine ⟨hcont, ?_, ?_⟩
  · intro x
    obtain ⟨t, _, ht⟩ := hlocal x
    rw [ht x (Metric.mem_ball_self zero_lt_one)]
    have hl : ∀ i ∈ t, 0 ≤ 1 - annularRamp p st i x := fun i _ =>
      sub_nonneg.mpr ((annularRamp_continuous_and_mem_Icc p st i).2 x).2
    have hu : ∀ i ∈ t, 1 - annularRamp p st i x ≤ 1 := fun i _ =>
      sub_le_self _ ((annularRamp_continuous_and_mem_Icc p st i).2 x).1
    exact ⟨Finset.prod_nonneg hl, Finset.prod_le_one₀ hl hu⟩
  · have hzero : oldObstacle p st.labels ⊆ (piAnn p st) ⁻¹' {0} := by
      intro x hx
      obtain ⟨i, hi, hr, hxi⟩ := hrootCover n st hH p x hx
      have hRamp := annularRamp_eq_one p st hr hxi
      obtain ⟨t, ht, hsub⟩ := hfin n st hH p (oldRoots p st) le_rfl x
      have hit : i ∈ t := hsub x (Metric.mem_ball_self zero_lt_one) ⟨hi, by
        change 1 - annularRamp p st i x ≠ 1
        rw [hRamp, sub_self]
        exact zero_ne_one⟩
      change piAnn p st x = 0
      rw [piAnn, finprod_mem_eq_prod_of_subset _ (hsub x (Metric.mem_ball_self zero_lt_one)) ht]
      exact Finset.prod_eq_zero hit (by rw [hRamp, sub_self])
    intro x hx
    have hx' : x ∈ closure (oldObstacle p st.labels) := by
      simpa only [Vext, mem_compl_iff, not_not] using hx
    exact closure_minimal hzero (isClosed_singleton.preimage hcont) hx'

end IsotropicDrift.Construction

end
