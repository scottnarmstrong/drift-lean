/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Homogenization.Geometry.SignedPermutation
public import PDEFoundation.Ambient.Matrix
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Covariance
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-!
# Translation and signed-permutation covariance
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem injective_mapLabel {f : PDE.Vec d → PDE.Vec d} (hf : Function.Injective f) :
    Function.Injective (mapLabel f) := by
  intro a b h
  cases a with
  | mk a r k =>
    cases b with
    | mk b s l =>
      have hab := hf (congrArg Label.center h)
      have hrs := congrArg Label.radius h
      have hkl := congrArg Label.generation h
      cases hab
      cases hrs
      cases hkl
      rfl

private theorem admissible_map_homeomorph {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H)
    (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (he : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))
    (heCube : ∀ x y r, e x ∈ cube (e y) r ↔ x ∈ cube y r) :
    IsAdmissibleHierarchy S n (mapLabel e '' H) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact hH.1.1 β hβ
  · intro W hW
    have hpre : Bornology.IsBounded (e ⁻¹' W) := by
      rw [← e.image_symm]
      have hcomp : IsCompact (closure W) := Metric.isCompact_of_isClosed_isBounded
        isClosed_closure hW.closure
      exact (hcomp.image e.symm.continuous).isBounded.subset (image_mono subset_closure)
    have hsub : {β ∈ mapLabel e '' H | β.center ∈ W} ⊆
        mapLabel e '' {β ∈ H | β.center ∈ e ⁻¹' W} := by
      rintro _ ⟨⟨β, hβ, rfl⟩, hβW⟩
      exact ⟨β, ⟨hβ, hβW⟩, rfl⟩
    exact ((hH.1.2 _ hpre).image _).subset hsub
  · rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩ hne hgen
    have hβne : β ≠ β' := fun h => hne (congrArg _ h)
    simpa only [mapLabel, he] using hH.2.1 β hβ β' hβ' hβne hgen
  · rintro _ ⟨β, hβ, rfl⟩
    exact hH.2.2.1 β hβ
  · intro k y
    obtain ⟨y, rfl⟩ := e.surjective y
    have hsub :
        {β ∈ mapLabel e '' H | β.generation = k ∧ β.center ∈ cube (e y) (S.r k)} ⊆
          mapLabel e '' {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)} := by
      rintro _ ⟨⟨β, hβ, rfl⟩, hg, hc⟩
      exact ⟨β, ⟨hβ, hg, (heCube _ _ _).mp hc⟩, rfl⟩
    refine (encard_le_encard hsub).trans ?_
    rw [(injective_mapLabel e.injective).encard_image]
    exact hH.2.2.2 k y

private theorem addRight_cube (v x y : PDE.Vec d) (r : ℝ) :
    x + v ∈ cube (y + v) r ↔ x ∈ cube y r := by
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, Pi.add_apply]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
    fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩

/-- **`p.fixed`(f)**, translations (Section 7). -/
theorem fixed_translate (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ S n H _ L t => ∀ v : PDE.Vec d,
      IsAdmissibleHierarchy S n (mapLabel (· + v) '' H) ∧
        obstacleBalls t (mapBall (· + v) '' L) = mapBall (· + v) '' obstacleBalls t L := by
  have _ := hd
  apply forHierarchyScales_of_forall
  intro K α S n H hH A _ _ L hL t _ _ v
  let e : PDE.Vec d ≃ₜ PDE.Vec d := Homeomorph.addRight v
  have he (x y : PDE.Vec d) : PDE.vecEuclideanNorm (e x - e y) =
      PDE.vecEuclideanNorm (x - y) := by
    change PDE.vecEuclideanNorm ((x + v) - (y + v)) = _
    rw [add_sub_add_right_eq_sub]
  exact ⟨admissible_map_homeomorph hH e he (addRight_cube v),
    obstacleBalls_map_homeomorph e he t L n (list_generation_le hH hL)⟩

private theorem signedPerm_apply {R : PDE.Mat d} {σ : Equiv.Perm (Fin d)}
    {s : Fin d → ℝ} (hR : ∀ i j, R i j = if i = σ j then s j else 0)
    (x : PDE.Vec d) (i : Fin d) :
    PDE.matVecMul R x (σ i) = s i * x i := by
  classical
  rw [PDE.matVecMul_apply, Finset.sum_eq_single i]
  · rw [hR, ite_eq_left rfl]
  · intro j _ hji
    rw [hR, ite_eq_right (fun h => hji (σ.injective h.symm)), zero_mul]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

private theorem signedPerm_dist_cube {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (x y : PDE.Vec d) :
    PDE.vecEuclideanNorm (PDE.matVecMul R x - PDE.matVecMul R y) =
        PDE.vecEuclideanNorm (x - y) ∧
      ∀ r, PDE.matVecMul R x ∈ cube (PDE.matVecMul R y) r ↔ x ∈ cube y r := by
  classical
  obtain ⟨σ, s, hs, hσ⟩ := hR
  refine ⟨?_, ?_⟩
  · rw [PDE.vecEuclideanNorm, PDE.vecEuclideanNorm, PDE.vecNormSq_eq_sum_sq,
      PDE.vecNormSq_eq_sum_sq]
    congr 1
    calc
      _ = ∑ i, ((PDE.matVecMul R x - PDE.matVecMul R y) (σ i)) ^ 2 :=
        (Equiv.sum_comp σ _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Pi.sub_apply, signedPerm_apply hσ, signedPerm_apply hσ, Pi.sub_apply]
        rcases hs i with h | h <;> rw [h] <;> ring
  · intro r
    simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
    refine (σ.surjective.forall (p := fun i =>
      PDE.matVecMul R y i - r / 2 < PDE.matVecMul R x i ∧
        PDE.matVecMul R x i < PDE.matVecMul R y i + r / 2)).trans ?_
    apply forall_congr'
    intro i
    rw [signedPerm_apply hσ, signedPerm_apply hσ]
    rcases hs i with h | h
    · simp only [h, one_mul]
    · rw [h, neg_one_mul, neg_one_mul]
      exact ⟨fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩,
        fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩

/-- **`p.fixed`(f)**, signed permutations of the coordinates (Section 7). -/
theorem fixed_permute (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ S n H _ L t => ∀ R : PDE.Mat d,
      Homogenization.IsSignedPermutationMatrix R →
      IsAdmissibleHierarchy S n (mapLabel (PDE.matVecMul R) '' H) ∧
        obstacleBalls t (mapBall (PDE.matVecMul R) '' L) =
          mapBall (PDE.matVecMul R) '' obstacleBalls t L := by
  have _ := hd
  apply forHierarchyScales_of_forall
  intro K α S n H hH A _ _ L hL t _ _ R hR
  let e : PDE.Vec d ≃ₜ PDE.Vec d := Homogenization.signedPermutationHomeomorph R hR
  have he (x y : PDE.Vec d) : PDE.vecEuclideanNorm (e x - e y) =
      PDE.vecEuclideanNorm (x - y) := (signedPerm_dist_cube hR x y).1
  exact ⟨admissible_map_homeomorph hH e he (fun x y => (signedPerm_dist_cube hR x y).2),
    obstacleBalls_map_homeomorph e he t L n (list_generation_le hH hL)⟩

end IsotropicDrift.Construction
