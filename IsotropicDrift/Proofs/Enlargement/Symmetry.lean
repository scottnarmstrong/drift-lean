/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
public import Homogenization.Geometry.SignedPermutation
public import PDEFoundation.Ambient.Matrix
import IsotropicDrift.Proofs.Enlargement.Covariance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-!
# Translation and signed-permutation symmetry of the increasing removed sets
-/

public section

open Set Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem admissible_image {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H)
    (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (hdist : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))
    (hcube : ∀ x y r, e x ∈ cube (e y) r ↔ x ∈ cube y r) :
    IsAdmissibleHierarchy S n (mapLabel e '' H) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact hH.1.1 β hβ
  · intro W hW
    have hpre : Bornology.IsBounded (e ⁻¹' W) := by
      rw [← e.image_symm]
      exact ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hW.closure).image
        e.symm.continuous).isBounded.subset (image_mono subset_closure)
    apply ((hH.1.2 _ hpre).image (mapLabel e)).subset
    rintro _ ⟨⟨β, hβ, rfl⟩, hβW⟩
    exact ⟨β, ⟨hβ, hβW⟩, rfl⟩
  · rintro _ ⟨β, hβ, rfl⟩ _ ⟨γ, hγ, rfl⟩ hne hgen
    simpa only [mapLabel, hdist] using
      hH.2.1 β hβ γ hγ (fun heq => hne (congrArg _ heq)) hgen
  · rintro _ ⟨β, hβ, rfl⟩
    exact hH.2.2.1 β hβ
  · intro k y
    obtain ⟨y, rfl⟩ := e.surjective y
    refine (encard_le_encard (t := mapLabel e '' {β ∈ H |
      β.generation = k ∧ β.center ∈ cube y (S.r k)}) ?_).trans
        ((encard_image_le _ _).trans (hH.2.2.2 k y))
    rintro _ ⟨⟨β, hβ, rfl⟩, hg, hc⟩
    exact ⟨β, ⟨hβ, hg, (hcube _ _ _).mp hc⟩, rfl⟩

private theorem forEnlargement_of_forall
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → ℕ → Set (Label d) → Prop}
    (h : ∀ K α S n H, IsAdmissibleHierarchy S (n + 1) H → Ψ K α S n H) :
    ForEnlargement d Ψ := by
  unfold ForEnlargement ForHierarchyScales EventuallyDim EventuallyScales
  repeat' (first | apply Eventually.of_forall | intro)
  exact h _ _ _ _ _ ‹_›

private theorem translate_cube (v x y : PDE.Vec d) (r : ℝ) :
    x + v ∈ cube (y + v) r ↔ x ∈ cube y r := by
  simp only [cube, Set.mem_pi, mem_univ, forall_const, mem_Ioo, Pi.add_apply]
  apply forall_congr'
  intro i
  constructor <;> rintro ⟨hl, hu⟩ <;>
    exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- **`p.enlargement`(d)**, translations (Section 7). -/
theorem enlargement_translate (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ S n H => ∀ (v : PDE.Vec d) (i : Fin 8),
      IsAdmissibleHierarchy S (n + 1) (mapLabel (· + v) '' H) ∧
        wBalls n (mapLabel (· + v) '' H) i = mapBall (· + v) '' wBalls n H i := by
  have _ := hd
  apply forEnlargement_of_forall
  intro K α S n H hH v i
  let e : PDE.Vec d ≃ₜ PDE.Vec d := Homeomorph.addRight v
  have hs (x y : PDE.Vec d) : e x - e y = x - y := add_sub_add_right_eq_sub x y v
  exact ⟨admissible_image hH e (fun x y => congrArg PDE.vecEuclideanNorm (hs x y))
    (translate_cube v), wBalls_map_homeomorph e LinearMap.id hs (fun _ => rfl) n H i⟩

private theorem signedPerm_coord {R : PDE.Mat d} {σ : Equiv.Perm (Fin d)}
    {s : Fin d → ℝ} (hR : ∀ i j, R i j = if i = σ j then s j else 0)
    (x : PDE.Vec d) (i : Fin d) :
    PDE.matVecMul R x (σ i) = s i * x i := by
  classical
  rw [PDE.matVecMul_apply, Finset.sum_eq_single i, hR, ite_eq_left rfl]
  · intro j _ hji
    rw [hR, ite_eq_right (fun h => hji (σ.injective h.symm)), zero_mul]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

private theorem norm_matVecMul_of_signedPerm {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (x : PDE.Vec d) :
    PDE.vecEuclideanNorm (PDE.matVecMul R x) = PDE.vecEuclideanNorm x := by
  classical
  obtain ⟨σ, s, hs, hσ⟩ := hR
  simp only [PDE.vecEuclideanNorm, PDE.vecNormSq_eq_sum_sq]
  congr 1
  calc
    _ = ∑ i, (PDE.matVecMul R x (σ i)) ^ 2 := (Equiv.sum_comp σ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [signedPerm_coord hσ]
      rcases hs i with h | h <;> simp only [h, one_mul, neg_one_mul, neg_sq]

private theorem cube_matVecMul_of_signedPerm {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (x y : PDE.Vec d) (r : ℝ) :
    PDE.matVecMul R x ∈ cube (PDE.matVecMul R y) r ↔ x ∈ cube y r := by
  classical
  obtain ⟨σ, s, hs, hσ⟩ := hR
  simp only [cube, Set.mem_pi, mem_univ, forall_const, mem_Ioo]
  refine (σ.surjective.forall (p := fun i =>
    PDE.matVecMul R y i - r / 2 < PDE.matVecMul R x i ∧
      PDE.matVecMul R x i < PDE.matVecMul R y i + r / 2)).trans ?_
  apply forall_congr'
  intro i
  rw [signedPerm_coord hσ, signedPerm_coord hσ]
  rcases hs i with h | h
  · simp only [h, one_mul]
  · rw [h, neg_one_mul, neg_one_mul]
    constructor <;> rintro ⟨hl, hu⟩ <;>
      exact ⟨by linarith only [hu], by linarith only [hl]⟩

/-- **`p.enlargement`(d)**, signed permutations (Section 7). -/
theorem enlargement_permute (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ S n H => ∀ R : PDE.Mat d,
      Homogenization.IsSignedPermutationMatrix R → ∀ i : Fin 8,
      IsAdmissibleHierarchy S (n + 1) (mapLabel (PDE.matVecMul R) '' H) ∧
        wBalls n (mapLabel (PDE.matVecMul R) '' H) i =
          mapBall (PDE.matVecMul R) '' wBalls n H i := by
  have _ := hd
  apply forEnlargement_of_forall
  intro K α S n H hH R hR i
  let e := Homogenization.signedPermutationHomeomorph R hR
  let L := Matrix.toLin' R
  have hs (x y : PDE.Vec d) : e x - e y = L (x - y) := (map_sub L x y).symm
  have hn (x : PDE.Vec d) : PDE.vecEuclideanNorm (L x) = PDE.vecEuclideanNorm x :=
    norm_matVecMul_of_signedPerm hR x
  refine ⟨admissible_image hH e (fun x y => (congrArg PDE.vecEuclideanNorm (hs x y)).trans
    (hn (x - y))) (cube_matVecMul_of_signedPerm hR), wBalls_map_homeomorph e L hs hn n H i⟩

end IsotropicDrift.Construction

end
