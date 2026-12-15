/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.Tiles
public import IsotropicDrift.Construction.HarnackFaces
import IsotropicDrift.Foundations.FacesCore.ReflectedSobolev
import IsotropicDrift.Foundations.RoughGradient.Algebra
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Reflected coefficients and forcing

The fields in Section 8 and the near-identity and forcing
properties in the paper.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped BigOperators ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

/-- A function given on the disjoint open reflected tiles. -/
@[expose] noncomputable def onFaceTiles {E : Type*} [AddCommMonoid E]
    (y : Vec d) (h : ℝ) (f : (Fin d → SignType) → Vec d → E) (x : Vec d) : E :=
  ∑ ε, (faceTile y h ε).indicator (f ε) x

/-- The transpose is used on the odd tiles. -/
@[expose] noncomputable def faceOrientedCoeff (ε : Fin d → SignType) (a : Mat d) : Mat d :=
  if faceTileParity ε = 1 then a else aᵀ

/-- The reflected coefficient of Section 8. -/
@[expose] noncomputable def faceReflectedCoeff (y : Vec d) (h : ℝ) (a : Vec d → Mat d) : Vec d → Mat d :=
  onFaceTiles y h fun ε x => faceTileMatrix ε * faceOrientedCoeff ε (a (reflectPoint y h ε x)) * faceTileMatrix ε

/-- The reflected forcing of Section 8. -/
@[expose] noncomputable def faceReflectedForcing (y : Vec d) (h : ℝ) (a : Vec d → Mat d)
    (G Y : Vec d → Vec d) : Vec d → Vec d :=
  onFaceTiles y h fun ε x =>
    (1 / 2 : ℝ) • (faceTileMatrix ε *ᵥ
      (faceTileParity ε • (faceOrientedCoeff ε (a (reflectPoint y h ε x)) *ᵥ G (reflectPoint y h ε x)) -
        Y (reflectPoint y h ε x)))

theorem onFaceTiles_apply {E : Type*} [AddCommMonoid E] (y : Vec d) {h : ℝ} (hh : 0 < h)
    (f : (Fin d → SignType) → Vec d → E) (ε : Fin d → SignType) {x : Vec d}
    (hx : x ∈ faceTile y h ε) : onFaceTiles y h f x = f ε x := by
  classical
  rw [onFaceTiles, Finset.sum_eq_single ε]
  · exact indicator_of_mem hx _
  · intro δ _ hδε
    apply indicator_of_notMem
    exact fun hd => Set.disjoint_left.mp (faceTile_disjoint y hh hδε) hd hx
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem restrict_threeCube_eq_sum_tiles (y : Vec d) {h : ℝ} (hh : 0 < h) :
    volumeOn (cube y (3 * h)) = Measure.sum fun ε : Fin d → SignType => volumeOn (faceTile y h ε) := by
  have hu : cube y (3 * h) =ᵐ[volume] ⋃ ε : Fin d → SignType, faceTile y h ε := by
    have hsub := iUnion_subset (faceTile_subset_threeCube y hh)
    have hnull := measure_eq_zero_iff_ae_notMem.mp (volume_threeCube_sdiff_faceTiles y hh)
    filter_upwards [hnull] with x hx
    exact propext ⟨fun hx3 => by by_contra hn; exact hx ⟨hx3, hn⟩, fun hxU => hsub hxU⟩
  rw [volumeOn, Measure.restrict_congr_set hu, Measure.restrict_iUnion (faceTile_disjoint y hh)
    (fun ε => (faceTile_isOpen y h ε).measurableSet)]

/-- Transfer an a.e. fact on a tile to and from the central cube. -/
theorem measurePreserving_reflectPoint_cube (y : Vec d) (h : ℝ) (ε : Fin d → SignType) :
    MeasurePreserving (reflectPoint y h ε) (volumeOn (cube y h)) (volumeOn (faceTile y h ε)) := by
  rw [← reflectPoint_image_cube_eq]
  exact (measurePreserving_reflectPoint y h ε).restrict_image_emb (reflectPoint_measurableEmbedding y h ε) _

theorem measurePreserving_reflectPoint_tile (y : Vec d) (h : ℝ) (ε : Fin d → SignType) :
    MeasurePreserving (reflectPoint y h ε) (volumeOn (faceTile y h ε)) (volumeOn (cube y h)) := by
  have hm := (measurePreserving_reflectPoint y h ε).restrict_image_emb (reflectPoint_measurableEmbedding y h ε)
    (faceTile y h ε)
  have he : reflectPoint y h ε '' (faceTile y h ε) = cube y h := by
    rw [← reflectPoint_image_cube_eq, ← Set.image_comp,
      show reflectPoint y h ε ∘ reflectPoint y h ε = id from funext (reflectPoint_involutive y h ε), image_id]
  rwa [he] at hm

/-- The reflected obstacle at the set level from Section 8. -/
@[expose] def faceReflectedSet (y : Vec d) (h : ℝ) (K : Set (Vec d)) : Set (Vec d) :=
  ⋃ ε : Fin d → SignType, reflectPoint y h ε '' K

theorem mem_faceReflectedSet_iff {y : Vec d} {h : ℝ} (hh : 0 < h) {K : Set (Vec d)}
    (hK : K ⊆ cube y h) (ε : Fin d → SignType) {x : Vec d} (hx : x ∈ faceTile y h ε) :
    x ∈ faceReflectedSet y h K ↔ reflectPoint y h ε x ∈ K := by
  constructor
  · intro hmem
    obtain ⟨δ, z, hz, hzx⟩ := mem_iUnion.mp hmem
    have hxδ : x ∈ faceTile y h δ := hzx ▸ reflectPoint_image_cube y h δ (hK hz)
    have he : δ = ε := by
      by_contra hn
      exact Set.disjoint_left.mp (faceTile_disjoint y hh hn) hxδ hx
    subst δ
    rw [← hzx, reflectPoint_involutive]
    exact hz
  · intro hmem
    exact mem_iUnion.mpr ⟨ε, reflectPoint y h ε x, hmem, reflectPoint_involutive y h ε x⟩

theorem measurableSet_faceReflectedSet (y : Vec d) (h : ℝ) {K : Set (Vec d)} (hK : MeasurableSet K) :
    MeasurableSet (faceReflectedSet y h K) :=
  MeasurableSet.iUnion fun ε => (reflectPoint_measurableEmbedding y h ε).measurableSet_image.mpr hK

private theorem vecEuclideanNorm_faceTileMatrix (ε : Fin d → SignType) (v : Vec d) :
    vecEuclideanNorm (faceTileMatrix ε *ᵥ v) = vecEuclideanNorm v := by
  unfold vecEuclideanNorm
  rw [vecNormSq_faceTileMatrix]

private theorem op_bound_orientation (ε : Fin d → SignType) {A : Mat d} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ ξ, vecEuclideanNorm (matVecMul A ξ) ≤ M * vecEuclideanNorm ξ) :
    ∀ ξ, vecEuclideanNorm (matVecMul (faceOrientedCoeff ε A) ξ) ≤ M * vecEuclideanNorm ξ := by
  unfold faceOrientedCoeff
  split_ifs
  · exact hA
  · exact RoughGradient.vecEuclideanNorm_matVecMul_transpose_le hM hA

private theorem op_bound_tile_conj (ε : Fin d → SignType) {A : Mat d} {M : ℝ}
    (hA : ∀ ξ, vecEuclideanNorm (matVecMul A ξ) ≤ M * vecEuclideanNorm ξ) :
    ∀ ξ, vecEuclideanNorm
      (matVecMul (faceTileMatrix ε * A * faceTileMatrix ε) ξ) ≤ M * vecEuclideanNorm ξ := by
  intro ξ
  change vecEuclideanNorm ((faceTileMatrix ε * A * faceTileMatrix ε) *ᵥ ξ) ≤ _
  rw [← mulVec_mulVec, ← mulVec_mulVec, vecEuclideanNorm_faceTileMatrix,
    ← vecEuclideanNorm_faceTileMatrix ε ξ]
  exact hA (faceTileMatrix ε *ᵥ ξ)

private theorem symmPart_orientation (ε : Fin d → SignType) (A : Mat d) :
    symmPart (faceOrientedCoeff ε A) = symmPart A := by
  unfold faceOrientedCoeff
  split_ifs
  · rfl
  · simp only [symmPart_eq_smul_add_transpose, matTranspose, transpose_transpose, add_comm Aᵀ A]

private theorem symmPart_tile_conj (ε : Fin d → SignType) (A : Mat d) :
    symmPart (faceTileMatrix ε * A * faceTileMatrix ε) =
      faceTileMatrix ε * symmPart A * faceTileMatrix ε := by
  simp only [symmPart_eq_smul_add_transpose, matTranspose, transpose_mul, faceTileMatrix_transpose,
    Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_assoc]

private theorem perturbation_tile_conj (ε : Fin d → SignType) {A : Mat d} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ ξ, vecEuclideanNorm (matVecMul (A - 1) ξ) ≤ c * vecEuclideanNorm ξ) :
    ∀ ξ, vecEuclideanNorm (matVecMul (faceTileMatrix ε * faceOrientedCoeff ε A * faceTileMatrix ε - 1) ξ) ≤
      c * vecEuclideanNorm ξ := by
  have he : faceOrientedCoeff ε (A - 1) = faceOrientedCoeff ε A - 1 := by
    unfold faceOrientedCoeff
    split_ifs <;> simp only [transpose_sub, transpose_one]
  have h : faceTileMatrix ε * (faceOrientedCoeff ε A - 1) * faceTileMatrix ε =
      faceTileMatrix ε * faceOrientedCoeff ε A * faceTileMatrix ε - 1 := by
    rw [mul_sub, sub_mul, mul_one, faceTileMatrix_mul_self]
  rw [← h, ← he]
  exact op_bound_tile_conj ε (op_bound_orientation ε hc hA)

/-- Reflection preserves qualitative boundedness and ellipticity, and the
same near-identity allowance on the exterior (Section 8). -/
theorem isNearIdentityOff_faceReflectedCoeff {y : Vec d} {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    {K : Set (Vec d)} (hK : MeasurableSet K) (hKQ : K ⊆ cube y h)
    {a : Vec d → Mat d} (ha : IsNearIdentityOff c (cube y h) K a) :
    IsNearIdentityOff c (cube y (3 * h)) (faceReflectedSet y h K) (faceReflectedCoeff y h a) := by
  let U := cube y (3 * h)
  let D := faceReflectedSet y h K
  let a' := faceReflectedCoeff y h a
  have hD : MeasurableSet D := measurableSet_faceReflectedSet y h hK
  have hsum := restrict_threeCube_eq_sum_tiles y hh
  have href (ε : Fin d → SignType) {p : Vec d → Prop} (hp : ∀ᵐ x ∂volumeOn (cube y h), p x) :
      ∀ᵐ x ∂volumeOn (faceTile y h ε), p (reflectPoint y h ε x) :=
    (measurePreserving_reflectPoint_tile y h ε).quasiMeasurePreserving.ae hp
  have hx (ε : Fin d → SignType) := ae_restrict_mem (μ := volume) (faceTile_isOpen y h ε).measurableSet
  have hef (ε : Fin d → SignType) (x : Vec d) (hx : x ∈ faceTile y h ε) :
      a' x = faceTileMatrix ε * faceOrientedCoeff ε (a (reflectPoint y h ε x)) * faceTileMatrix ε :=
    onFaceTiles_apply y hh _ ε hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    let : SecondCountableTopology (Mat d) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    let r := ha.1.mk a
    have hrm := ha.1.stronglyMeasurable_mk.measurable
    have hr : r =ᵐ[volumeOn (cube y h)] a := ha.1.ae_eq_mk.symm
    have hm : Measurable (faceReflectedCoeff y h r) := by
      refine Measurable.of_eval_matrix _ fun i j => ?_
      unfold faceReflectedCoeff onFaceTiles
      simp only [Matrix.sum_apply]
      apply Finset.measurable_sum
      intro ε _
      have hϵ := hrm.comp (measurePreserving_reflectPoint y h ε).measurable
      have h' : Measurable fun x => faceOrientedCoeff ε (r (reflectPoint y h ε x)) := by
        unfold faceOrientedCoeff
        split_ifs
        · exact hϵ
        · exact (continuous_id.matrix_transpose : Continuous (fun a : Mat d => aᵀ)).measurable.comp hϵ
      have hcj : Continuous (fun m : Mat d => faceTileMatrix ε * m * faceTileMatrix ε) :=
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
      exact ((hcj.measurable.comp h').indicator (faceTile_isOpen y h ε).measurableSet).eval_matrix
    refine hm.aestronglyMeasurable.congr ?_
    change ∀ᵐ x ∂volumeOn U, faceReflectedCoeff y h r x = a' x
    rw [hsum, Measure.ae_sum_iff]
    intro ε
    filter_upwards [hx ε, href ε hr] with x hx' hx''
    rw [hef ε x hx', show faceReflectedCoeff y h r x = _ from onFaceTiles_apply y hh _ ε hx', hx'']
  · obtain ⟨M, hM⟩ := ha.2.1
    refine ⟨max M 0, ?_⟩
    change ∀ᵐ x ∂volumeOn U, ∀ ξ, vecEuclideanNorm (matVecMul (a' x) ξ) ≤ max M 0 * vecEuclideanNorm ξ
    rw [hsum, Measure.ae_sum_iff]
    intro ε
    filter_upwards [hx ε, href ε hM] with x hx' hm
    rw [hef ε x hx']
    exact op_bound_tile_conj ε (op_bound_orientation ε (le_max_right _ _) fun ξ =>
      (hm ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _)))
  · obtain ⟨μ, hμ, hM⟩ := ha.2.2.1
    refine ⟨μ, hμ, ?_⟩
    change ∀ᵐ x ∂volumeOn U, ∀ ξ, μ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a' x)) ξ)
    rw [hsum, Measure.ae_sum_iff]
    intro ε
    filter_upwards [hx ε, href ε hM] with x hx' hm
    rw [hef ε x hx', symmPart_tile_conj, symmPart_orientation]
    intro ξ
    have he : vecDot ξ (matVecMul (faceTileMatrix ε * symmPart (a (reflectPoint y h ε x)) * faceTileMatrix ε) ξ) =
        vecDot (faceTileMatrix ε *ᵥ ξ) (matVecMul (symmPart (a (reflectPoint y h ε x))) (faceTileMatrix ε *ᵥ ξ)) := by
      change ξ ⬝ᵥ ((faceTileMatrix ε * _ * faceTileMatrix ε) *ᵥ ξ) = _
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      change (ξ ᵥ* faceTileMatrix ε) ⬝ᵥ _ = _
      rw [← mulVec_transpose, faceTileMatrix_transpose]
      rfl
    rw [he, ← vecNormSq_faceTileMatrix ε ξ]
    exact hm _
  · change ∀ᵐ x ∂volumeOn (U \ D), _
    have hExt : ∀ᵐ x ∂volumeOn (cube y h), x ∉ K → ∀ ξ,
        vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ 2 * c * vecEuclideanNorm ξ := by
      apply (ae_restrict_iff' hK.compl).mp
      rw [volumeOn, Measure.restrict_restrict hK.compl, inter_comm]
      exact ha.2.2.2
    have hExt' : ∀ᵐ x ∂volumeOn U, x ∉ D → ∀ ξ,
        vecEuclideanNorm (matVecMul (a' x - 1) ξ) ≤ 2 * c * vecEuclideanNorm ξ := by
      rw [hsum, Measure.ae_sum_iff]
      intro ε
      filter_upwards [hx ε, href ε hExt] with x hx' hm hnot
      rw [hef ε x hx']
      exact perturbation_tile_conj ε (by positivity) (hm (mt (mem_faceReflectedSet_iff hh hKQ ε hx').mpr hnot))
    have hExt'' := (ae_restrict_iff' hD.compl).mpr hExt'
    rwa [volumeOn, Measure.restrict_restrict hD.compl, inter_comm] at hExt''

end IsotropicDrift.Foundations.FacesCore
