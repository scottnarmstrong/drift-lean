/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.AffineCovariance
import IsotropicDrift.Foundations.CoarseGrainedPerm.Covariance
import IsotropicDrift.Foundations.CoarseGrainedPerm.EllipticOrth
import IsotropicDrift.Foundations.CoarseGrainedPerm.ExcessConj
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.AffineVolume

/-! # Covariance of the stage-zero event -/

public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations Foundations.PoincareForms

variable {d : ℕ}

private theorem translate_cube (v x : PDE.Vec d) (r : ℝ) :
    PDE.translateSet v (cube x r) = cube (x + v) r := by
  ext y
  rw [PDE.mem_translateSet_iff_sub_mem]
  constructor <;> intro h i hi
  · have hh := h i hi
    change x i - r / 2 < y i - v i ∧ y i - v i < x i + r / 2 at hh
    change x i + v i - r / 2 < y i ∧ y i < x i + v i + r / 2
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  · have hh := h i hi
    change x i + v i - r / 2 < y i ∧ y i < x i + v i + r / 2 at hh
    change x i - r / 2 < y i - v i ∧ y i - v i < x i + r / 2
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

private theorem signed_coord {R : PDE.Mat d} {π : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hR : ∀ i j, R i j = if i = π j then s j else 0) (x : PDE.Vec d) (i : Fin d) :
    (R *ᵥ x) (π i) = s i * x i := by
  classical
  rw [mulVec, dotProduct, Finset.sum_eq_single i]
  · rw [hR, ite_eq_left rfl]
  · intro j _ hji
    rw [hR, ite_eq_right (fun h => hji (π.injective h.symm)), zero_mul]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

private theorem signed_cube_mem {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (x y : PDE.Vec d) (r : ℝ) : R *ᵥ y ∈ cube (R *ᵥ x) r ↔ y ∈ cube x r := by
  obtain ⟨π, s, hs, hπ⟩ := hR
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
  refine (π.surjective.forall (p := fun i =>
    (R *ᵥ x) i - r / 2 < (R *ᵥ y) i ∧ (R *ᵥ y) i < (R *ᵥ x) i + r / 2)).trans ?_
  apply forall_congr'
  intro i
  rw [signed_coord hπ x i, signed_coord hπ y i]
  rcases hs i with h | h
  · rw [h, one_mul, one_mul]
  · rw [h, neg_one_mul, neg_one_mul]
    exact ⟨fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩,
      fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩

private theorem signed_cube_image {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (x : PDE.Vec d) (r : ℝ) :
    (fun y => R *ᵥ y) '' cube x r = cube (R *ᵥ x) r := by
  have he : Function.Surjective fun y => R *ᵥ y :=
    (Homogenization.signedPermutationHomeomorph R hR).surjective
  ext y
  obtain ⟨w, rfl⟩ := he y
  constructor
  · rintro ⟨v, hv, h⟩
    rw [← h]
    exact (signed_cube_mem hR x v r).2 hv
  · intro h
    exact ⟨w, (signed_cube_mem hR x w r).1 h, rfl⟩

private theorem signed_lattice_image {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (z : Fin d → ℤ) :
    ∃ z' : Fin d → ℤ, latticePoint z' = R *ᵥ latticePoint z := by
  classical
  obtain ⟨π, s, hs, hπ⟩ := hR
  refine ⟨fun i => if s (π.symm i) = 1 then z (π.symm i) else -z (π.symm i), ?_⟩
  ext i
  obtain ⟨j, rfl⟩ := π.surjective i
  rw [signed_coord hπ (latticePoint z) j]
  change ((if s (π.symm (π j)) = 1 then z (π.symm (π j))
    else -z (π.symm (π j)) : ℤ) : ℝ) = s j * (z j : ℝ)
  rw [π.symm_apply_apply]
  rcases hs j with h | h
  · simp only [h, ite_true, one_mul]
  · simp only [h, neg_one_mul]
    norm_num

private theorem signed_vecEuclideanNorm {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (x : PDE.Vec d) :
    PDE.vecEuclideanNorm (R *ᵥ x) = PDE.vecEuclideanNorm x := by
  obtain ⟨π, s, hs, hπ⟩ := hR
  simp only [PDE.vecEuclideanNorm, PDE.vecNormSq_eq_sum_sq]
  congr 1
  calc
    _ = ∑ i, ((R *ᵥ x) (π i)) ^ 2 := (Equiv.sum_comp π _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [signed_coord hπ x i]
      rcases hs i with h | h <;> simp only [h, one_mul, neg_one_mul, neg_sq]

private theorem avgLpNorm_cube_image (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (he : MeasurePreserving e volume volume)
    (x : PDE.Vec d) (r : ℝ) (hQ : e '' cube x r = cube (e x) r)
    (f : PDE.Vec d → ℝ) :
    avgLpNorm (2 * d : ℕ) (cube x r) (f ∘ e) =
      avgLpNorm (2 * d : ℕ) (cube (e x) r) f := by
  have hm := (he.restrict_image_emb e.measurableEmbedding (cube x r)).map_eq
  rw [hQ] at hm
  have hv : volume (cube x r) = volume (cube (e x) r) := by
    rw [DriftLimit.volume_cube, DriftLimit.volume_cube]
  unfold avgLpNorm
  rw [← e.measurableEmbedding.eLpNorm_map_measure, Measure.map_smul _
    e.continuous.measurable.aemeasurable, hm, hv]

private theorem excess_translate (v x : PDE.Vec d) (r : ℝ)
    {a : PDE.Vec d → PDE.Mat d} {σ ε : ℝ} (h : ExcessAtMost (cube x r) a σ ε) :
    ExcessAtMost (cube (x + v) r) (fun y => a (y - v)) σ ε := by
  obtain ⟨hData, A, hA, hε⟩ := h
  obtain ⟨_, _, μ, M, hell⟩ := isCGData_iff_exists_ellipticOn.mp hData
  have hp := PDE.measurePreserving_subRight_restrict_translateSet v (cube x r)
  have he : EllipticOn (PDE.translateSet v (cube x r)) (fun y => a (y - v)) μ M :=
    ⟨hell.aestronglyMeasurable.comp_measurePreserving hp, hell.pos,
      hp.quasiMeasurePreserving.ae hell.bound, hp.quasiMeasurePreserving.ae hell.elliptic⟩
  rw [translate_cube] at he
  let hQ := isOpenBoundedConvexDomain_cube (x + v) r
  refine ⟨isCGData_iff_exists_ellipticOn.mpr
    ⟨hQ.isOpen, hQ.isBoundedDomain.isBounded, μ, M, he⟩, A, ?_, hε⟩
  have hA' := ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA).translate v
  rw [translate_cube] at hA'
  exact (isCoarseGrainedMatrix_iff_isCoarseGrained _).mpr hA'

private theorem excess_shift (v x : PDE.Vec d) (r : ℝ)
    (a : PDE.Vec d → PDE.Mat d) (σ ε : ℝ) :
    ExcessAtMost (cube x r) (fun y => a (y + v)) σ ε ↔
      ExcessAtMost (cube (x + v) r) a σ ε := by
  constructor
  · intro h
    simpa only [sub_add_cancel] using excess_translate v x r h
  · intro h
    simpa only [sub_neg_eq_add, add_neg_cancel_right] using excess_translate (-v) (x + v) r h

private theorem excess_perm {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (x : PDE.Vec d) (r : ℝ) {a : PDE.Vec d → PDE.Mat d} {σ ε : ℝ}
    (h : ExcessAtMost (cube x r) a σ ε) :
    ExcessAtMost (cube (Rᵀ *ᵥ x) r) (fun y => Rᵀ * a (R *ᵥ y) * R) σ ε := by
  obtain ⟨hData, A, hA, hε⟩ := h
  obtain ⟨_, _, μ, M, hell⟩ := isCGData_iff_exists_ellipticOn.mp hData
  have hOrth := signedPermutation_transpose_mul_self hR
  have he := hell.orthogonal hOrth
  change EllipticOn ((fun y => Rᵀ *ᵥ y) '' cube x r)
    (fun y => Rᵀ * a (R *ᵥ y) * R) μ M at he
  have hRt : Homogenization.IsSignedPermutationMatrix Rᵀ := hR.transpose
  rw [signed_cube_image hRt] at he
  let hQ := isOpenBoundedConvexDomain_cube (Rᵀ *ᵥ x) r
  refine ⟨isCGData_iff_exists_ellipticOn.mpr
    ⟨hQ.isOpen, hQ.isBoundedDomain.isBounded, μ, M, he⟩,
    diagBlock Rᵀ * A * diagBlock R, ?_, ?_⟩
  · have hA' := ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA).orthogonal hOrth
    rw [signed_cube_image hRt] at hA'
    exact (isCoarseGrainedMatrix_iff_isCoarseGrained _).mpr hA'
  · rwa [matrixExcess_conj_diagBlock hOrth]

private theorem excess_perm_iff {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (x : PDE.Vec d) (r : ℝ) (a : PDE.Vec d → PDE.Mat d) (σ ε : ℝ) :
    ExcessAtMost (cube x r) (fun y => Rᵀ * a (R *ᵥ y) * R) σ ε ↔
      ExcessAtMost (cube (R *ᵥ x) r) a σ ε := by
  have hR₁ : Rᵀ * R = 1 := hR.transpose_mul_self
  have hR₂ : R * Rᵀ = 1 := hR.mul_transpose_self
  constructor
  · intro h
    have hRt : Homogenization.IsSignedPermutationMatrix Rᵀ := hR.transpose
    have hh := excess_perm hRt x r h
    have hcoeff : (fun y => R * (Rᵀ * a (R *ᵥ (Rᵀ *ᵥ y)) * R) * Rᵀ) = a := by
      funext y
      rw [mulVec_mulVec, hR₂, one_mulVec, mul_assoc Rᵀ (a y) R,
        ← mul_assoc R Rᵀ (a y * R), hR₂, one_mul, mul_assoc (a y) R Rᵀ, hR₂, mul_one]
    rw [transpose_transpose] at hh
    rwa [hcoeff] at hh
  · intro h
    have hh := excess_perm hR (R *ᵥ x) r h
    simpa only [mulVec_mulVec, hR₁, one_mulVec] using hh

private theorem stage_zero_event_transport (p : ConstructionParams d) (run : Run d)
    (e : PDE.Vec d ≃ₜ PDE.Vec d) (ℓ : (Fin d → ℤ) → (Fin d → ℤ))
    (hℓ : Function.Surjective ℓ) (hℓe : ∀ y, latticePoint (ℓ y) = e (latticePoint y))
    (hQ : ∀ x r, e '' cube x r = cube (e x) r) (ω ω' : Realization d)
    (hA : ∀ x r ε, ExcessAtMost (cube x r) ω'.a (run.sigma 0) ε ↔
      ExcessAtMost (cube (e x) r) ω.a (run.sigma 0) ε)
    (hb : ∀ x, avgLpNorm (2 * d : ℕ) (cube x (p.S.r 0))
        (fun y => PDE.vecEuclideanNorm (ω'.b (p.S.m 0) y)) =
      avgLpNorm (2 * d : ℕ) (cube (e x) (p.S.r 0))
        (fun y => PDE.vecEuclideanNorm (ω.b (p.S.m 0) y)))
    (z : Fin d → ℤ) :
    stageZeroGood p run z ω' ↔ stageZeroGood p run (ℓ z) ω := by
  have hsub (x : PDE.Vec d) (r : ℝ) :
      cube (e x) r ⊆ cube (latticePoint (ℓ z)) (4 * p.S.r 0) ↔
        cube x r ⊆ cube (latticePoint z) (4 * p.S.r 0) := by
    rw [hℓe z, ← hQ x r, ← hQ (latticePoint z), image_subset_image_iff e.injective]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k hk y hy
      obtain ⟨y, rfl⟩ := hℓ y
      rw [hℓe y] at hy ⊢
      exact (hA _ _ _).mp (h.1 k hk y ((hsub _ _).mp hy))
    · intro x hx
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [← hb x]
      exact h.2 x ((hsub _ _).mp hx)
  · intro h
    refine ⟨?_, ?_⟩
    · intro k hk y hy
      apply (hA _ _ _).mpr
      rw [← hℓe y]
      apply h.1 k hk (ℓ y)
      rw [hℓe y]
      exact (hsub _ _).mpr hy
    · intro x hx
      rw [hb x]
      exact h.2 (e x) ((hsub _ _).mpr hx)

private theorem stage_zero_event_shift (p : ConstructionParams d) (run : Run d)
    (v z : Fin d → ℤ) (ω : Realization d) :
    stageZeroGood p run z (ω.shift v) ↔ stageZeroGood p run (z + v) ω := by
  let e := Homeomorph.addRight (latticePoint v)
  have hQ (x : PDE.Vec d) (r : ℝ) : e '' cube x r = cube (e x) r :=
    (PDE.image_addRight_eq_translateSet _ _).trans (translate_cube _ _ _)
  have he : MeasurePreserving e volume volume :=
    measurePreserving_add_right volume (latticePoint v)
  apply stage_zero_event_transport p run e (fun y => y + v)
    (fun y => ⟨y - v, sub_add_cancel _ _⟩) ?_ hQ ω (ω.shift v) ?_ ?_ z
  · intro y
    ext i
    exact Int.cast_add _ _
  · intro x r ε
    exact excess_shift (latticePoint v) x r ω.a (run.sigma 0) ε
  · intro x
    exact avgLpNorm_cube_image e he x _ (hQ x _) (fun y => PDE.vecEuclideanNorm (ω.b (p.S.m 0) y))

private theorem stage_zero_event_perm (p : ConstructionParams d) (run : Run d)
    {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (z z' : Fin d → ℤ) (hz : latticePoint z' = PDE.matVecMul R (latticePoint z))
    (ω : Realization d) :
    stageZeroGood p run z (ω.perm R) ↔ stageZeroGood p run z' ω := by
  classical
  let e := Homogenization.signedPermutationHomeomorph R hR
  let ℓ (y : Fin d → ℤ) := (signed_lattice_image hR y).choose
  have hℓ (y : Fin d → ℤ) : latticePoint (ℓ y) = e (latticePoint y) :=
    (signed_lattice_image hR y).choose_spec
  have hinj : Function.Injective (latticePoint (d := d)) := by
    intro y w h
    ext i
    have hi : (y i : ℝ) = (w i : ℝ) := congrFun h i
    exact_mod_cast hi
  have hs : Function.Surjective ℓ := by
    intro y
    obtain ⟨w, hw⟩ := signed_lattice_image hR.transpose y
    refine ⟨w, hinj ?_⟩
    rw [hℓ, hw]
    change R *ᵥ (Rᵀ *ᵥ latticePoint y) = latticePoint y
    rw [mulVec_mulVec, show R * Rᵀ = 1 from hR.mul_transpose_self, one_mulVec]
  have hQ (x : PDE.Vec d) (r : ℝ) : e '' cube x r = cube (e x) r := signed_cube_image hR x r
  have he : MeasurePreserving e volume volume :=
    Homogenization.measurePreserving_matVecMul_signedPermutation hR
  rw [← hinj ((hℓ z).trans hz.symm)]
  apply stage_zero_event_transport p run e ℓ hs hℓ hQ ω (ω.perm R) ?_ ?_ z
  · intro x r ε
    exact excess_perm_iff hR x r ω.a (run.sigma 0) ε
  · intro x
    change avgLpNorm (2 * d : ℕ) (cube x (p.S.r 0))
      (fun y => PDE.vecEuclideanNorm (Rᵀ *ᵥ ω.b (p.S.m 0) (R *ᵥ y))) = _
    have hRt : Homogenization.IsSignedPermutationMatrix Rᵀ := hR.transpose
    simp only [signed_vecEuclideanNorm hRt]
    exact avgLpNorm_cube_image e he x _ (hQ x _) (fun y => PDE.vecEuclideanNorm (ω.b (p.S.m 0) y))

/-- The good events are covariant under translations and signed permutations
(Section 10). -/
theorem stage_zero_events_covariant (p : ConstructionParams d) (kit : Kit d) (run : Run d) :
    IsCovariantEvents (good p kit run 0) := by
  rw [good_zero]
  exact ⟨stage_zero_event_shift p run, fun _ hR => stage_zero_event_perm p run hR⟩

end IsotropicDrift.Construction

end
