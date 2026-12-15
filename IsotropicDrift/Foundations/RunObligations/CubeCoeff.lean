/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality

/-!
# Transpose and locality of the stage cube coefficient (Section 10)

The base pairs and the pairs attached to a pending base affect only the pending
material, on which the stage coefficient is already scalar (Section 10).
-/

public section

open Set Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Transposing the input realization and the skew field transposes the cube
coefficient (Section 10). -/
theorem cubeCoeff_transpose (K : DimensionalConstants d) (D : Set (Hole d))
    (st : State d) (ω : Realization d) (σ : ℝ) (Q : Set (PDE.Vec d)) :
    cubeCoeff K D
        { st with fields := { st.fields with h := fun x => (st.fields.h x)ᵀ } }
        { ω with a := fun x => (ω.a x)ᵀ } σ Q =
      fun x => (cubeCoeff K D st ω σ Q x)ᵀ := by
  classical
  funext x
  unfold cubeCoeff faceModified
  split
  · rw [Matrix.transpose_smul, Matrix.transpose_one]
  · dsimp only
    split
    · rw [Matrix.transpose_smul, Matrix.transpose_one]
    · simp only [State.coeff, gaugedCoeff, Matrix.transpose_sub, Matrix.transpose_smul]

/-- On the cube the value is determined by the gauged coefficient, pending
material on the cube and the labels whose detectors meet the closed cube
(Section 10). -/
theorem cubeCoeff_local (K : DimensionalConstants d) (σ : ℝ) {Q : Set (PDE.Vec d)}
    {D D' : Set (Hole d)} {st st' : State d} {ω ω' : Realization d}
    (ha : EqOn (st.coeff ω) (st'.coeff ω') Q)
    (hp : EqOn (· ∈ pendingMaterial D st.pending) (· ∈ pendingMaterial D' st'.pending) Q)
    (hlabels : ∀ β : Label d, (eBall β.center (K.rSep * β.radius) ∩ closure Q).Nonempty →
      (β ∈ st.labels ↔ β ∈ st'.labels)) :
    EqOn (cubeCoeff K D st ω σ Q) (cubeCoeff K D' st' ω' σ Q) Q := by
  classical
  intro x hx
  have hlabelMask :
      (x ∈ ⋃ β ∈ st.labels, ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
          Q ∩ eBall β.center (4 * (cRad d * β.radius))) ↔
      (x ∈ ⋃ β ∈ st'.labels, ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
          Q ∩ eBall β.center (4 * (cRad d * β.radius))) := by
    simp only [mem_iUnion]
    constructor
    · rintro ⟨β, hβ, hb, hxβ⟩
      exact ⟨β, (hlabels β (hb.mono (inter_subset_inter_right _ frontier_subset_closure))).mp hβ,
        hb, hxβ⟩
    · rintro ⟨β, hβ, hb, hxβ⟩
      exact ⟨β, (hlabels β (hb.mono (inter_subset_inter_right _ frontier_subset_closure))).mpr hβ,
        hb, hxβ⟩
  simp only [cubeCoeff, faceModified, hlabelMask, hp hx, ha hx]

private theorem ball_image (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (hd : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))
    (y : PDE.Vec d) (r : ℝ) :
    e '' eBall y r = eBall (e y) r := by
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image]
  change PDE.vecEuclideanNorm (x - y) < r ↔ PDE.vecEuclideanNorm (e x - e y) < r
  rw [hd]

private theorem pending_image (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (hd : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))
    (D : Set (Hole d)) (P : Set (PendingEntry d)) (x : PDE.Vec d) :
    e x ∈ pendingMaterial
      ((fun h : Hole d => (⟨e '' h.carrier, e h.rootCenter, h.rootRadius⟩ : Hole d)) '' D)
      (PendingEntry.mapCenters e '' P) ↔ x ∈ pendingMaterial D P := by
  simp only [pendingMaterial, mem_iUnion, exists_prop, exists_mem_image, region, mem_union]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  change (e x ∈ eBall (e p.baseCenter) p.baseRadius ∨
      ∃ h ∈ D, (eBall (e h.rootCenter) (1.85 * h.rootRadius) ∩
        eBall (e p.baseCenter) p.baseRadius).Nonempty ∧ e x ∈ e '' h.carrier) ↔ _
  simp only [← ball_image e hd, ← image_inter e.injective, image_nonempty, e.injective.mem_set_image]

private theorem face_image (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (hd : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))
    (K : DimensionalConstants d) (H : Set (Label d)) (Q : Set (PDE.Vec d)) (x : PDE.Vec d) :
    (e x ∈ ⋃ β ∈ (fun β : Label d => (⟨e β.center, β.radius, β.generation⟩ : Label d)) '' H,
      ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier (e '' Q)).Nonempty),
        (e '' Q) ∩ eBall β.center (4 * (cRad d * β.radius))) ↔
    (x ∈ ⋃ β ∈ H, ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
      Q ∩ eBall β.center (4 * (cRad d * β.radius))) := by
  simp only [mem_iUnion, exists_prop, exists_mem_image]
  apply exists_congr
  intro β
  apply and_congr_right
  intro _
  simp only [← e.image_frontier, ← ball_image e hd, ← image_inter e.injective,
    image_nonempty, e.injective.mem_set_image]

/-- Integer translations move the cube, labels, pending bases and holes together (Section 10). -/
theorem cubeCoeff_shift (K : DimensionalConstants d) (D : Set (Hole d))
    (st : State d) (ω : Realization d) (σ : ℝ) (Q : Set (PDE.Vec d)) (z : Fin d → ℤ) :
    cubeCoeff K
      ((fun h : Hole d => (⟨(· - latticePoint z) '' h.carrier,
        h.rootCenter - latticePoint z, h.rootRadius⟩ : Hole d)) '' D)
      (st.shift z) (ω.shift z) σ ((· - latticePoint z) '' Q) =
      shiftField z (cubeCoeff K D st ω σ Q) := by
  classical
  let e : PDE.Vec d ≃ₜ PDE.Vec d := Homeomorph.addRight (-latticePoint z)
  have hd (x y : PDE.Vec d) : PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y) :=
    congrArg PDE.vecEuclideanNorm (add_sub_add_right_eq_sub x y (-latticePoint z))
  funext x
  obtain ⟨x, rfl⟩ := e.surjective x
  have he : e x + latticePoint z = x := by
    change x + -latticePoint z + latticePoint z = x
    rw [add_assoc, neg_add_cancel, add_zero]
  have heq : (fun x : PDE.Vec d => x - latticePoint z) = e := by
    funext x
    exact sub_eq_add_neg _ _
  have hl : Label.translate (-latticePoint z) =
      (fun β : Label d => ⟨e β.center, β.radius, β.generation⟩) := rfl
  rw [heq]
  have hroot (h : Hole d) : h.rootCenter - latticePoint z = e h.rootCenter :=
    congrFun heq h.rootCenter
  simp only [cubeCoeff, faceModified, State.shift, hl, heq, hroot,
    shiftField, he, face_image e hd, pending_image e hd, State.coeff,
    gaugedCoeff, FieldPair.shift, Realization.shift]

private theorem orthogonal_norm {R : PDE.Mat d} (hR : Rᵀ * R = 1) (x : PDE.Vec d) :
    PDE.vecEuclideanNorm (PDE.matVecMul R x) = PDE.vecEuclideanNorm x := by
  change Real.sqrt (dotProduct (R *ᵥ x) (R *ᵥ x)) = Real.sqrt (dotProduct x x)
  rw [← Matrix.dotProduct_transpose_mulVec R x (R *ᵥ x), Matrix.mulVec_mulVec, hR,
    Matrix.one_mulVec]

/-- Signed permutations act simultaneously on the cube, state and hole geometry
and conjugate the coefficient (Section 10). -/
theorem cubeCoeff_perm (K : DimensionalConstants d) (D : Set (Hole d))
    (st : State d) (ω : Realization d) (σ : ℝ) (Q : Set (PDE.Vec d))
    (R : PDE.Mat d) (hR : Homogenization.IsSignedPermutationMatrix R) :
    cubeCoeff K
      ((fun h : Hole d => (⟨PDE.matVecMul Rᵀ '' h.carrier,
        PDE.matVecMul Rᵀ h.rootCenter, h.rootRadius⟩ : Hole d)) '' D)
      (st.perm R) (ω.perm R) σ (PDE.matVecMul Rᵀ '' Q) =
      fun x => Rᵀ * cubeCoeff K D st ω σ Q (PDE.matVecMul R x) * R := by
  classical
  let e := (Homogenization.signedPermutationHomeomorph R hR).symm
  have hd (x y : PDE.Vec d) : PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y) := by
    let L := Matrix.toLin' Rᵀ
    change PDE.vecEuclideanNorm (L x - L y) = _
    rw [← map_sub]
    exact orthogonal_norm (by rw [transpose_transpose]; exact hR.mul_transpose_self) _
  have heq : PDE.matVecMul Rᵀ = e := rfl
  have he (x : PDE.Vec d) : PDE.matVecMul R (e x) = x := e.symm_apply_apply x
  have hscalar : Rᵀ * (σ • (1 : PDE.Mat d)) * R = σ • (1 : PDE.Mat d) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, show Rᵀ * R = 1 from hR.transpose_mul_self]
  funext x
  obtain ⟨x, rfl⟩ := e.surjective x
  have hp : PendingEntry.perm R = PendingEntry.mapCenters e := rfl
  simp only [cubeCoeff, faceModified, State.perm, hp, heq, he x,
    face_image e hd, pending_image e hd]
  split
  · exact hscalar.symm
  · split
    · exact hscalar.symm
    · simp only [State.coeff, gaugedCoeff, Realization.perm, FieldPair.perm, he x,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

end IsotropicDrift.Construction

end
