/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Proofs.ContrPremises.OnlyLabelPairs
import all IsotropicDrift.Proofs.ContrPremises.OnlyLabelPairs
import IsotropicDrift.Foundations.RunObligations.HoleCovariance

/-!
# Graph node `d.face`

Section 10.  The *detector pairs* (material, detector) are the label pairs
`(B_{4 r̂_β}(x_β), B_{R_sep r̃_β}(x_β))`, the base pairs `(B, B)` of the pending entries and the
hole pairs `(D, B ∪ B_{1.85 r_D}(x_D))`; for a cube `Q`, `σ > 0` and a field `c`, the field
`c^{∂Q}_σ` equals `σ Id` on the material in `Q` of every pair whose open detector meets `∂Q`,
and `c` elsewhere.  The definition asserts that

* `c^{∂Q}_σ` is determined by `c` on `Q` and the pairs whose detectors meet `closure Q`
  (`graphNodeB_face_local`);
* `(cᵗ)^{∂Q}_σ = (c^{∂Q}_σ)ᵗ` (`graphNodeB_face_transpose`);
* `Q ↦ c^{∂Q}_σ` commutes with integer translations and signed permutations acting on `Q`,
  `c`, `ℋ` and `𝒫` together (`graphNodeB_face_shift`, `graphNodeB_face_perm`).

The field with all detector pairs is `Construction.fullFaceModified`; the stage coefficient
`a_n^{∂Q}` (`Construction.cubeCoeff`) is `fullFaceModified` of `a_n^𝒫`
(`Construction.cubeCoeff_eq_fullFaceModified`).  `graphNodeB_face_pairs` is the printed formula.
-/

public section

open Set Matrix PDE

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The detector pairs (material, detector) of `d.face` (Section 10). -/
@[expose] def graphNodeBDetectorPairs (K : DimensionalConstants d) (H : Set (Label d))
    (D : Set (Hole d)) (Pend : Set (PendingEntry d)) : Set (Set (Vec d) × Set (Vec d)) :=
  (fun β : Label d =>
      (eBall β.center (4 * (cRad d * β.radius)), eBall β.center (K.rSep * β.radius))) '' H ∪
    (fun e : PendingEntry d =>
      (eBall e.baseCenter e.baseRadius, eBall e.baseCenter e.baseRadius)) '' Pend ∪
    {q | ∃ h ∈ D, ∃ e ∈ Pend,
      (eBall h.rootCenter (1.85 * h.rootRadius) ∩ eBall e.baseCenter e.baseRadius).Nonempty ∧
        q = (h.carrier,
          eBall e.baseCenter e.baseRadius ∪ eBall h.rootCenter (1.85 * h.rootRadius))}

/-- The material of the three families is the union, over the pairs whose detector meets `∂Q`,
of the material in `Q`. -/
theorem graphNodeB_face_material (K : DimensionalConstants d) (H : Set (Label d))
    (D : Set (Hole d)) (Pend : Set (PendingEntry d)) (Q : Set (Vec d)) (x : Vec d) :
    x ∈ labelPairMaterial K H Q ∪ basePairMaterial Pend Q ∪ holePairMaterial D Pend Q ↔
      ∃ q ∈ graphNodeBDetectorPairs K H D Pend,
        (q.2 ∩ frontier Q).Nonempty ∧ x ∈ Q ∩ q.1 := by
  simp only [labelPairMaterial, basePairMaterial, holePairMaterial, mem_union, mem_iUnion,
    exists_prop]
  constructor
  · rintro ((⟨β, hβ, hm, hx⟩ | ⟨e, he, hm, hx⟩) | ⟨h, hh, e, he, hmeet, hm, hx⟩)
    · exact ⟨_, Or.inl (Or.inl ⟨β, hβ, rfl⟩), hm, hx⟩
    · exact ⟨_, Or.inl (Or.inr ⟨e, he, rfl⟩), hm, hx⟩
    · exact ⟨_, Or.inr ⟨h, hh, e, he, hmeet, rfl⟩, hm, hx⟩
  · rintro ⟨q, (⟨β, hβ, rfl⟩ | ⟨e, he, rfl⟩) | ⟨h, hh, e, he, hmeet, rfl⟩, hm, hx⟩
    · exact Or.inl (Or.inl ⟨β, hβ, hm, hx⟩)
    · exact Or.inl (Or.inr ⟨e, he, hm, hx⟩)
    · exact Or.inr ⟨h, hh, e, he, hmeet, hm, hx⟩

open scoped Classical in
/-- **`d.face`, the formula**: `c^{∂Q}_σ` is `σ Id` on the material in `Q` of every detector
pair whose open detector meets `∂Q`, and `c` elsewhere. -/
theorem graphNodeB_face_pairs (K : DimensionalConstants d) (H : Set (Label d))
    (D : Set (Hole d)) (Pend : Set (PendingEntry d)) (Q : Set (Vec d)) (σ : ℝ)
    (c : Vec d → Mat d) (x : Vec d) :
    fullFaceModified K H D Pend Q σ c x =
      if ∃ q ∈ graphNodeBDetectorPairs K H D Pend,
          (q.2 ∩ frontier Q).Nonempty ∧ x ∈ Q ∩ q.1
      then σ • (1 : Mat d) else c x := by
  unfold fullFaceModified
  exact if_congr (graphNodeB_face_material K H D Pend Q x) rfl rfl

/-- **`d.face`, locality** (Section 10): on `Q` the field `c^{∂Q}_σ` is determined
by `c` on `Q` and the detector pairs whose detectors meet `closure Q`. -/
theorem graphNodeB_face_local (K : DimensionalConstants d) {H H' : Set (Label d)}
    {D D' : Set (Hole d)} {Pend Pend' : Set (PendingEntry d)} {Q : Set (Vec d)} (σ : ℝ)
    {c c' : Vec d → Mat d} (hc : EqOn c c' Q)
    (hpairs : ∀ q : Set (Vec d) × Set (Vec d), (q.2 ∩ closure Q).Nonempty →
      (q ∈ graphNodeBDetectorPairs K H D Pend ↔ q ∈ graphNodeBDetectorPairs K H' D' Pend')) :
    EqOn (fullFaceModified K H D Pend Q σ c) (fullFaceModified K H' D' Pend' Q σ c') Q := by
  classical
  intro x hx
  have hiff : (∃ q ∈ graphNodeBDetectorPairs K H D Pend,
        (q.2 ∩ frontier Q).Nonempty ∧ x ∈ Q ∩ q.1) ↔
      ∃ q ∈ graphNodeBDetectorPairs K H' D' Pend',
        (q.2 ∩ frontier Q).Nonempty ∧ x ∈ Q ∩ q.1 := by
    refine exists_congr fun q => ?_
    constructor
    · rintro ⟨hq, hm, hxq⟩
      exact ⟨(hpairs q (hm.mono (inter_subset_inter_right _ frontier_subset_closure))).mp hq,
        hm, hxq⟩
    · rintro ⟨hq, hm, hxq⟩
      exact ⟨(hpairs q (hm.mono (inter_subset_inter_right _ frontier_subset_closure))).mpr hq,
        hm, hxq⟩
  rw [graphNodeB_face_pairs, graphNodeB_face_pairs]
  exact if_congr hiff rfl (hc hx)

/-- **`d.face`, transposition** (Section 10): `(cᵗ)^{∂Q}_σ = (c^{∂Q}_σ)ᵗ`. -/
theorem graphNodeB_face_transpose (K : DimensionalConstants d) (H : Set (Label d))
    (D : Set (Hole d)) (Pend : Set (PendingEntry d)) (Q : Set (Vec d)) (σ : ℝ)
    (c : Vec d → Mat d) :
    fullFaceModified K H D Pend Q σ (fun x => (c x)ᵀ) =
      fun x => (fullFaceModified K H D Pend Q σ c x)ᵀ := by
  classical
  funext x
  unfold fullFaceModified
  split
  · rw [transpose_smul, transpose_one]
  · rfl

private theorem graphNodeB_eBall_image (e : Vec d ≃ₜ Vec d)
    (he : ∀ x y, vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y))
    (y : Vec d) (r : ℝ) : e '' eBall y r = eBall (e y) r := by
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image]
  change vecEuclideanNorm (x - y) < r ↔ vecEuclideanNorm (e x - e y) < r
  rw [he]

/-- A hole moved by a homeomorphism. -/
@[expose] def graphNodeBMoveHole (e : Vec d ≃ₜ Vec d) (h : Hole d) : Hole d :=
  ⟨e '' h.carrier, e h.rootCenter, h.rootRadius⟩

/-- A label moved by a homeomorphism: the center moves. -/
@[expose] def graphNodeBMoveLabel (e : Vec d ≃ₜ Vec d) (β : Label d) : Label d :=
  ⟨e β.center, β.radius, β.generation⟩

/-- Covariance of `c^{∂Q}_σ` under a Euclidean isometry `e` acting on the cube, the labels, the
holes and the pending family, with the values of the field transformed by a map `T` which fixes
the scalar matrix `σ Id`. -/
theorem graphNodeB_face_isometry (e : Vec d ≃ₜ Vec d)
    (he : ∀ x y, vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y))
    (K : DimensionalConstants d) (H : Set (Label d)) (D : Set (Hole d))
    (Pend : Set (PendingEntry d)) (Q : Set (Vec d)) (σ : ℝ) {c c' : Vec d → Mat d}
    (T : Mat d → Mat d) (hT : T (σ • (1 : Mat d)) = σ • (1 : Mat d))
    (hc : ∀ x, c' (e x) = T (c x)) (x : Vec d) :
    fullFaceModified K (graphNodeBMoveLabel e '' H) (graphNodeBMoveHole e '' D)
        (PendingEntry.mapCenters e '' Pend) (e '' Q) σ c' (e x) =
      T (fullFaceModified K H D Pend Q σ c x) := by
  classical
  have hl : e x ∈ labelPairMaterial K (graphNodeBMoveLabel e '' H) (e '' Q) ↔
      x ∈ labelPairMaterial K H Q := by
    simp only [labelPairMaterial, graphNodeBMoveLabel, mem_iUnion, exists_prop,
      exists_mem_image, ← e.image_frontier, ← graphNodeB_eBall_image e he,
      ← image_inter e.injective, image_nonempty, e.injective.mem_set_image]
  have hb : e x ∈ basePairMaterial (PendingEntry.mapCenters e '' Pend) (e '' Q) ↔
      x ∈ basePairMaterial Pend Q := by
    simp only [basePairMaterial, PendingEntry.mapCenters, mem_iUnion, exists_prop,
      exists_mem_image, ← e.image_frontier, ← graphNodeB_eBall_image e he,
      ← image_inter e.injective, image_nonempty, e.injective.mem_set_image]
  have hh : e x ∈ holePairMaterial (graphNodeBMoveHole e '' D)
        (PendingEntry.mapCenters e '' Pend) (e '' Q) ↔ x ∈ holePairMaterial D Pend Q := by
    simp only [holePairMaterial, graphNodeBMoveHole, PendingEntry.mapCenters, mem_iUnion,
      exists_prop, exists_mem_image, ← e.image_frontier, ← graphNodeB_eBall_image e he,
      ← image_union, ← image_inter e.injective, image_nonempty, e.injective.mem_set_image]
  have hiff : e x ∈ labelPairMaterial K (graphNodeBMoveLabel e '' H) (e '' Q) ∪
        basePairMaterial (PendingEntry.mapCenters e '' Pend) (e '' Q) ∪
        holePairMaterial (graphNodeBMoveHole e '' D) (PendingEntry.mapCenters e '' Pend)
          (e '' Q) ↔
      x ∈ labelPairMaterial K H Q ∪ basePairMaterial Pend Q ∪ holePairMaterial D Pend Q := by
    simp only [mem_union, hl, hb, hh]
  unfold fullFaceModified
  simp only [hiff]
  split
  · exact hT.symm
  · exact hc x

/-- **`d.face`, integer translations** (Section 10): translating `Q`, `c`, the
labels, the holes and the pending family together translates `c^{∂Q}_σ`. -/
theorem graphNodeB_face_shift (K : DimensionalConstants d) (H : Set (Label d))
    (D : Set (Hole d)) (Pend : Set (PendingEntry d)) (Q : Set (Vec d)) (σ : ℝ)
    (c : Vec d → Mat d) (z : Fin d → ℤ) :
    fullFaceModified K (Label.translate (-latticePoint z) '' H)
        ((fun h : Hole d => (⟨(· - latticePoint z) '' h.carrier,
          h.rootCenter - latticePoint z, h.rootRadius⟩ : Hole d)) '' D)
        (PendingEntry.mapCenters (· - latticePoint z) '' Pend)
        ((· - latticePoint z) '' Q) σ (shiftField z c) =
      shiftField z (fullFaceModified K H D Pend Q σ c) := by
  let e : Vec d ≃ₜ Vec d := Homeomorph.addRight (-latticePoint z)
  have he (x y : Vec d) : vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y) :=
    congrArg vecEuclideanNorm (add_sub_add_right_eq_sub x y (-latticePoint z))
  have hback (x : Vec d) : e x + latticePoint z = x := by
    change x + -latticePoint z + latticePoint z = x
    rw [add_assoc, neg_add_cancel, add_zero]
  have heq : (fun x : Vec d => x - latticePoint z) = e := by
    funext x
    exact sub_eq_add_neg _ _
  have hlab : Label.translate (-latticePoint z) = graphNodeBMoveLabel e := rfl
  have hhole : (fun h : Hole d => (⟨(· - latticePoint z) '' h.carrier,
      h.rootCenter - latticePoint z, h.rootRadius⟩ : Hole d)) = graphNodeBMoveHole e := by
    funext h
    unfold graphNodeBMoveHole
    rw [heq, show h.rootCenter - latticePoint z = e h.rootCenter from congrFun heq h.rootCenter]
  funext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [hlab, hhole, heq]
  change _ = fullFaceModified K H D Pend Q σ c (e x + latticePoint z)
  rw [hback]
  exact graphNodeB_face_isometry e he K H D Pend Q σ (c := c) (c' := shiftField z c) id rfl
    (fun y => by
      change c (e y + latticePoint z) = c y
      rw [hback]) x

/-- **`d.face`, signed permutations** (Section 10): acting with a signed
permutation on `Q`, `c`, the labels, the holes and the pending family together acts on
`c^{∂Q}_σ`. -/
theorem graphNodeB_face_perm (K : DimensionalConstants d) (H : Set (Label d))
    (D : Set (Hole d)) (Pend : Set (PendingEntry d)) (Q : Set (Vec d)) (σ : ℝ)
    (c : Vec d → Mat d) (R : Mat d) (hR : Homogenization.IsSignedPermutationMatrix R) :
    fullFaceModified K
        ((fun β : Label d => (⟨matVecMul Rᵀ β.center, β.radius, β.generation⟩ : Label d)) '' H)
        ((fun h : Hole d => (⟨matVecMul Rᵀ '' h.carrier, matVecMul Rᵀ h.rootCenter,
          h.rootRadius⟩ : Hole d)) '' D)
        (PendingEntry.perm R '' Pend) (matVecMul Rᵀ '' Q) σ
        (fun x => Rᵀ * c (matVecMul R x) * R) =
      fun x => Rᵀ * fullFaceModified K H D Pend Q σ c (matVecMul R x) * R := by
  let e := (Homogenization.signedPermutationHomeomorph R hR).symm
  have horth (y : Vec d) : vecEuclideanNorm (Rᵀ *ᵥ y) = vecEuclideanNorm y := by
    change Real.sqrt (dotProduct (Rᵀ *ᵥ y) (Rᵀ *ᵥ y)) = Real.sqrt (dotProduct y y)
    rw [← Matrix.dotProduct_transpose_mulVec Rᵀ y (Rᵀ *ᵥ y), Matrix.mulVec_mulVec,
      transpose_transpose, show R * Rᵀ = 1 from hR.mul_transpose_self, one_mulVec]
  have he (x y : Vec d) : vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y) := by
    change vecEuclideanNorm (Matrix.toLin' Rᵀ x - Matrix.toLin' Rᵀ y) = _
    rw [← map_sub]
    exact horth _
  have heq : matVecMul Rᵀ = e := rfl
  have hback (x : Vec d) : matVecMul R (e x) = x := e.symm_apply_apply x
  have hT : Rᵀ * (σ • (1 : Mat d)) * R = σ • (1 : Mat d) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, show Rᵀ * R = 1 from
      hR.transpose_mul_self]
  have hlab : (fun β : Label d =>
      (⟨e β.center, β.radius, β.generation⟩ : Label d)) = graphNodeBMoveLabel e := rfl
  have hhole : (fun h : Hole d =>
      (⟨e '' h.carrier, e h.rootCenter, h.rootRadius⟩ : Hole d)) = graphNodeBMoveHole e := rfl
  have hp : PendingEntry.perm R = PendingEntry.mapCenters e := rfl
  funext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [heq, hlab, hhole, hp, hback]
  exact graphNodeB_face_isometry e he K H D Pend Q σ (c := c)
    (c' := fun x => Rᵀ * c (matVecMul R x) * R) (fun m => Rᵀ * m * R) hT
    (fun y => by rw [hback]) x

/-- The holes of the translated or permuted hierarchy are the moved holes, so that in
`graphNodeB_face_shift` and `graphNodeB_face_perm` the holes `𝒟(ℋ)` move with `ℋ`. -/
theorem graphNodeB_face_holes (p : ConstructionParams d) (e : Vec d ≃ₜ Vec d)
    (he : ∀ x y, vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y))
    (H : Set (Label d)) (n : ℕ) (hn : ∀ β ∈ H, β.generation ≤ n) :
    holes p (graphNodeBMoveLabel e '' H) = graphNodeBMoveHole e '' holes p H :=
  holeSet_image e he H n hn

end IsotropicDrift.GraphNodesB

end
