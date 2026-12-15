/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State

/-!
# Only the label pairs of the face modification act (`p.cstep#only-label-pairs`, Section 10)

Definition `d.face` (Section 10) has three kinds of detector pairs (material, detector): the label
pairs `(B_{4 r̂_β}(x_β), B_{R_sep r̃_β}(x_β))`, the base pairs `(B, B)` of the pending entries,
and the hole pairs `(D, B ∪ B_{1.85 r_D}(x_D))` for the holes `D` with `B_{1.85 r_D}(x_D) ∩ B ≠ ∅`.
The field `c^{∂Q}_σ` is `σ Id` on the material in `Q` of every pair whose open detector meets
`∂Q`. The stage coefficient `a_n^𝒫` equals `σ_n Id` on `⋃𝒫_n`, which contains every base `B` and
every such hole `D` (they lie in `I_n(B)`). So the base and hole pairs replace nothing, and the
coefficient `cubeCoeff` of the construction, which applies only the label pairs, is the
face-modified coefficient of `d.face`: `cubeCoeff_eq_fullFaceModified`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The material in `Q` of the base pairs `(B, B)` of the pending entries whose base meets `∂Q`. -/
def basePairMaterial (Pend : Set (PendingEntry d)) (Q : Set (PDE.Vec d)) : Set (PDE.Vec d) :=
  ⋃ e ∈ Pend, ⋃ (_ : (eBall e.baseCenter e.baseRadius ∩ frontier Q).Nonempty),
    Q ∩ eBall e.baseCenter e.baseRadius

/-- The material in `Q` of the hole pairs `(D, B ∪ B_{1.85 r_D}(x_D))`, over the bases `B` of the
pending entries and the holes `D` with `B_{1.85 r_D}(x_D) ∩ B ≠ ∅`, whose open detector meets
`∂Q`. -/
def holePairMaterial (D : Set (Hole d)) (Pend : Set (PendingEntry d)) (Q : Set (PDE.Vec d)) :
    Set (PDE.Vec d) :=
  ⋃ h ∈ D, ⋃ e ∈ Pend,
    ⋃ (_ : (eBall h.rootCenter (1.85 * h.rootRadius) ∩ eBall e.baseCenter e.baseRadius).Nonempty),
    ⋃ (_ : ((eBall e.baseCenter e.baseRadius ∪ eBall h.rootCenter (1.85 * h.rootRadius)) ∩
        frontier Q).Nonempty),
      Q ∩ h.carrier

/-- The material in `Q` of the label pairs `(B_{4 r̂_β}(x_β), B_{R_sep r̃_β}(x_β))` whose detector
meets `∂Q`. -/
def labelPairMaterial (K : DimensionalConstants d) (H : Set (Label d)) (Q : Set (PDE.Vec d)) :
    Set (PDE.Vec d) :=
  ⋃ β ∈ H, ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
    Q ∩ eBall β.center (4 * (cRad d * β.radius))

open scoped Classical in
/-- The face modification of `d.face` with all three families of detector pairs, applied to a
field `c`: `σ Id` on the material of every pair whose detector meets `∂Q`, and `c` elsewhere. -/
noncomputable def fullFaceModified (K : DimensionalConstants d) (H : Set (Label d))
    (D : Set (Hole d)) (Pend : Set (PendingEntry d)) (Q : Set (PDE.Vec d)) (σ : ℝ)
    (c : PDE.Vec d → PDE.Mat d) : PDE.Vec d → PDE.Mat d :=
  fun x => if x ∈ labelPairMaterial K H Q ∪ basePairMaterial Pend Q ∪ holePairMaterial D Pend Q
    then σ • (1 : PDE.Mat d) else c x

/-- Every base of a pending entry lies in the pending material (`B ⊆ I_n(B)`). -/
theorem base_subset_pendingMaterial {D : Set (Hole d)} {Pend : Set (PendingEntry d)}
    {e : PendingEntry d} (he : e ∈ Pend) :
    eBall e.baseCenter e.baseRadius ⊆ pendingMaterial D Pend :=
  fun _ hx => mem_iUnion₂.mpr ⟨e, he, Or.inl hx⟩

/-- Every hole `D` with `B_{1.85 r_D}(x_D)` meeting the base `B` of a pending entry lies in the
pending material (`D ⊆ I_n(B)`). -/
theorem hole_subset_pendingMaterial {D : Set (Hole d)} {Pend : Set (PendingEntry d)}
    {e : PendingEntry d} (he : e ∈ Pend) {h : Hole d} (hh : h ∈ D)
    (hmeet : (eBall h.rootCenter (1.85 * h.rootRadius) ∩
      eBall e.baseCenter e.baseRadius).Nonempty) :
    h.carrier ⊆ pendingMaterial D Pend :=
  fun _ hx => mem_iUnion₂.mpr ⟨e, he, Or.inr (mem_iUnion₂.mpr ⟨h, hh,
    mem_iUnion.mpr ⟨hmeet, hx⟩⟩)⟩

/-- The material of the base and hole pairs lies in the pending material. -/
theorem basePair_union_holePair_subset (D : Set (Hole d)) (Pend : Set (PendingEntry d))
    (Q : Set (PDE.Vec d)) :
    basePairMaterial Pend Q ∪ holePairMaterial D Pend Q ⊆ pendingMaterial D Pend := by
  rintro x (hx | hx)
  · obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨_, hxB⟩ := mem_iUnion.mp hx
    exact base_subset_pendingMaterial he hxB.2
  · obtain ⟨h, hh, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hmeet, hx⟩ := mem_iUnion.mp hx
    obtain ⟨_, hx⟩ := mem_iUnion.mp hx
    exact hole_subset_pendingMaterial he hh hmeet hx.2

open scoped Classical in
/-- **`p.cstep#only-label-pairs`** (Section 10). The stage cube coefficient, which applies only the
label pairs after setting `σ_n Id` on the pending material, is the face-modified coefficient of
`d.face` with all detector pairs, applied to `a_n^𝒫`. -/
theorem cubeCoeff_eq_fullFaceModified (K : DimensionalConstants d) (D : Set (Hole d))
    (st : State d) (ω : Realization d) (σ : ℝ) (Q : Set (PDE.Vec d)) :
    cubeCoeff K D st ω σ Q = fullFaceModified K st.labels D st.pending Q σ
      (fun x => if x ∈ pendingMaterial D st.pending then σ • (1 : PDE.Mat d)
        else st.coeff ω x) := by
  funext x
  unfold cubeCoeff faceModified fullFaceModified labelPairMaterial
  have hsub := basePair_union_holePair_subset D st.pending Q
  by_cases h1 : x ∈ ⋃ β ∈ st.labels,
      ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
        Q ∩ eBall β.center (4 * (cRad d * β.radius))
  · simp only [h1, ↓reduceIte, mem_union, true_or]
  · by_cases h2 : x ∈ basePairMaterial st.pending Q ∪ holePairMaterial D st.pending Q
    · have hp := hsub h2
      have h3 : x ∈ pendingMaterial D st.pending := hp
      have h4 : x ∈ (⋃ β ∈ st.labels,
          ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
            Q ∩ eBall β.center (4 * (cRad d * β.radius))) ∪
          basePairMaterial st.pending Q ∪ holePairMaterial D st.pending Q := by
        rcases h2 with h | h
        exacts [Or.inl (Or.inr h), Or.inr h]
      simp only [h1, h3, h4, ↓reduceIte]
    · have hn : x ∉ (⋃ β ∈ st.labels,
          ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
            Q ∩ eBall β.center (4 * (cRad d * β.radius))) ∪
          basePairMaterial st.pending Q ∪ holePairMaterial D st.pending Q := by
        rintro ((h | h) | h)
        exacts [h1 h, h2 (Or.inl h), h2 (Or.inr h)]
      simp only [h1, hn, ↓reduceIte]

end IsotropicDrift.Construction

end
