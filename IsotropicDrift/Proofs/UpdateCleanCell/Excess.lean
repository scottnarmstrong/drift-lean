/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Cover.Coefficient

/-!
# The excess hypothesis of `t.constitutive` on a clean cell

The paper, Section 11: an integer-centered cube `Q ⊆ U` of side
`h = r_{n-2}` lies in `w + 4 r_n □₀` and misses `⋃𝒫_n`, so `a_n^{∂Q} = (a_n)^{∂Q}_{σ_n}`
(Definition `d.face`), and `(H4)(a)` at `w` with `j = n - 2` applies.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateCleanCell

open IsotropicDrift.Construction

variable {d : ℕ}

/-- Cubes with the same centre are nested by side. -/
theorem cube_mono_side {x : PDE.Vec d} {R R' : ℝ} (h : R ≤ R') : cube x R ⊆ cube x R' := by
  intro y hy i _
  have := hy i (mem_univ i)
  exact ⟨by linarith only [this.1, h], by linarith only [this.2, h]⟩

/-- The continuing material is part of the pending material. -/
theorem continuingMaterial_subset (D : Set (Hole d)) (Pend : Set (PendingEntry d)) (j : ℤ) :
    continuingMaterial D Pend j ⊆ pendingMaterial D Pend := by
  intro x hx
  unfold continuingMaterial at hx
  unfold pendingMaterial
  simp only [mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨e, he, _, hx⟩ := hx
  exact ⟨e, he, hx⟩

/-- **The excess of the cube coefficient** (Section 11): `(H4)(a)` at `w` with
`j = n - 2` gives the excess bound of the face modification of `a_n` on `Q`. -/
theorem excess_of_goodEventBounds {p : ConstructionParams d} {n : ℕ} {σ : ℝ} {st : State d}
    {ω : Realization d} {w : Fin d → ℤ} {Pm : Set (PDE.Vec d)}
    (h4 : GoodEventBounds p (holes p st.labels) n σ st ω w)
    (hR1 : pendingMaterial (holes p st.labels) st.pending ⊆ Pm) {y : Fin d → ℤ}
    (hQ : cube (latticePoint y) (p.rShifted n) ⊆ cube (latticePoint w) (4 * p.S.r n))
    (hclean : Disjoint (cube (latticePoint y) (p.rShifted n)) Pm) :
    ExcessAtMost (cube (latticePoint y) (p.rShifted n))
      (faceModified p.K st.labels (cube (latticePoint y) (p.rShifted n)) σ (st.coeff ω)) σ
      (p.epsLadder n 2) := by
  classical
  have hdisj : Disjoint (cube (latticePoint y) (p.rShifted n))
      (pendingMaterial (holes p st.labels) st.pending) :=
    hclean.mono_right hR1
  have hcont : Disjoint (cube (latticePoint y) (p.rShifted (n + 2 - 2)))
      (continuingMaterial (holes p st.labels) st.pending ((n : ℤ) - (2 : ℕ))) := by
    rw [Nat.add_sub_cancel]
    exact hdisj.mono_right (continuingMaterial_subset _ _ _)
  have hQ' : cube (latticePoint y) (p.rShifted (n + 2 - 2)) ⊆ cube (latticePoint w) (4 * p.S.r n) := by
    rw [Nat.add_sub_cancel]
    exact hQ
  have hex := h4.2.1 2 le_rfl y hQ' (Or.inr hcont)
  rw [Nat.add_sub_cancel] at hex
  refine Cover.excessAtMost_congr (fun x hx => ?_) hex
  have hxp : x ∉ pendingMaterial (holes p st.labels) st.pending := fun hm =>
    (Set.disjoint_left.mp hdisj) hx hm
  unfold cubeCoeff faceModified
  simp only [hxp, ite_false]

end IsotropicDrift.UpdateCleanCell

end
