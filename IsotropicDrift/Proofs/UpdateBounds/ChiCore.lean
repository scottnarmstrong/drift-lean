/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.HoleCount

/-!
# `p.update`, Step 2: `|χ_lin - 1|` from the bounds of `ψ_ν` and `w_{ν,D}` (Section 11)

At each point at most one selected hole of each root generation `≤ n` acts, so
`|χ_lin - 1| ≤ n_sub (A_ψ + (n + 1) A_w)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `|χ_lin - 1| ≤ n_sub (A_ψ + (n + 1) A_w)` almost everywhere. -/
theorem chiLin_sub_one_le {p : ConstructionParams d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
    {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {Aψ Aw : ℝ}
    (hAw : 0 ≤ Aw)
    (hcount : (selectedHoles p n Pm st ω).Countable)
    (hdisj : ∀ D ∈ selectedHoles p n Pm st ω, ∀ D' ∈ selectedHoles p n Pm st ω, D' ≠ D →
      holeGen p st.labels D' = holeGen p st.labels D →
      Disjoint (eBall D.rootCenter (1.41 * D.rootRadius)) (eBall D'.rootCenter (1.41 * D'.rootRadius)))
    (hgen : ∀ D ∈ selectedHoles p n Pm st ω, holeGen p st.labels D ≤ n)
    (hpsi : ∀ ν < nSub d, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      |psiNu p dat n σ Pm st ω ν x| ≤ Aψ)
    (hw : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      |(dat.lin ν D).w x| ≤ Aw)
    (hsupp : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      x ∉ eBall D.rootCenter (1.41 * D.rootRadius) → (dat.lin ν D).w x = 0) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      |chiLin p dat n σ Pm st ω x - 1| ≤ (nSub d : ℝ) * (Aψ + ((n : ℝ) + 1) * Aw) := by
  have : Countable ↥(selectedHoles p n Pm st ω) := hcount.to_subtype
  have hall : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ ν : ℕ, ν < nSub d →
      |psiNu p dat n σ Pm st ω ν x| ≤ Aψ ∧ ∀ D : ↥(selectedHoles p n Pm st ω),
        |(dat.lin ν D.1).w x| ≤ Aw ∧
        (x ∉ eBall D.1.rootCenter (1.41 * D.1.rootRadius) → (dat.lin ν D.1).w x = 0) := by
    rw [ae_all_iff]
    intro ν
    by_cases hν : ν < nSub d
    · filter_upwards [hpsi ν hν, ae_all_iff.mpr fun D : ↥(selectedHoles p n Pm st ω) =>
        (hw ν hν D.1 D.2).and (hsupp ν hν D.1 D.2)] with x h1 h2
      exact fun _ => ⟨h1, h2⟩
    · exact Filter.Eventually.of_forall fun x h => absurd h hν
  filter_upwards [hall] with x hx
  have hterm : ∀ ν ∈ Finset.range (nSub d),
      |psiNu p dat n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).w x| ≤
        Aψ + ((n : ℝ) + 1) * Aw := by
    intro ν hν
    have hν' : ν < nSub d := Finset.mem_range.mp hν
    obtain ⟨hψ, hD⟩ := hx ν hν'
    have hsum : |∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).w x| ≤ ((n : ℝ) + 1) * Aw := by
      refine abs_finsum_mem_le hAw (g := fun D => holeGen p st.labels D) (n := n) ?_ ?_ ?_
      · intro D hDs _
        exact hgen D hDs
      · intro D hDs D' hD's hf hf' hgeq
        by_contra hne
        have hx1 : x ∈ eBall D.rootCenter (1.41 * D.rootRadius) := by
          by_contra hn
          exact hf ((hD ⟨D, hDs⟩).2 hn)
        have hx2 : x ∈ eBall D'.rootCenter (1.41 * D'.rootRadius) := by
          by_contra hn
          exact hf' ((hD ⟨D', hD's⟩).2 hn)
        exact Set.disjoint_left.mp (hdisj D hDs D' hD's (Ne.symm hne) hgeq.symm) hx1 hx2
      · intro D hDs
        exact (hD ⟨D, hDs⟩).1
    exact (abs_add_le _ _).trans (add_le_add hψ hsum)
  unfold chiLin
  rw [add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end IsotropicDrift.Construction

end
