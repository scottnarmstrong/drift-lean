/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdatePBound.MatrixSums
public import IsotropicDrift.Proofs.UpdatePBound.HoleCount165
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.Excess.OpNormFacts

/-!
# `𝕛_lin` off `⋃_D (D ∩ 𝒲_2)` at fixed parameters (Section 11)

`𝕛_lin = Σ_ν (𝕛_ν + Σ_D P_{ν,D})`. At a point off `⋃_D (D ∩ 𝒲_2)` each `P_{ν,D}` is bounded by
`β` (and vanishes off `B_{1.65 r_D}(x_D)`), the balls `B_{1.65 r_D}(x_D)` of one root generation are
disjoint and the root generations are `≤ n`, so at most `n + 1` of the `P_{ν,D}(x)` are nonzero;
with `|𝕛_ν| ≤ b` one gets `|𝕛_lin| ≤ n_sub (b + (n + 1) β)`.
-/

public section

open MeasureTheory Set Filter PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem linear_jj_core {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ}
    {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {b β : ℝ}
    (hb0 : 0 ≤ b) (hβ0 : 0 ≤ β)
    (hcount : (selectedHoles p n Pm st ω).Countable)
    (hdis : ∀ D ∈ selectedHoles p n Pm st ω, ∀ D' ∈ selectedHoles p n Pm st ω, D' ≠ D →
      holeRootGen st.labels D' = holeRootGen st.labels D →
      Disjoint (eBall D.rootCenter (1.65 * D.rootRadius))
        (eBall D'.rootCenter (1.65 * D'.rootRadius)))
    (hgenle : ∀ D ∈ selectedHoles p n Pm st ω, holeRootGen st.labels D ≤ n)
    (hjj : ∀ ν < nSub d, ∀ x, matOpNorm (jjNu p kit dat n σ Pm st ω ν x) ≤ b)
    (hP : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2) →
        matNorm ((dat.lin ν D).P x) ≤ β)
    (hPz : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.lin ν D).P x = 0) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ ⋃ D ∈ selectedHoles p n Pm st ω, (D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2)) →
        matOpNorm (∑ ν ∈ Finset.range (nSub d), (jjNu p kit dat n σ Pm st ω ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x)) ≤
          (nSub d : ℝ) * (b + ((n : ℝ) + 1) * β) := by
  classical
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ν : ℕ, ν < nSub d →
      ∀ D ∈ selectedHoles p n Pm st ω,
        (x ∉ D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2) →
          matNorm ((dat.lin ν D).P x) ≤ β) ∧
        (x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.lin ν D).P x = 0) := by
    refine ae_all_iff.mpr fun ν => ?_
    by_cases hν : ν < nSub d
    · have := (ae_ball_iff hcount).mpr fun D hD => (hP ν hν D hD).and (hPz ν hν D hD)
      filter_upwards [this] with x hx _ D hD
      exact hx D hD
    · exact Eventually.of_forall fun x h => absurd h hν
  filter_upwards [hae] with x hx hxn
  have hnn : 0 ≤ (nSub d : ℝ) * (b + ((n : ℝ) + 1) * β) := by positivity
  refine matOpNorm_le_of_opNormLe hnn ?_
  have hsum := opNormLe_sum (Finset.range (nSub d))
    (fun ν => jjNu p kit dat n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x)
    (fun _ => b + ((n : ℝ) + 1) * β) fun ν hν => ?_
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have hν' : ν < nSub d := Finset.mem_range.mp hν
  refine OpNormLe.add ?_ ?_
  · exact (opNormLe_matOpNorm _).mono (hjj ν hν' x)
  · refine opNormLe_finsum_mem (g := fun D => holeRootGen st.labels D) (n := n) hβ0 ?_ ?_ ?_
    · intro D hD hne
      exact hgenle D hD
    · intro D hD D' hD' hD0 hD0' hg
      by_contra hne
      have hb := hdis D hD D' hD' (Ne.symm hne) hg.symm
      have h1 : x ∈ eBall D.rootCenter (1.65 * D.rootRadius) := by
        by_contra hx0
        exact hD0 ((hx ν hν' D hD).2 hx0)
      have h2 : x ∈ eBall D'.rootCenter (1.65 * D'.rootRadius) := by
        by_contra hx0
        exact hD0' ((hx ν hν' D' hD').2 hx0)
      exact Set.disjoint_left.mp hb h1 h2
    · intro D hD
      have hxD : x ∉ D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2) := fun h =>
        hxn (mem_iUnion₂.mpr ⟨D, hD, h⟩)
      exact (opNormLe_matNorm _).mono ((hx ν hν' D hD).1 hxD)

end IsotropicDrift.Construction

end
