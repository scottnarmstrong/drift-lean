/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Multipliers

/-!
# The set-up of the generation induction and the bounds on `m_g`, `Q_g` (Section 11)

`NlSetup` collects the facts used in "Passing holes" and "Bounds in (a)" about the data of one
realization: the closeness of the linear pair (e.upd.linbd), (H3), the recursion of the nonlinear
step, and the geometry of the holes. `HoleFacts` is the content of Lemma `l.patch`(b) used at one
passing hole: `‖w‖_∞ ≤ e` and `|P'| ≤ e` off `D ∩ 𝒲₄`.
-/

@[expose] public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ)
  (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d)

/-- The facts of `l.patch`(b) at the passing hole `D` of the generation step `g` (Section 11):
`|w_D| ≤ e` and `|P'_D| ≤ e` on `B_{1.65 r_D}(x_D) ∖ (D ∩ 𝒲₄)`. -/
def HoleFacts (e : ℝ) (g : ℕ) (D : Hole d) : Prop :=
  (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), |(dat.nl g D).w x| ≤ e) ∧
  ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
    x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \ (D.carrier ∩ dilatedSet p n st.labels 4) →
      OpNormLe ((dat.nl g D).P x) e

/-- The data of one realization on which "Passing holes" and "Bounds in (a)" operate. `B = Λ_n M`
and `e = r^{-τ} M`. -/
structure NlSetup (B e : ℝ) : Prop where
  e_nonneg : 0 ≤ e
  hne : 16 * (n : ℝ) * e ≤ B
  hB : B ≤ p.K.cEff / 16
  hB2 : 2 * B ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4))
  rho_pos : ∀ x, 0 < st.fields.rho x
  h3 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ dilatedSet p n st.labels 0 →
    |st.fields.rho x - 1| ≤ p.K.cEff / 2 ∧ OpNormLe (st.fields.h x) (p.K.cEff / 2)
  a_close : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), OpNormLe (ω.a x - 1) (p.K.cEff / 8)
  lin_chi : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), |chiG dat st 0 x - 1| ≤ B / 4
  lin_jj : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
    x ∉ holeUnion p st ∩ dilatedSet p n st.labels 2 → OpNormLe (jjG dat st 0 x) (B / 4)
  recur : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ g < n - 8,
    dat.rhoSeq (g + 1) x = multG p dat n Pm st ω g x * dat.rhoSeq g x ∧
      dat.hSeq (g + 1) x = multG p dat n Pm st ω g x • dat.hSeq g x + skewG p dat n Pm st ω g x
  count : (holes p st.labels).Countable
  disj : ∀ D ∈ holes p st.labels, ∀ D' ∈ holes p st.labels, D ≠ D' →
    holeGen p st.labels D = holeGen p st.labels D' →
    Disjoint (eBall D.rootCenter (1.8 * D.rootRadius)) (eBall D'.rootCenter (1.8 * D'.rootRadius))
  earl : ∀ D ∈ holes p st.labels, ∀ D' ∈ holes p st.labels, D' ≠ D →
    holeGen p st.labels D ≤ holeGen p st.labels D' →
    Disjoint D'.carrier (eBall D.rootCenter (2.2 * D.rootRadius))
  w02 : dilatedSet p n st.labels 0 ⊆ dilatedSet p n st.labels 2
  w24 : dilatedSet p n st.labels 2 ⊆ dilatedSet p n st.labels 4
  supp_w : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
    x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.nl g D).w x = 0
  supp_P : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
    x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).P x = 0

variable {p dat n Pm st ω} {B e : ℝ}

theorem passSet_subset_holes (g : ℕ) : passSet p n Pm st ω g ⊆ holes p st.labels :=
  fun _ hD => hD.1.1.1

theorem passSet_gen {g : ℕ} {D : Hole d} (hD : D ∈ passSet p n Pm st ω g) :
    holeGen p st.labels D = n - g := hD.2

/-- Two different holes of `PG g` have disjoint balls `B_{1.8 r_D}(x_D)`. -/
theorem NlSetup.passSet_disj (S : NlSetup p dat n Pm st ω B e) {g : ℕ} {D D' : Hole d}
    (hD : D ∈ passSet p n Pm st ω g) (hD' : D' ∈ passSet p n Pm st ω g) (hne : D ≠ D') :
    Disjoint (eBall D.rootCenter (1.8 * D.rootRadius)) (eBall D'.rootCenter (1.8 * D'.rootRadius)) :=
  S.disj D (passSet_subset_holes g hD) D' (passSet_subset_holes g hD') hne
    ((passSet_gen hD).trans (passSet_gen hD').symm)

end IsotropicDrift.Construction

end
