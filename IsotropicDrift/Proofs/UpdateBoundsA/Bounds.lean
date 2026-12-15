/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Facts

/-!
# `m_g` and `Q_g` are small (Section 11)

If `|w_D| ≤ e` and `|P'_D| ≤ e` off `D ∩ 𝒲₄` at the holes `D` of the generations treated so far,
then, because at most one multiplier per generation acts at each point, `|m_g - 1| ≤ e` and
`|Q_g| ≤ e` there.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {dat : UpdateData d} {n : ℕ}
  {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {B e : ℝ}

theorem eBall_mul_mono {c : PDE.Vec d} {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    eBall c (a * R) ⊆ eBall c (b * R) := by
  intro x hx
  change PDE.vecEuclideanNorm (x - c) < a * R at hx
  change PDE.vecEuclideanNorm (x - c) < b * R
  have h0 := PDE.vecEuclideanNorm_nonneg (x - c)
  have hR : 0 ≤ R := by
    by_contra hR
    push Not at hR
    nlinarith only [hx, h0, hR, ha]
  exact hx.trans_le (mul_le_mul_of_nonneg_right hab hR)

/-- `|m_g - 1| ≤ e` almost everywhere, for the generations `< g`, given `|w_D| ≤ e`. -/
theorem NlSetup.mult_ae (S : NlSetup p dat n Pm st ω B e) {g : ℕ}
    (hF : ∀ g' < g, ∀ D ∈ passSet p n Pm st ω g',
      ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), |(dat.nl g' D).w x| ≤ e) (hg : g ≤ n - 8) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ g' < g, |multG p dat n Pm st ω g' x - 1| ≤ e := by
  have key : ∀ g' < g, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ D ∈ passSet p n Pm st ω g',
      |(dat.nl g' D).w x| ≤ e ∧
        (x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.nl g' D).w x = 0) := by
    intro g' hg'
    rw [ae_ball_iff (S.count.mono (passSet_subset_holes g'))]
    intro D hD
    filter_upwards [hF g' hg' D hD, S.supp_w g' (by omega) D hD] with x h1 h2 using ⟨h1, h2⟩
  have key' : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ g', g' < g → ∀ D ∈ passSet p n Pm st ω g',
      |(dat.nl g' D).w x| ≤ e ∧
        (x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.nl g' D).w x = 0) := by
    rw [ae_all_iff]
    intro g'
    by_cases h : g' < g
    · filter_upwards [key g' h] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun x hh => absurd hh h
  filter_upwards [key'] with x hx g' hg'
  obtain ⟨t, ht, heq⟩ := finprod_one_add_of_unique (s := passSet p n Pm st ω g')
    (f := fun D => (dat.nl g' D).w x) S.e_nonneg (fun D hD => (hx g' hg' D hD).1) (by
      intro D hD D' hD' hne
      by_contra hcon
      push Not at hcon
      have h1 : x ∈ eBall D.rootCenter (1.45 * D.rootRadius) := by
        by_contra hh; exact hcon.1 ((hx g' hg' D hD).2 hh)
      have h2 : x ∈ eBall D'.rootCenter (1.45 * D'.rootRadius) := by
        by_contra hh; exact hcon.2 ((hx g' hg' D' hD').2 hh)
      exact Set.disjoint_left.1 (S.passSet_disj hD hD' hne)
        (eBall_mul_mono (by norm_num) (by norm_num) h1) (eBall_mul_mono (by norm_num) (by norm_num) h2))
  unfold multG
  rw [heq]
  simpa using ht

/-- `|Q_g| ≤ e` almost everywhere at the points outside `D ∩ 𝒲₄` for the holes `D ∈ PG g'`,
given `|P'_D| ≤ e` off `D ∩ 𝒲₄`. -/
theorem NlSetup.skew_ae (S : NlSetup p dat n Pm st ω B e) {g : ℕ}
    (hF : ∀ g' < g, ∀ D ∈ passSet p n Pm st ω g', HoleFacts p dat n st e g' D) (hg : g ≤ n - 8) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ g' < g,
      (∀ D ∈ passSet p n Pm st ω g', x ∉ D.carrier ∩ dilatedSet p n st.labels 4) →
        OpNormLe (skewG p dat n Pm st ω g' x) e := by
  have key : ∀ g' < g, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ D ∈ passSet p n Pm st ω g',
      (x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \ (D.carrier ∩ dilatedSet p n st.labels 4) →
        OpNormLe ((dat.nl g' D).P x) e) ∧
        (x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g' D).P x = 0) := by
    intro g' hg'
    rw [ae_ball_iff (S.count.mono (passSet_subset_holes g'))]
    intro D hD
    filter_upwards [(hF g' hg' D hD).2, S.supp_P g' (by omega) D hD] with x h1 h2 using ⟨h1, h2⟩
  have key' : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ g', g' < g → ∀ D ∈ passSet p n Pm st ω g',
      (x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \ (D.carrier ∩ dilatedSet p n st.labels 4) →
        OpNormLe ((dat.nl g' D).P x) e) ∧
        (x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g' D).P x = 0) := by
    rw [ae_all_iff]
    intro g'
    by_cases h : g' < g
    · filter_upwards [key g' h] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun x hh => absurd hh h
  filter_upwards [key'] with x hx g' hg' hxD
  have h0 : OpNormLe (0 : PDE.Mat d) e := by
    intro ξ
    change PDE.vecEuclideanNorm ((0 : PDE.Mat d).mulVec ξ) ≤ _
    rw [Matrix.zero_mulVec,
      show PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0 from PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg S.e_nonneg (PDE.vecEuclideanNorm_nonneg ξ)
  unfold skewG
  refine opNormLe_finsum_of_unique S.e_nonneg (fun D hD => ?_) (fun D hD D' hD' hne => ?_)
  · by_cases hb : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
    · exact (hx g' hg' D hD).1 ⟨hb, hxD D hD⟩
    · rw [(hx g' hg' D hD).2 hb]; exact h0
  · by_contra hcon
    push Not at hcon
    have h1 : x ∈ eBall D.rootCenter (1.65 * D.rootRadius) := by
      by_contra hh; exact hcon.1 ((hx g' hg' D hD).2 hh)
    have h2 : x ∈ eBall D'.rootCenter (1.65 * D'.rootRadius) := by
      by_contra hh; exact hcon.2 ((hx g' hg' D' hD').2 hh)
    exact Set.disjoint_left.1 (S.passSet_disj hD hD' hne)
      (eBall_mul_mono (by norm_num) (by norm_num) h1) (eBall_mul_mono (by norm_num) (by norm_num) h2)

end IsotropicDrift.Construction

end
