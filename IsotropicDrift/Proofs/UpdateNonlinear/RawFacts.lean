/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Induction
import IsotropicDrift.Proofs.UpdateBoundsA.Contrast
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# `Q1`, `Q2` in raw form (Section 11)

The data `Q1`, `Q2` of "Passing holes" in `UpdateBoundsA.Induction` are definitions that are not exposed. Here
the same statements are proved as raw almost-everywhere statements from the facts of the earlier generations
(given as `HoleFacts`), so that they can be fed to `l.patch`. The bodies are those of `NlSetup.good_ae`,
`NlSetup.q1`, `NlSetup.q2`, with `FactsUpTo` unfolded.

Ported from `UpdateBoundsA/Induction.lean` (this library), with `FactsUpTo` replaced by its body.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {dat : UpdateData d} {n : ℕ}
  {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {B e : ℝ}

/-- The pointwise bounds at generation step `g` (`chain_chi`, `chain_J`). -/
theorem NlSetup.good_ae_raw (S : NlSetup p dat n Pm st ω B e) {g : ℕ} (hg : g ≤ n - 8)
    (hF : ∀ g' < g, ∀ D ∈ passSet p n Pm st ω g', HoleFacts p dat n st e g' D) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      |chiG dat st g x - 1| ≤ B / 4 + 2 * g * e ∧
      (x ∉ holeUnion p st ∩ dilatedSet p n st.labels 2 →
        (∀ g' < g, ∀ D ∈ passSet p n Pm st ω g', x ∉ D.carrier ∩ dilatedSet p n st.labels 4) →
        OpNormLe (jjG dat st g x) ((1 + 2 * g * e) * (B / 4 + g * e))) := by
  have hB0 : 0 ≤ B := by
    have h1 := S.hne
    have h2 : 0 ≤ (n : ℝ) * e := mul_nonneg (Nat.cast_nonneg n) S.e_nonneg
    linarith only [h1, h2]
  have hc1 := p.K.cEff_le
  have hgn : (g : ℝ) ≤ n := by exact_mod_cast hg.trans (Nat.sub_le _ _)
  have hge : 2 * (g : ℝ) * e ≤ B / 8 := by
    have h1 := S.hne
    have h2 : (g : ℝ) * e ≤ n * e := mul_le_mul_of_nonneg_right hgn S.e_nonneg
    linarith only [h1, h2]
  have hBs : B ≤ 1 / 256 := by linarith only [S.hB, hc1]
  filter_upwards [S.mult_ae (fun g' hg' D hD => (hF g' hg' D hD).1) hg, S.skew_ae hF hg, S.recur,
    S.lin_chi, S.lin_jj] with x hm hQ hrec hchi hjj
  have hρ : st.fields.rho x ≠ 0 := (S.rho_pos x).ne'
  have hsucc : ∀ g' < g, chiG dat st (g' + 1) x = multG p dat n Pm st ω g' x * chiG dat st g' x ∧
      jjG dat st (g' + 1) x = multG p dat n Pm st ω g' x • jjG dat st g' x +
        skewG p dat n Pm st ω g' x := fun g' hg' =>
    chi_jj_succ p dat n Pm st ω hρ (hrec g' (by omega)).1 (hrec g' (by omega)).2
  have hchain := chain_chi (χ := fun k => chiG dat st k x)
    (m := fun k => multG p dat n Pm st ω k x) (u := B / 4) (e := e) (G := g) S.e_nonneg
    (by linarith only [hge, hBs]) hchi hm (fun g' hg' => (hsucc g' hg').1) g le_rfl
  refine ⟨hchain, fun hx1 hx2 => ?_⟩
  exact chain_J (J := fun k => jjG dat st k x) (Q := fun k => skewG p dat n Pm st ω k x)
    (m := fun k => multG p dat n Pm st ω k x) (U := B / 4) (e := e) (e' := e) (G := g)
    (by linarith only [hB0]) S.e_nonneg S.e_nonneg (by linarith only [hge, hBs]) (hjj hx1) hm
    (fun g' hg' => hQ g' hg' (hx2 g' hg')) (fun g' hg' => (hsucc g' hg').2) g le_rfl

theorem nl_rho_eq_chi_mul (S : NlSetup p dat n Pm st ω B e) (g : ℕ) (x : PDE.Vec d) :
    dat.rhoSeq g x = chiG dat st g x * st.fields.rho x := by
  have := (S.rho_pos x).ne'
  unfold chiG; field_simp

theorem nl_h_eq_jj_add (g : ℕ) (x : PDE.Vec d) :
    dat.hSeq g x = jjG dat st g x + chiG dat st g x • st.fields.h x := by
  unfold jjG; abel

theorem nl_chi_bounds (S : NlSetup p dat n Pm st ω B e) {g : ℕ} (hg : g ≤ n - 8) :
    B / 4 + 2 * g * e ≤ 3 * B / 8 ∧ 2 * g * e ≤ B / 8 ∧ 0 ≤ B ∧ B ≤ p.K.cEff / 16 := by
  have h1 := S.hne
  have hgn : (g : ℝ) ≤ n := by exact_mod_cast hg.trans (Nat.sub_le _ _)
  have h2 : (g : ℝ) * e ≤ n * e := mul_le_mul_of_nonneg_right hgn S.e_nonneg
  have h3 : 0 ≤ (n : ℝ) * e := mul_nonneg (Nat.cast_nonneg n) S.e_nonneg
  refine ⟨by linarith only [h1, h2], by linarith only [h1, h2], by linarith only [h1, h3], S.hB⟩

/-- `Q1` at the passing hole `D` of the step `g`. -/
theorem NlSetup.q1_raw (S : NlSetup p dat n Pm st ω B e) {g : ℕ} (hg : g < n - 8)
    (hF : ∀ g' < g, ∀ D ∈ passSet p n Pm st ω g', HoleFacts p dat n st e g' D) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      1 / 2 * st.fields.rho x ≤ dat.rhoSeq g x ∧ dat.rhoSeq g x ≤ 2 * st.fields.rho x := by
  filter_upwards [S.good_ae_raw hg.le hF] with x hx
  obtain ⟨hb1, hb2, hB0, hBc⟩ := nl_chi_bounds S hg.le
  have hcE := p.K.cEff_le
  have hχ := abs_le.mp (hx.1.trans (hb1.trans' le_rfl))
  have hχ' : |chiG dat st g x - 1| ≤ 1 / 2 := by linarith only [hx.1, hb1, hBc, hcE]
  have h := abs_le.mp hχ'
  have hρ := S.rho_pos x
  rw [nl_rho_eq_chi_mul S g x]
  constructor
  · nlinarith only [h.1, hρ]
  · nlinarith only [h.2, hρ]

/-- `Q2` at the passing hole `D` of the step `g`. -/
theorem NlSetup.q2_raw (S : NlSetup p dat n Pm st ω B e) {g : ℕ} (hg : g < n - 8)
    (hF : ∀ g' < g, ∀ D ∈ passSet p n Pm st ω g', HoleFacts p dat n st e g' D) {D : Hole d} (hD : D ∈ passSet p n Pm st ω g) :
    ∀ᵐ x ∂(volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \ dilatedSet p n st.labels 2) :
      Measure (PDE.Vec d)),
    OpNormLe (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x - 1) (2 * p.K.cEff) := by
  rw [ae_restrict_iff' ((eBall_isOpen _ _).measurableSet.diff
    (isOpen_dilatedSet p n st.labels 2).measurableSet)]
  filter_upwards [S.good_ae_raw hg.le hF, S.h3, S.a_close] with x hgood h3 hac hx
  obtain ⟨hb1, hb2, hB0, hBc⟩ := nl_chi_bounds S hg.le
  have hx0 : x ∉ dilatedSet p n st.labels 0 := fun h0 => hx.2 (S.w02 h0)
  have hJ := hgood.2 (fun hh => hx.2 hh.2) (by
    intro g' hg' D' hD' hxD'
    have hne : D' ≠ D := by
      rintro rfl
      have := (passSet_gen hD').symm.trans (passSet_gen hD)
      omega
    have hdisj := S.earl D (passSet_subset_holes g hD) D' (passSet_subset_holes g' hD') hne
      (by rw [passSet_gen hD, passSet_gen hD']; omega)
    exact Set.disjoint_left.1 hdisj hxD'.1 (eBall_mul_mono (by norm_num) (by norm_num) hx.1))
  have hcE := p.K.cEff_le
  have hcpos := p.K.cEff_pos
  have ha1 : B / 4 + 2 * g * e ≤ p.K.cEff / 16 := by linarith only [hb1, hBc, hcpos]
  have ha2 : (1 + 2 * g * e) * (B / 4 + g * e) ≤ p.K.cEff / 16 := by
    have h2 : (1 + 2 * (g : ℝ) * e) ≤ 2 := by linarith only [hb2, hBc, hcE]
    have h3' : B / 4 + g * e ≤ 5 * B / 16 := by linarith only [hb2]
    have h4 : 0 ≤ B / 4 + g * e := by
      have : 0 ≤ (g : ℝ) * e := mul_nonneg (Nat.cast_nonneg g) S.e_nonneg
      linarith only [hB0, this]
    calc (1 + 2 * (g : ℝ) * e) * (B / 4 + g * e) ≤ 2 * (5 * B / 16) :=
          mul_le_mul h2 h3' h4 (by norm_num)
      _ ≤ p.K.cEff / 16 := by linarith only [hBc, hcpos]
  have key := gauge_close_at (a := ω.a x) (hn := st.fields.h x) (J := jjG dat st g x)
    (ρn := st.fields.rho x) (χ := chiG dat st g x) hcpos (by linarith only [hcE])
    (h3 hx0).1 (h3 hx0).2 (hac) hgood.1 hJ ha1 ha2
  have e1 := nl_rho_eq_chi_mul S g x
  have e2 := nl_h_eq_jj_add (dat := dat) (st := st) g x
  change OpNormLe (dat.rhoSeq g x • ω.a x - dat.hSeq g x - 1) _
  rw [e1, e2]
  exact key


end IsotropicDrift.Construction

end
