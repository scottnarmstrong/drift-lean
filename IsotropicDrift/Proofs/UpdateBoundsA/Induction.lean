/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Bounds
public import IsotropicDrift.Proofs.UpdateBoundsA.Contrast
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# Passing holes: the two assumptions persist (Section 11)

Before the holes of generation step `g` are treated, `½ ρ_n ≤ ρ_g ≤ 2 ρ_n` on every hole and the
gauged coefficient `ρ_g a - h_g` is within `2 c_eff` of `Id` on `B_{1.8 r_D}(x_D) ∖ 𝒲₂`. These are
the data `Q1`, `Q2` that Lemma `l.patch`(b) needs besides the qualitative regularity; they follow
from the facts of the earlier generations (`HoleFacts`), the bounds of the linear pair and (H3).
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {dat : UpdateData d} {n : ℕ}
  {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {B e : ℝ}

/-- The facts of the generations `< g`. -/
def FactsUpTo (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (Pm : Set (PDE.Vec d))
    (st : State d) (ω : Realization d) (e : ℝ) (g : ℕ) : Prop :=
  ∀ g' < g, ∀ D ∈ passSet p n Pm st ω g', HoleFacts p dat n st e g' D

/-- The first assumption of "Passing holes": `½ ρ_n ≤ ρ ≤ 2 ρ_n` on `D`. -/
def Q1 (dat : UpdateData d) (st : State d) (g : ℕ) (D : Hole d) : Prop :=
  ∀ᵐ x ∂(volume.restrict D.carrier : Measure (PDE.Vec d)),
    1 / 2 * st.fields.rho x ≤ dat.rhoSeq g x ∧ dat.rhoSeq g x ≤ 2 * st.fields.rho x

/-- The second: `|ρ a - h - Id| ≤ 2 c_eff` on `B_{1.8 r_D}(x_D) ∖ 𝒲₂`. -/
def Q2 (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (st : State d) (ω : Realization d)
    (g : ℕ) (D : Hole d) : Prop :=
  ∀ᵐ x ∂(volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \ dilatedSet p n st.labels 2) :
      Measure (PDE.Vec d)),
    OpNormLe (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x - 1) (2 * p.K.cEff)

theorem isOpen_dilatedSet (p : ConstructionParams d) (n : ℕ) (H : Set (Label d)) (i : Fin 8) :
    IsOpen (dilatedSet p n H i) :=
  isOpen_biUnion fun β _ => eBall_isOpen β.center β.radius

/-- The pointwise bounds at generation step `g` (`chain_chi`, `chain_J`). -/
theorem NlSetup.good_ae (S : NlSetup p dat n Pm st ω B e) {g : ℕ} (hg : g ≤ n - 8)
    (hF : FactsUpTo p dat n Pm st ω e g) :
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

private theorem rho_eq_chi_mul (S : NlSetup p dat n Pm st ω B e) (g : ℕ) (x : PDE.Vec d) :
    dat.rhoSeq g x = chiG dat st g x * st.fields.rho x := by
  have := (S.rho_pos x).ne'
  unfold chiG; field_simp

private theorem h_eq_jj_add (g : ℕ) (x : PDE.Vec d) :
    dat.hSeq g x = jjG dat st g x + chiG dat st g x • st.fields.h x := by
  unfold jjG; abel

private theorem chi_bounds (S : NlSetup p dat n Pm st ω B e) {g : ℕ} (hg : g ≤ n - 8) :
    B / 4 + 2 * g * e ≤ 3 * B / 8 ∧ 2 * g * e ≤ B / 8 ∧ 0 ≤ B ∧ B ≤ p.K.cEff / 16 := by
  have h1 := S.hne
  have hgn : (g : ℝ) ≤ n := by exact_mod_cast hg.trans (Nat.sub_le _ _)
  have h2 : (g : ℝ) * e ≤ n * e := mul_le_mul_of_nonneg_right hgn S.e_nonneg
  have h3 : 0 ≤ (n : ℝ) * e := mul_nonneg (Nat.cast_nonneg n) S.e_nonneg
  refine ⟨by linarith only [h1, h2], by linarith only [h1, h2], by linarith only [h1, h3], S.hB⟩

/-- `Q1` at the passing hole `D` of the step `g`. -/
theorem NlSetup.q1 (S : NlSetup p dat n Pm st ω B e) {g : ℕ} (hg : g < n - 8)
    (hF : FactsUpTo p dat n Pm st ω e g) (D : Hole d) : Q1 dat st g D := by
  apply ae_restrict_of_ae
  filter_upwards [S.good_ae hg.le hF] with x hx
  obtain ⟨hb1, hb2, hB0, hBc⟩ := chi_bounds S hg.le
  have hcE := p.K.cEff_le
  have hχ := abs_le.mp (hx.1.trans (hb1.trans' le_rfl))
  have hχ' : |chiG dat st g x - 1| ≤ 1 / 2 := by linarith only [hx.1, hb1, hBc, hcE]
  have h := abs_le.mp hχ'
  have hρ := S.rho_pos x
  rw [rho_eq_chi_mul S g x]
  constructor
  · nlinarith only [h.1, hρ]
  · nlinarith only [h.2, hρ]

/-- `Q2` at the passing hole `D` of the step `g`. -/
theorem NlSetup.q2 (S : NlSetup p dat n Pm st ω B e) {g : ℕ} (hg : g < n - 8)
    (hF : FactsUpTo p dat n Pm st ω e g) {D : Hole d} (hD : D ∈ passSet p n Pm st ω g) :
    Q2 p dat n st ω g D := by
  rw [Q2, ae_restrict_iff' ((eBall_isOpen _ _).measurableSet.diff
    (isOpen_dilatedSet p n st.labels 2).measurableSet)]
  filter_upwards [S.good_ae hg.le hF, S.h3, S.a_close] with x hgood h3 hac hx
  obtain ⟨hb1, hb2, hB0, hBc⟩ := chi_bounds S hg.le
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
  have e1 := rho_eq_chi_mul S g x
  have e2 := h_eq_jj_add (dat := dat) (st := st) g x
  change OpNormLe (dat.rhoSeq g x • ω.a x - dat.hSeq g x - 1) _
  rw [e1, e2]
  exact key

/-- All facts, by induction on the generation (Section 11). -/
theorem NlSetup.factsUpTo (S : NlSetup p dat n Pm st ω B e)
    (hstep : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, Q1 dat st g D → Q2 p dat n st ω g D →
      HoleFacts p dat n st e g D) :
    ∀ g ≤ n - 8, FactsUpTo p dat n Pm st ω e g := by
  intro g
  induction g with
  | zero => intro _ g' hg'; omega
  | succ g ih =>
    intro hg g' hg' D hD
    have hF := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with h | rfl
    · exact hF g' h D hD
    · exact hstep g' (by omega) D hD (S.q1 (by omega) hF D) (S.q2 (by omega) hF hD)

/-- **The bounds of "Bounds in (a)"** (Section 11), at the last generation step `n - 8`:
`|χ - 1| ≤ B/2` everywhere, and off `𝒲₄`: `|J| ≤ B/2`, `|ρ' - ρ_n| + |h' - h_n| ≤ c_eff 2^{-(n+4)}`
and `|ρ' a - h' - Id| ≤ 2 c_eff`. -/
theorem NlSetup.final (S : NlSetup p dat n Pm st ω B e) (hF : FactsUpTo p dat n Pm st ω e (n - 8)) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      |chiG dat st (n - 8) x - 1| ≤ B / 2 ∧
      (x ∉ dilatedSet p n st.labels 4 →
        OpNormLe (jjG dat st (n - 8) x) (B / 2) ∧
        (|dat.rhoSeq (n - 8) x - st.fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
          OpNormLe (dat.hSeq (n - 8) x - st.fields.h x)
            (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) - |dat.rhoSeq (n - 8) x - st.fields.rho x|)) ∧
        OpNormLe (gaugedCoeff ω.a (dat.rhoSeq (n - 8)) (dat.hSeq (n - 8)) x - 1)
          (2 * p.K.cEff)) := by
  obtain ⟨hb1, hb2, hB0, hBc⟩ := chi_bounds S (le_refl (n - 8))
  have hcE := p.K.cEff_le
  have hcpos := p.K.cEff_pos
  filter_upwards [S.good_ae (le_refl (n - 8)) hF, S.h3, S.a_close] with x hgood h3 hac
  have hqB : B / 4 + 2 * ((n - 8 : ℕ) : ℝ) * e ≤ B / 2 := by linarith only [hb1, hB0]
  refine ⟨hgood.1.trans hqB, fun hx4 => ?_⟩
  have hx2 : x ∉ dilatedSet p n st.labels 2 := fun h => hx4 (S.w24 h)
  have hx0 : x ∉ dilatedSet p n st.labels 0 := fun h => hx2 (S.w02 h)
  have hJ := hgood.2 (fun hh => hx2 hh.2) (fun g' _ D' _ hh => hx4 hh.2)
  have ha2 : (1 + 2 * ((n - 8 : ℕ) : ℝ) * e) * (B / 4 + ((n - 8 : ℕ) : ℝ) * e) ≤ 45 * B / 128 := by
    have h2 : (1 + 2 * ((n - 8 : ℕ) : ℝ) * e) ≤ 9 / 8 := by linarith only [hb2, hBc, hcE]
    have h3' : B / 4 + ((n - 8 : ℕ) : ℝ) * e ≤ 5 * B / 16 := by linarith only [hb2]
    have h4 : 0 ≤ B / 4 + ((n - 8 : ℕ) : ℝ) * e := by
      have : 0 ≤ ((n - 8 : ℕ) : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) S.e_nonneg
      linarith only [hB0, this]
    calc _ ≤ 9 / 8 * (5 * B / 16) := mul_le_mul h2 h3' h4 (by norm_num)
      _ = 45 * B / 128 := by ring
  have hρn1 := (h3 hx0).1
  have hρn0 : 0 ≤ st.fields.rho x := (S.rho_pos x).le
  have hρn' : st.fields.rho x ≤ 11 / 10 := by
    have := (abs_le.mp hρn1).2; linarith only [this, hcE]
  have hpc := pair_change_at (ρn := st.fields.rho x) (χ := chiG dat st (n - 8) x)
    (hn := st.fields.h x) (J := jjG dat st (n - 8) x) hρn0 (h3 hx0).2 hgood.1 hJ
    (by linarith only [hcpos])
  have e1 := rho_eq_chi_mul S (n - 8) x
  have e2 := h_eq_jj_add (dat := dat) (st := st) (n - 8) x
  have hq0 : 0 ≤ B / 4 + 2 * ((n - 8 : ℕ) : ℝ) * e :=
    (abs_nonneg _).trans hgood.1
  have hΔρ : |dat.rhoSeq (n - 8) x - st.fields.rho x| ≤ B / 2 := by
    rw [e1]
    refine hpc.1.trans ?_
    calc (B / 4 + 2 * ((n - 8 : ℕ) : ℝ) * e) * st.fields.rho x
        ≤ (3 * B / 8) * (11 / 10) := mul_le_mul hb1 hρn' hρn0 (by linarith only [hB0])
      _ ≤ B / 2 := by linarith only [hB0]
  have hBn := S.hB2
  refine ⟨hJ.mono (by linarith only [ha2, hB0]), ⟨by linarith only [hΔρ, hBn, hB0], ?_⟩, ?_⟩
  · have : dat.hSeq (n - 8) x - st.fields.h x =
        jjG dat st (n - 8) x + chiG dat st (n - 8) x • st.fields.h x - st.fields.h x := by
      rw [← e2]
    rw [this]
    refine hpc.2.mono ?_
    have hq1 : (B / 4 + 2 * ((n - 8 : ℕ) : ℝ) * e) * (p.K.cEff / 2) ≤ (3 * B / 8) * (1 / 32) := by
      exact mul_le_mul hb1 (by linarith only [hcE]) (by linarith only [hcpos]) (by linarith only [hB0])
    linarith only [ha2, hq1, hΔρ, hBn, hB0]
  · have key := gauge_close_at (a := ω.a x) (hn := st.fields.h x) (J := jjG dat st (n - 8) x)
      (ρn := st.fields.rho x) (χ := chiG dat st (n - 8) x) hcpos (by linarith only [hcE])
      (h3 hx0).1 (h3 hx0).2 hac hgood.1 hJ (by linarith only [hb1, hBc, hcpos])
      (by linarith only [ha2, hBc, hcpos])
    change OpNormLe (dat.rhoSeq (n - 8) x • ω.a x - dat.hSeq (n - 8) x - 1) _
    rw [e1, e2]
    exact key

end IsotropicDrift.Construction

end
