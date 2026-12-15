/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.RawFacts

/-!
# `hdec`: the products of the multipliers are at most `2`

`p.update`, Step 7 (Section 11): on `E'` the product `𝔥_tot` of all multipliers and the products `𝔥_{>D}`
of the later ones are at most `2`. With `χ_g = ρ_g/ρ_n` the multiplier product over `[a, m)` is
`χ_m/χ_a` (`chiG` recursion), and `|χ_g - 1| ≤ 3B/8` by `NlSetup.good_ae`, `B ≤ c_eff/16 ≤ 1/256`.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {dat : UpdateData d} {n : ℕ}
  {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {B e : ℝ}

/-- The telescoping of the multipliers: `χ_m = (∏_{g ∈ [a,m)} m_g) χ_a`. -/
private theorem dec_chi_ico (x : PDE.Vec d) (hρ : st.fields.rho x ≠ 0)
    (hr : ∀ g < n - 8, dat.rhoSeq (g + 1) x = multG p dat n Pm st ω g x * dat.rhoSeq g x ∧
      dat.hSeq (g + 1) x = multG p dat n Pm st ω g x • dat.hSeq g x + skewG p dat n Pm st ω g x)
    {a m : ℕ} (ham : a ≤ m) (hm : m ≤ n - 8) :
    chiG dat st m x = (∏ g ∈ Finset.Ico a m, multG p dat n Pm st ω g x) * chiG dat st a x := by
  induction m, ham using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [Finset.prod_Ico_succ_top ham, mul_comm (∏ g ∈ Finset.Ico a m, _), mul_assoc, ← ih (by omega)]
    exact (chi_jj_succ p dat n Pm st ω hρ (hr m (by omega)).1 (hr m (by omega)).2).1

/-- **Step 7, the multipliers**: a.e. the product of the multipliers `m_g` over `[a, n-8)` is in
`(0, 2]`. -/
theorem dec_mult_prod_bound (S : NlSetup p dat n Pm st ω B e)
    (hF : ∀ g' < n - 8, ∀ D ∈ passSet p n Pm st ω g', HoleFacts p dat n st e g' D) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ a, a ≤ n - 8 →
      0 < ∏ g ∈ Finset.Ico a (n - 8), multG p dat n Pm st ω g x ∧
        ∏ g ∈ Finset.Ico a (n - 8), multG p dat n Pm st ω g x ≤ 2 := by
  have hgood : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ g, g ≤ n - 8 →
      |chiG dat st g x - 1| ≤ B / 4 + 2 * g * e := by
    rw [ae_all_iff]
    intro g
    by_cases hg : g ≤ n - 8
    · filter_upwards [S.good_ae_raw hg (fun g' hg' => hF g' (lt_of_lt_of_le hg' hg))] with x hx _ using hx.1
    · exact Filter.Eventually.of_forall fun x h => absurd h hg
  filter_upwards [hgood, S.recur] with x hx hr a ha
  have hρ := (S.rho_pos x).ne'
  have hB0 : 0 ≤ B := by
    have h1 := S.hne
    have h2 : 0 ≤ (n : ℝ) * e := mul_nonneg (Nat.cast_nonneg n) S.e_nonneg
    linarith only [h1, h2]
  have hBc := S.hB
  have hcE := p.K.cEff_le
  have hbd : ∀ g, g ≤ n - 8 → 2 * (g : ℝ) * e ≤ B / 8 := by
    intro g hg
    have hgn : (g : ℝ) ≤ n := by exact_mod_cast hg.trans (Nat.sub_le _ _)
    have h2 : (g : ℝ) * e ≤ n * e := mul_le_mul_of_nonneg_right hgn S.e_nonneg
    linarith only [S.hne, h2]
  have h1 := abs_le.mp (hx a ha)
  have h2 := abs_le.mp (hx (n - 8) le_rfl)
  have h1' := hbd a ha
  have h2' := hbd (n - 8) le_rfl
  have hχa : 0 < chiG dat st a x := by linarith only [h1.1, h1', hB0, hBc, hcE]
  have hχm : 0 < chiG dat st (n - 8) x := by linarith only [h2.1, h2', hB0, hBc, hcE]
  have key := dec_chi_ico (p := p) (dat := dat) (Pm := Pm) (st := st) (ω := ω) x hρ hr ha le_rfl
  set P := ∏ g ∈ Finset.Ico a (n - 8), multG p dat n Pm st ω g x with hP
  refine ⟨?_, ?_⟩
  · by_contra hneg
    push Not at hneg
    have : P * chiG dat st a x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hχa.le
    linarith only [key, this, hχm]
  · by_contra hbig
    push Not at hbig
    have h3 : 2 * chiG dat st a x < P * chiG dat st a x := mul_lt_mul_of_pos_right hbig hχa
    linarith only [key, h3, h1.1, h1', h2.2, h2', hB0, hBc, hcE]

end IsotropicDrift.Construction

end
