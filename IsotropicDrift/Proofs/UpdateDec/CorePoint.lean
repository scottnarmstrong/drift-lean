/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDec.ErrSum
public import IsotropicDrift.Proofs.UpdateDec.Pointwise
public import IsotropicDrift.Proofs.UpdateDec.Telescope
public import IsotropicDrift.Proofs.UpdateGauge.NlData
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateBoundsA.Facts

/-!
# `hdec`: the pointwise estimate from `e.upd.final` and `e.upd.lin`

`p.update`, Step 7 (Section 11). On `E' = ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)` the residual `e'` of the output satisfies
`‖e'‖ ≤ 2‖f_{n_sub}‖ + (B/2)‖e_n‖ + 8‖Δb_n‖ + S`, `B = Λ_n M`, `S = decS`, given the identity
`e.upd.final` with `e.upd.lin` substituted, the bounds `|χ_lin - 1| ≤ B/4`, `ρ_n ≤ 2` on `E'`
and `0 < 𝔥 ≤ 2` for the products of the multipliers.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {B e : ℝ}

/-- `χ_lin = ρ_lin/ρ_n`, so `|χ_lin - 1| ≤ B/4` a.e. -/
theorem dec_chiLin_bound (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (S : NlSetup p dat n Pm st ω B e) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), |chiLin p dat n σ Pm st ω x - 1| ≤ B / 4 := by
  filter_upwards [S.lin_chi, hdat.2.2.2.2.2.1] with x hx hr
  have hρ := (S.rho_pos x).ne'
  have : chiG dat st 0 x = chiLin p dat n σ Pm st ω x := by
    unfold chiG
    rw [hr]
    unfold rhoLin
    field_simp
  rwa [this] at hx

/-- **Step 7, pointwise** (Section 11). -/
theorem dec_pointwise_core (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (S : NlSetup p dat n Pm st ω B e)
    (hF : ∀ g' < n - 8, ∀ D ∈ passSet p n Pm st ω g', HoleFacts p dat n st e g' D)
    (hW0 : dilatedSet p n st.labels 0 ⊆ holeUnion p st) (hG : UpdResGeom p n st)
    (hEsupp : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).E y = 0)
    {e' : Vec d → Vec d}
    (hid : ∀ᵐ y ∂(volume : Measure (Vec d)), y ∉ Pm ∪ holeUnion p st →
      e' y = (∏ g ∈ Finset.range (n - 8), nlChi (nlPG p n Pm st ω g) (dat.nl g) y) •
          (dat.f (nSub d) y + (chiLin p dat n σ Pm st ω y - 1) • st.residual ω (p.S.m n) y +
            (chiLin p dat n σ Pm st ω y * st.fields.rho y) • deltaB p n ω y) +
        ∑ g ∈ Finset.range (n - 8),
          (∏ g' ∈ (Finset.range (n - 8)).filter (g < ·),
              nlChi (nlPG p n Pm st ω g') (dat.nl g') y) •
            ∑ᶠ D ∈ nlPG p n Pm st ω g, (dat.nl g D).E y) :
    ∀ᵐ y ∂(volume : Measure (Vec d)), y ∉ Pm ∪ holeUnion p st →
      vecEuclideanNorm (e' y) ≤ 2 * vecEuclideanNorm (dat.f (nSub d) y) +
        B / 2 * vecEuclideanNorm (st.residual ω (p.S.m n) y) +
        8 * vecEuclideanNorm (deltaB p n ω y) + decS p dat n Pm st ω y := by
  have hB0 : 0 ≤ B := by
    have h1 := S.hne
    have h2 : 0 ≤ (n : ℝ) * e := mul_nonneg (Nat.cast_nonneg n) S.e_nonneg
    linarith only [h1, h2]
  have hB1 : B ≤ 1 := by linarith only [S.hB, p.K.cEff_le]
  have hdisj : ∀ g, ∀ D ∈ passSet p n Pm st ω g, ∀ D' ∈ passSet p n Pm st ω g, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)) := fun g D hD D' hD' hne =>
    S.passSet_disj hD hD' hne
  have hgen : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ g, g < n - 8 →
      vecEuclideanNorm (∑ᶠ D ∈ passSet p n Pm st ω g, (dat.nl g D).E y) ≤
        (decGen p dat n Pm st ω g y).toReal := by
    rw [ae_all_iff]
    intro g
    by_cases hg : g < n - 8
    · filter_upwards [dec_finsum_norm_le (dat := dat) hG (hdisj g) (hEsupp g hg)] with y hy _ using hy
    · exact Filter.Eventually.of_forall fun y h => absurd h hg
  filter_upwards [hid, hgen, dec_mult_prod_bound S hF, dec_chiLin_bound hdat S, S.h3]
    with y hy hgy hprod hchi h3 hyE
  have hy0 : y ∉ dilatedSet p n st.labels 0 := fun h => hyE (Or.inr (hW0 h))
  have hρ2 : st.fields.rho y ≤ 2 := by
    have := (h3 hy0).1
    have hc := p.K.cEff_le
    have := (abs_le.mp this).2
    linarith only [this, hc]
  have hρ0 := (S.rho_pos y).le
  rw [hy hyE]
  have hfilt : ∀ g, (Finset.range (n - 8)).filter (g < ·) = Finset.Ico (g + 1) (n - 8) := by
    intro g
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hpg : ∀ g, nlPG p n Pm st ω g = passSet p n Pm st ω g := fun g => rfl
  simp only [hfilt, hpg]
  have hp0 := hprod 0 (Nat.zero_le _)
  rw [← Finset.range_eq_Ico] at hp0
  have h := dec_pointwise_algebra (d := d) (Hm := ∏ g ∈ Finset.range (n - 8), multG p dat n Pm st ω g y)
    (a := chiLin p dat n σ Pm st ω y) (ρ := st.fields.rho y) (B := B)
    (F := dat.f (nSub d) y) (R := st.residual ω (p.S.m n) y) (Δ := deltaB p n ω y)
    (m := n - 8) (c := fun g => ∏ g' ∈ Finset.Ico (g + 1) (n - 8), multG p dat n Pm st ω g' y)
    (T := fun g => ∑ᶠ D ∈ passSet p n Pm st ω g, (dat.nl g D).E y) hp0.1 hp0.2 hchi hB1 hρ0 hρ2
    (fun g hg => by
      have := hprod (g + 1) (by omega)
      exact ⟨this.1.le, this.2⟩)
  refine h.trans ?_
  unfold decS
  have hs : ∑ g ∈ Finset.range (n - 8),
      vecEuclideanNorm (∑ᶠ D ∈ passSet p n Pm st ω g, (dat.nl g D).E y) ≤
      ∑ g ∈ Finset.range (n - 8), (decGen p dat n Pm st ω g y).toReal :=
    Finset.sum_le_sum fun g hg => hgy g (Finset.mem_range.mp hg)
  linarith only [hs]

end IsotropicDrift.Construction

end
