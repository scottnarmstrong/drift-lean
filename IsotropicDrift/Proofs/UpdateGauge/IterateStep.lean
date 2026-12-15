/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.Iterate

/-!
# One generation of the invariant (Section 11)

`nlInv_succ`: the invariant `NlInv` after `g` generations implies it after `g + 1`. At a
passing hole `D` of generation `n - g`, `𝐜ᵗ∇w - ∇·P'_D = -1_D u 𝐯 + 𝓔(u 𝐯)`, so Lemma `l.gauge`(ii)
(with `b_± = b_{m_{n+1}}`) gives the new residual `𝔥_D e - 1_D u ρ Δb + 𝓔`, which vanishes on `D`
where `𝔥_D = u`; on the other holes `𝔥_D` is constant and `𝓔 = 0`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {g : ℕ}

/-- **The invariant passes from generation `g` to generation `g + 1`** (Section 11). -/
theorem nlInv_succ (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hdisj : ∀ D ∈ nlPG p n Pm st ω g, ∀ D' ∈ nlPG p n Pm st ω g, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)))
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hg : g < n - 8)
    (hcl : ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D)
    {Dρ : Vec d → Vec d} {Dh : Fin d → Fin d → Vec d → Vec d} {e₀ : Vec d → Vec d}
    (hinv : NlInv p kit dat n Pm st ω g Dρ Dh e₀) :
    ∃ (Dρ' : Vec d → Vec d) (Dh' : Fin d → Fin d → Vec d → Vec d),
      NlInv p kit dat n Pm st ω (g + 1) Dρ' Dh' e₀ := by
  classical
  obtain ⟨u, Dw, DP, hfam, hone⟩ := nlFamily_of_clauses hd hG hdisj hdat hg hcl
  obtain ⟨-, hrho, hhS⟩ := hdat.2.2.2.2.2.2.2 g hg
  let PG := nlPG p n Pm st ω g
  have hrho' : dat.rhoSeq (g + 1) =ᵐ[volume]
      fun x => nlChi PG (dat.nl g) x * dat.rhoSeq g x := hrho
  have hhS' : dat.hSeq (g + 1) =ᵐ[volume] fun x =>
      nlChi PG (dat.nl g) x • dat.hSeq g x + ∑ᶠ D ∈ PG, (dat.nl g D).P x := hhS
  let Fp : FieldPair d := ⟨dat.rhoSeq g, Dρ, dat.hSeq g, Dh⟩
  have hdrift := NlFamily.drift_step (a := ω.a) (b := ω.b (p.S.m (n + 1))) (Fp := Fp) hG hfam
  let Dχ : Vec d → Vec d := fun x => ∑ᶠ D ∈ PG, Dw D x
  let Dρ' : Vec d → Vec d := fun x => nlChi PG (dat.nl g) x • Dρ x + dat.rhoSeq g x • Dχ x
  let Dh' : Fin d → Fin d → Vec d → Vec d := fun i j x =>
    (∑ᶠ D ∈ PG, DP D i j x) + nlChi PG (dat.nl g) x • Dh i j x + dat.hSeq g x i j • Dχ x
  refine ⟨Dρ', Dh', ?_⟩
  have hcongr := gaugedDrift_congr_ae (a := ω.a) (b := ω.b (p.S.m (n + 1))) (Dρ := Dρ')
    (Dh := Dh') hrho'
  have hrhoB : UpdResBdd (dat.rhoSeq (g + 1)) Dρ' :=
    ((hfam.chi_bdd hG).mul hinv.bdd_rho).congr_ae (EventuallyEq.symm hrho')
  have hhB (i j : Fin d) : UpdResBdd (fun x => dat.hSeq (g + 1) x i j) (Dh' i j) := by
    have hPb : UpdResBdd (fun x => ∑ᶠ D ∈ PG, (dat.nl g D).P x i j)
        (fun x => ∑ᶠ D ∈ PG, DP D i j x) := by
      refine UpdResBdd.finsum_mem (fun D hD => hfam.P_bdd D hD i j) fun K hK => ?_
      obtain ⟨s, hs, hfar⟩ := NlFamily.finite_far hG hfam.sub hK
      refine ⟨s, hs, (hfam.ae_supp hG).mono fun x hx hxK D hD hDs => ?_⟩
      have h := hx D hD (hfar x hxK D hD hDs)
      exact ⟨by rw [h.2.2.1]; rfl, h.2.2.2 i j⟩
    have hsum := ((hfam.chi_bdd hG).mul (hinv.bdd_h i j)).add hPb
    have hgrad : (fun x => (nlChi PG (dat.nl g) x • Dh i j x + dat.hSeq g x i j • Dχ x) +
        ∑ᶠ D ∈ PG, DP D i j x) = Dh' i j := by
      funext x
      simp only [Dh']
      abel
    rw [hgrad] at hsum
    refine hsum.congr_ae ?_
    filter_upwards [hhS', hfam.P_apply_ae hG] with x hx hP
    rw [hx]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact congrArg (nlChi PG (dat.nl g) x * dat.hSeq g x i j + ·) (hP i j).symm
  have hdrift' : ∀ᵐ x ∂volume,
      gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (fun y => nlChi PG (dat.nl g) y * dat.rhoSeq g y)
          Dρ' Dh' x =
        nlChi PG (dat.nl g) x • gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq g) Dρ Dh x +
          ∑ᶠ D ∈ PG, ((dat.nl g D).E x -
            vecIndicator D.carrier (fun x' => u D x' • (dat.rhoSeq g x' • deltaB p n ω x')) x) :=
    hdrift
  have hnot_treated_of_mem {H₀ : Hole d} (h : H₀ ∈ PG) : ¬ NlTreated p n Pm st ω g H₀ := by
    rintro ⟨-, hlt⟩
    rw [h.2] at hlt
    exact lt_irrefl _ hlt
  have hsel_sub {H₀ : Hole d} (h : H₀ ∈ selectedHoles p n Pm st ω) : H₀ ∈ holes p st.labels :=
    h.1
  refine ⟨hrhoB, hhB, fun H₀ hH₀ hT => ?_, fun H₀ hH₀ hU => ?_, ?_⟩
  · by_cases hA : H₀ ∈ PG
    · filter_upwards [ae_restrict_of_ae hcongr, ae_restrict_of_ae hdrift',
        hinv.untreated H₀ hH₀ (hnot_treated_of_mem hA), NlFamily.sum_on_hole_mem hG hfam hA,
        NlFamily.chi_on_hole hG hfam hA, hone H₀ hA] with x h1 h2 h3 h4 h5 h6
      rw [h1, h2, h3, h4, h5, h6]
      simp only [add_neg_cancel]
    · have hgen : holeGen p st.labels H₀ ≠ n - g := fun e => hA ⟨hT.1, e⟩
      have hT' : NlTreated p n Pm st ω g H₀ := ⟨hT.1, by have := hT.2; omega⟩
      filter_upwards [ae_restrict_of_ae hcongr, ae_restrict_of_ae hdrift',
        hinv.treated H₀ hH₀ hT', NlFamily.sum_on_hole_not_mem hG hfam (hsel_sub hH₀) hA]
        with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      simp only [smul_zero, add_zero]
  · have hA : H₀ ∉ PG := fun h => hU ⟨h.1, by have := h.2; omega⟩
    have hU' : ¬ NlTreated p n Pm st ω g H₀ := fun h => hU ⟨h.1, by have := h.2; omega⟩
    filter_upwards [ae_restrict_of_ae hcongr, ae_restrict_of_ae hdrift', ae_restrict_of_ae hrho',
      hinv.untreated H₀ hH₀ hU', NlFamily.sum_on_hole_not_mem hG hfam (hsel_sub hH₀) hA]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, h4, h5, h3]
    simp only [add_zero, mul_smul]
  · filter_upwards [hinv.offHoles, hdrift', hcongr, hrho'] with x hx0 hxd hc hr hxE
    rw [Set.mem_union, not_or] at hxE
    rw [hc, hxd, NlFamily.sum_off_holes hfam x hxE.2, hx0 (by
      rw [Set.mem_union, not_or]; exact hxE)]
    rfl

end IsotropicDrift.Construction

end
