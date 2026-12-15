/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.NlW1
public import IsotropicDrift.Proofs.UpdateNonlinear.Clauses
import IsotropicDrift.Proofs.UpdateNonlinear.SkewFinsum

/-!
# One generation of the loop: `W^{1,2d}_loc` regularity and skewness (Section 11)

If `(ρ_g, h_g)` is locally bounded with gradients in `L^{2d}_loc` and the corrections `(w_D, P_D)`
of the passing holes of the generation `g` are `W^{1,2d}` (the clauses of `l.patch`(a)), then so is
`(ρ_{g+1}, h_{g+1}) = (𝔥ρ_g, 𝔥 h_g + ΣP_D)` (`nlW1_succ`); if `h_g` is skew a.e. and every `P_D` is, so is
`h_{g+1}` (`skew_succ`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {g : ℕ}

theorem nlMemLpLocOn_congr_ae {V : Set (Vec d)} {q : ℝ≥0∞} {f f' : Vec d → ℝ}
    (h : MemLpLocOn V q f) (hff : f =ᵐ[volume] f') : MemLpLocOn V q f' :=
  fun K hK hKV => (h K hK hKV).ae_eq (ae_restrict_of_ae hff)

/-- A weak gradient agreeing a.e. with the gradient of an `NlW1` function. -/
theorem NlW1.of_grad_ae {u : Vec d → ℝ} {Du Dv : Vec d → Vec d} (hu : NlW1 u Du)
    (hweak : HasWeakGradientOn univ u Dv) (h : Dv =ᵐ[volume] Du) : NlW1 u Dv := by
  have hc (i : Fin d) : (fun x => Dv x i) =ᵐ[volume] fun x => Du x i :=
    h.mono fun x hx => by simp only [hx]
  exact ⟨⟨⟨hu.1.1.1, fun i => nlMemLpLocOn_congr_ae (hu.1.1.2.1 i) (hc i).symm, hweak⟩, hu.1.2⟩,
    fun i => nlMemLpLocOn_congr_ae (hu.2 i) (hc i).symm⟩

/-- The clauses at one hole give `NlW1` for the correction `w` and the entries of `P`. -/
theorem nlW1_of_patch (hd : 3 ≤ d) {out : PatchOut d} {Dw : Vec d → Vec d}
    {DP : Fin d → Fin d → Vec d → Vec d}
    (hw : MemLp out.w (2 * d : ℕ) volume) (hDw : VecMemLp (2 * d : ℕ) univ Dw)
    (hweak : HasWeakGradientOn univ out.w Dw) (hP : IsW1pMat (2 * d : ℕ) univ out.P DP) :
    NlW1 out.w Dw ∧ ∀ i j, NlW1 (fun x => out.P x i j) (DP i j) := by
  refine ⟨NlW1.of_w1p hd hw hDw hweak, fun i j => NlW1.of_w1p hd ?_ (hP.2.2 i j) (hP.2.1 i j)⟩
  have := hP.1 i j
  rwa [Measure.restrict_univ] at this

/-- **Regularity along the generation** (Section 11): `ρ_g, h_g` locally bounded with gradients in
`L^{2d}_loc` give the same for `ρ_{g+1}, h_{g+1}`. -/
theorem nlW1_succ (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hdisj : ∀ D ∈ nlPG p n Pm st ω g, ∀ D' ∈ nlPG p n Pm st ω g, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)))
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hg : g < n - 8)
    (hcl : ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D)
    {Dρ : Vec d → Vec d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hρ : NlW1 (dat.rhoSeq g) Dρ) (hh : ∀ i j, NlW1 (fun x => dat.hSeq g x i j) (Dh i j)) :
    ∃ (Dρ' : Vec d → Vec d) (Dh' : Fin d → Fin d → Vec d → Vec d),
      NlW1 (dat.rhoSeq (g + 1)) Dρ' ∧ ∀ i j, NlW1 (fun x => dat.hSeq (g + 1) x i j) (Dh' i j) := by
  classical
  obtain ⟨u, Dw, DP, hfam, -⟩ := nlFamily_of_clauses hd hG hdisj hdat hg hcl
  obtain ⟨hex, hrho, hhS⟩ := hdat.2.2.2.2.2.2.2 g hg
  let PG := nlPG p n Pm st ω g
  have hrho' : dat.rhoSeq (g + 1) =ᵐ[volume]
      fun x => nlChi PG (dat.nl g) x * dat.rhoSeq g x := hrho
  have hhS' : dat.hSeq (g + 1) =ᵐ[volume] fun x =>
      nlChi PG (dat.nl g) x • dat.hSeq g x + ∑ᶠ D ∈ PG, (dat.nl g D).P x := hhS
  -- the regularity of each correction, for the gradients of the family
  have hW : ∀ D ∈ PG, NlW1 (dat.nl g D).w (Dw D) ∧
      ∀ i j, NlW1 (fun x => (dat.nl g D).P x i j) (DP D i j) := by
    intro D hD
    obtain ⟨u0, Du0, hdir, hpo⟩ := hex D hD
    obtain ⟨Dw', DP', hmem, hDw', hweak', hP', -⟩ := hcl D hD u0 Du0 hdir hpo
    obtain ⟨hw1, hP1⟩ := nlW1_of_patch hd hmem hDw' hweak' hP'
    refine ⟨hw1.of_grad_ae (hfam.w_bdd D hD).1.weak ?_, fun i j => ?_⟩
    · exact updRes_grad_ae_eq (hfam.w_bdd D hD).1.weak hweak'
        (fun k => (hfam.w_bdd D hD).1.locallyIntegrable_grad k)
        (fun k => (hw1.1.1.locallyIntegrable_grad k))
    · refine (hP1 i j).of_grad_ae (hfam.P_bdd D hD i j).1.weak ?_
      exact updRes_grad_ae_eq (hfam.P_bdd D hD i j).1.weak (hP'.2.1 i j)
        (fun k => (hfam.P_bdd D hD i j).1.locallyIntegrable_grad k)
        (fun k => ((hP1 i j).1.1.locallyIntegrable_grad k))
  let Dχ : Vec d → Vec d := fun x => ∑ᶠ D ∈ PG, Dw D x
  have hfarw : ∀ K : Set (Vec d), IsCompact K → ∃ s : Finset (Hole d), ↑s ⊆ PG ∧
      ∀ᵐ x ∂volume, x ∈ K → ∀ D ∈ PG, D ∉ s → (dat.nl g D).w x = 0 ∧ Dw D x = 0 := by
    intro K hK
    obtain ⟨s, hs, hfar⟩ := NlFamily.finite_far hG hfam.sub hK
    refine ⟨s, hs, (hfam.ae_supp hG).mono fun x hx hxK D hD hDs => ?_⟩
    have := hx D hD (hfar x hxK D hD hDs)
    exact ⟨this.1, this.2.1⟩
  have hsum : NlW1 (fun x => ∑ᶠ D ∈ PG, (dat.nl g D).w x) Dχ :=
    NlW1.finsum_mem (fun D hD => (hW D hD).1) hfarw
  have hχ : NlW1 (nlChi PG (dat.nl g)) Dχ := by
    have h1 := (NlW1.const (d := d) 1).add hsum
    simp only [zero_add] at h1
    exact h1.congr_ae (EventuallyEq.symm (hfam.chi_ae hG))
  let Dρ' : Vec d → Vec d := fun x => nlChi PG (dat.nl g) x • Dρ x + dat.rhoSeq g x • Dχ x
  let Dh' : Fin d → Fin d → Vec d → Vec d := fun i j x =>
    (nlChi PG (dat.nl g) x • Dh i j x + dat.hSeq g x i j • Dχ x) + ∑ᶠ D ∈ PG, DP D i j x
  refine ⟨Dρ', Dh', (hχ.mul hρ).congr_ae (EventuallyEq.symm hrho'), fun i j => ?_⟩
  have hPb : NlW1 (fun x => ∑ᶠ D ∈ PG, (dat.nl g D).P x i j) (fun x => ∑ᶠ D ∈ PG, DP D i j x) := by
    refine NlW1.finsum_mem (fun D hD => (hW D hD).2 i j) fun K hK => ?_
    obtain ⟨s, hs, hfar⟩ := NlFamily.finite_far hG hfam.sub hK
    refine ⟨s, hs, (hfam.ae_supp hG).mono fun x hx hxK D hD hDs => ?_⟩
    have h := hx D hD (hfar x hxK D hD hDs)
    exact ⟨by rw [h.2.2.1]; rfl, h.2.2.2 i j⟩
  refine ((hχ.mul (hh i j)).add hPb).congr_ae ?_
  filter_upwards [hhS', hfam.P_apply_ae hG] with x hx hP
  rw [hx]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact congrArg (nlChi PG (dat.nl g) x * dat.hSeq g x i j + ·) (hP i j).symm

/-- **Skewness along the generation**: `h_g` and every `P_D` skew a.e. give `h_{g+1}` skew a.e. -/
theorem skew_succ (hG : UpdResGeom p n st) (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hg : g < n - 8) (hhs : ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew (dat.hSeq g x))
    (hPs : ∀ D ∈ nlPG p n Pm st ω g, ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew ((dat.nl g D).P x)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew (dat.hSeq (g + 1) x) := by
  obtain ⟨-, -, hhS⟩ := hdat.2.2.2.2.2.2.2 g hg
  have hcount : (nlPG p n Pm st ω g).Countable := hG.countable_holes.mono nlPG_subset
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ nlPG p n Pm st ω g,
      IsSkew ((dat.nl g D).P x) := (ae_ball_iff hcount).mpr hPs
  filter_upwards [hhS, hhs, hall] with x hx h1 h2
  have hx' : dat.hSeq (g + 1) x = nlChi (nlPG p n Pm st ω g) (dat.nl g) x • dat.hSeq g x +
      ∑ᶠ D ∈ nlPG p n Pm st ω g, (dat.nl g D).P x := hx
  rw [hx']
  exact isSkew_add (isSkew_smul _ h1) (isSkew_finsum_mem _ _ h2)

end IsotropicDrift.Construction

end
