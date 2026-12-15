/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExistsNl.Context
public import IsotropicDrift.Proofs.UpdateExistsNl.Flat
import IsotropicDrift.Proofs.PatchBForall.OutCongr
import IsotropicDrift.Proofs.UpdateBoundsA.Setup
import IsotropicDrift.Proofs.UpdateBoundsA.PatchOutSupport
import IsotropicDrift.Proofs.UpdateExistsNl.Loop

/-!
# Uniqueness of the generation loop of `d.update` (Section 11)

Two data satisfying `IsUpdateData`, with continuous pairs `(ρ_g, h_g)` and a.e. equal linear pairs,
have the same pairs at every generation: at each passing hole the solution `u` is unique a.e.
(`l.patch`(b)), and so is the compact correction (`l.patch`(a)); the next pairs are then a.e. equal,
hence equal by continuity.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.PatchA

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {Ca Cb : ℝ}
  {dat dat' : UpdateData d}

/-- The invariant of `nl_loop` for data satisfying `IsUpdateData` with continuous pairs. -/
theorem NlxCtx.loopInv (hd : 3 ≤ d) (X : NlxCtx κ p kit n σ Pm st ω Ca Cb)
    (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hlin : NlxLinFacts p kit dat n σ Pm st ω)
    (hcont : ∀ g ≤ n - 8, Continuous (dat.rhoSeq g) ∧ Continuous (dat.hSeq g)) :
    NlSetup p dat n Pm st ω (p.E.cDepth ^ (n + 1) * Mraw p.S n)
        (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) ∧
      ∀ g ≤ n - 8, NlLoopInv p kit dat n Pm st ω (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) g := by
  have S : NlSetup p dat n Pm st ω (p.E.cDepth ^ (n + 1) * Mraw p.S n)
      (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) := by
    refine X.setup dat hlin hdat.2.2.2.2.2.1 hdat.2.2.2.2.2.2.1 (recur_of_data hdat) ?_ ?_
    · intro g hg D hD
      obtain ⟨u, hout⟩ := patchOut_of_data hdat hg hD
      exact X.scalar D (passSet_subset_holes g hD) _ _ _ _ _ _ hout
    · intro g hg D hD
      obtain ⟨u, hout⟩ := patchOut_of_data hdat hg hD
      exact hout.P_support
  refine ⟨S, ?_⟩
  obtain ⟨⟨Dρ0, hρ0⟩, hh0⟩ := hlin.2.1
  choose Dh0 hDh0 using hh0
  have hρ0' : NlW1 (dat.rhoSeq 0) Dρ0 := hρ0.congr_ae (EventuallyEq.symm hdat.2.2.2.2.2.1)
  have hhh : ∀ i j, NlW1 (fun x => dat.hSeq 0 x i j) (Dh0 i j) := fun i j =>
    (hDh0 i j).congr_ae (by
      filter_upwards [hdat.2.2.2.2.2.2.1] with x hx
      rw [hx])
  have hsk0 : ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew (dat.hSeq 0 x) := by
    filter_upwards [hdat.2.2.2.2.2.2.1, hlin.2.2] with x hx hs
    rw [hx]; exact hs
  have h0 : NlLoopInv p kit dat n Pm st ω (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) 0 :=
    ⟨⟨Dρ0, Dh0, hρ0', hhh⟩, hsk0, fun g' hg' => absurd hg' (Nat.not_lt_zero _),
      fun g' hg' => absurd hg' (Nat.not_lt_zero _)⟩
  exact nl_loop hd S X.geom X.hH X.space X.Lam_one X.Lam_le hdat X.repr hcont X.patchA X.Ca_one
    X.patchB X.Cb_one p.E.one_le_cDepth X.num X.num_lt h0

/-- **Uniqueness of the generation loop** (Section 11): the pairs of two update data with
a.e. equal linear pairs are equal at every generation. -/
theorem NlxCtx.loop_unique (hd : 3 ≤ d) (X : NlxCtx κ p kit n σ Pm st ω Ca Cb)
    (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hdat' : IsUpdateData p kit dat' n σ Pm st ω)
    (hlin : NlxLinFacts p kit dat n σ Pm st ω)
    (hρ : rhoLin p dat n σ Pm st ω =ᵐ[volume] rhoLin p dat' n σ Pm st ω)
    (hh : hLin p kit dat n σ Pm st ω =ᵐ[volume] hLin p kit dat' n σ Pm st ω)
    (hcont : ∀ g ≤ n - 8, Continuous (dat.rhoSeq g) ∧ Continuous (dat.hSeq g))
    (hcont' : ∀ g ≤ n - 8, Continuous (dat'.rhoSeq g) ∧ Continuous (dat'.hSeq g)) :
    ∀ g ≤ n - 8, dat.rhoSeq g = dat'.rhoSeq g ∧ dat.hSeq g = dat'.hSeq g := by
  obtain ⟨S, hinv⟩ := X.loopInv hd hdat hlin hcont
  intro g
  induction g with
  | zero =>
    intro hg
    refine ⟨Measure.eq_of_ae_eq (μ := (volume : Measure (Vec d))) ?_ (hcont 0 hg).1 (hcont' 0 hg).1,
      Measure.eq_of_ae_eq (μ := (volume : Measure (Vec d))) ?_ (hcont 0 hg).2 (hcont' 0 hg).2⟩
    · exact hdat.2.2.2.2.2.1.trans (hρ.trans (EventuallyEq.symm hdat'.2.2.2.2.2.1))
    · exact hdat.2.2.2.2.2.2.1.trans (hh.trans (EventuallyEq.symm hdat'.2.2.2.2.2.2.1))
  | succ g ih =>
    intro hg
    have hg' : g < n - 8 := by omega
    obtain ⟨eρ, eh⟩ := ih (by omega)
    obtain ⟨⟨Dρ, Dh, hρw, hhw⟩, hsk, hF, -⟩ := hinv g (by omega)
    obtain ⟨-, hQ1, hPH⟩ := X.premises hg' S hF (hcont g (by omega)).1 (hcont g (by omega)).2 hsk
      hρw hhw
    obtain ⟨hex, hr1, hh1⟩ := nlx_gen_of_isUpdateData hdat hg'
    obtain ⟨hex', hr2, hh2⟩ := nlx_gen_of_isUpdateData hdat' hg'
    -- the corrections agree
    have hcorr : ∀ D ∈ passSet p n Pm st ω g,
        (dat.nl g D).w =ᵐ[volume] (dat'.nl g D).w ∧
          (dat.nl g D).P =ᵐ[volume] (dat'.nl g D).P := by
      intro D hD
      have hDh : D ∈ holes p st.labels := passSet_subset_holes g hD
      obtain ⟨-, -, hR, -, hDB1, -⟩ := X.geom.hole D hDh
      have hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) :=
        hDB1.trans (eBall_mul_mono (by norm_num) (by norm_num))
      obtain ⟨u, Du, hdir, hpo⟩ := hex D hD
      obtain ⟨u', Du', hdir', hpo'⟩ := hex' D hD
      rw [← eρ, ← eh] at hdir' hpo'
      obtain ⟨hvm, -, hκ, -⟩ := nlx_smallness hd X.geom X.space X.rho_pos hD
        (hcont g (by omega)).1 hQ1 p.E.one_le_cDepth X.num X.num_lt
      have hu := ((X.solve n st.labels X.hH D 2 hDh (Or.inr rfl) ω.a (dat.rhoSeq g) Dρ
        (dat.hSeq g) Dh (hPH D hD Cb X.Cb_one) _ hvm hκ).2 u u' Du Du' hdir hdir').1
      have huD : u' =ᵐ[volume.restrict D.carrier] u :=
        ae_restrict_of_ae_restrict_of_subset hDB hu
      have Y := X.ctx D hDh ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh (hPH D hD 1 le_rfl)
      have hFF : (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x))
          =ᵐ[volume.restrict D.carrier]
          fun x => u' x • (dat.rhoSeq g x • deltaB p n ω x) := by
        filter_upwards [huD] with x hx
        rw [hx]
      obtain ⟨h1, h2, -⟩ := Proofs.PatchBForall.patchOut_ae_congr Y hpo.1 hpo'.1 hFF
        EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl hpo hpo'
      exact ⟨h1, h2⟩
    have hcount : (passSet p n Pm st ω g).Countable :=
      X.geom.countable_holes.mono (passSet_subset_holes g)
    have hw : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ passSet p n Pm st ω g,
        (dat.nl g D).w x = (dat'.nl g D).w x :=
      (ae_ball_iff hcount).mpr fun D hD => (hcorr D hD).1
    have hP : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ passSet p n Pm st ω g,
        (dat.nl g D).P x = (dat'.nl g D).P x :=
      (ae_ball_iff hcount).mpr fun D hD => (hcorr D hD).2
    have hm : ∀ᵐ x ∂(volume : Measure (Vec d)),
        multG p dat n Pm st ω g x = multG p dat' n Pm st ω g x ∧
          skewG p dat n Pm st ω g x = skewG p dat' n Pm st ω g x := by
      filter_upwards [hw, hP] with x h1 h2
      refine ⟨finprod_mem_congr rfl fun D hD => ?_, finsum_mem_congr rfl fun D hD => h2 D hD⟩
      show 1 + (dat.nl g D).w x = 1 + (dat'.nl g D).w x
      rw [h1 D hD]
    refine ⟨Measure.eq_of_ae_eq (μ := (volume : Measure (Vec d))) ?_ (hcont _ hg).1 (hcont' _ hg).1,
      Measure.eq_of_ae_eq (μ := (volume : Measure (Vec d))) ?_ (hcont _ hg).2 (hcont' _ hg).2⟩
    · filter_upwards [hr1, hr2, hm] with x h1 h2 h3
      rw [h1, h2, h3.1, eρ]
    · filter_upwards [hh1, hh2, hm] with x h1 h2 h3
      rw [h1, h2, h3.1, h3.2, eh]

end IsotropicDrift.Construction

end
