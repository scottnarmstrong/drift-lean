/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.NlStep
public import IsotropicDrift.Proofs.UpdateNonlinear.PassHole
import IsotropicDrift.Proofs.UpdateGauge.Calculus
import IsotropicDrift.Proofs.UpdateNonlinear.SkewFinsum

/-!
# One generation of the nonlinear step, from the clause of that generation alone

The generation lemmas of `UpdateNonlinear` and `UpdateGauge` are stated for data satisfying all of
`IsUpdateData`, but use only the clause of one generation. The construction of the data needs them
before the later generations exist, so they are restated here with that clause as hypothesis:

* `NlxGen`: the clause of the generation `g` (the body of the generation loop of `IsUpdateData`);
* `nlx_nlFamily`, `nlx_nlW1_succ`, `nlx_skew_succ`: the regularity and the skewness of the next
  pair;
* `nlx_smallness`: the smallness `κ_D < 1/2` of `l.patch`(b) at a passing hole (Section 11);
* `nlx_holeFacts`: the bounds of `l.patch`(b) at a passing hole (Section 11).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {g : ℕ}

/-- The clause of the generation loop of `IsUpdateData` for the generation `g` (Section 11): the
nonlinear corrections of the passing holes of generation `n - g`, and the next pair. -/
@[expose] def NlxGen (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (g : ℕ) : Prop :=
  (∀ D ∈ passSet p n Pm st ω g, ∃ (u : Vec d → ℝ) (Du : Vec d → Vec d),
    IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x).transpose)
      (vecIndicator D.carrier (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)))
      (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
    IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g))
      (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (dat.nl g D)) ∧
  (dat.rhoSeq (g + 1) =ᵐ[volume] fun x => multG p dat n Pm st ω g x * dat.rhoSeq g x) ∧
  (dat.hSeq (g + 1) =ᵐ[volume] fun x =>
    multG p dat n Pm st ω g x • dat.hSeq g x + skewG p dat n Pm st ω g x)

/-- The data of the generation loop satisfy `IsUpdateData` if they satisfy the linear block, the two
initial identities and the clause of every generation. -/
theorem nlx_isUpdateData
    (h1 : dat.f 0 =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (st.residual ω (p.S.m n)))
    (h2 : ∀ ν ≤ nSub d, ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (dat.f ν))
    (h3 : ∀ i ∈ oldRoots p st, VecMemLp ⊤ Set.univ (dat.dlam i) ∧
      HasWeakGradientOn Set.univ (lamAnn p st i) (dat.dlam i))
    (h4 : ∀ ν < (nSub d), ∀ z : Fin d → ℤ, VecMemLp ⊤ Set.univ (dat.deta ν z) ∧
      HasWeakGradientOn Set.univ (etaPart st (substepScale p n (ν + 1)) z) (dat.deta ν z))
    (h5 : ∀ ν < (nSub d),
      (∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (6 * substepScale p n (ν + 1))
        IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose)
          (dat.f ν) (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) ∧
        ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K (dat.dphi ν z)) ∧
      IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) ∧
      (∀ K : Set (Vec d), IsCompact K →
        VecMemLp (2 * d : ℕ) K (jNu p kit dat n σ Pm st ω ν) ∧
        MemLp (dat.divJ ν) (2 * d : ℕ) (volume.restrict K)) ∧
      (∀ D ∈ selectedHoles p n Pm st ω, IsPatchOut p kit n st.labels 0 D (st.coeff ω)
        (gNu p kit dat n σ Pm st ω ν) (vLin p dat n σ Pm st ω ν D)
        (dvLin p dat n σ Pm st ω ν D) (xiLin p kit dat n σ Pm st ω ν D) (dat.lin ν D)) ∧
      (dat.f (ν + 1) =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
        (1 - ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
            capTheta p dat n σ Pm st ω ν z) • dat.f ν x + gNu p kit dat n σ Pm st ω ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x)))
    (h6 : dat.rhoSeq 0 =ᵐ[volume] rhoLin p dat n σ Pm st ω)
    (h7 : dat.hSeq 0 =ᵐ[volume] hLin p kit dat n σ Pm st ω)
    (h8 : ∀ g < n - 8, NlxGen p kit dat n Pm st ω g) :
    IsUpdateData p kit dat n σ Pm st ω :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The clause of the generation `g` in data satisfying `IsUpdateData`. -/
theorem nlx_gen_of_isUpdateData (h : IsUpdateData p kit dat n σ Pm st ω) (hg : g < n - 8) :
    NlxGen p kit dat n Pm st ω g :=
  h.2.2.2.2.2.2.2 g hg

/-- The correction `(w, P)` of a hole vanishes with its gradients away from the `1.65`-ball. -/
private theorem nlx_correction_support (hd : 0 < d) (hG : UpdResGeom p n st) {D : Hole d}
    (hD : D ∈ holes p st.labels) {out : PatchOut d} {Dw : Vec d → Vec d}
    {DP : Fin d → Fin d → Vec d → Vec d}
    (hDw : VecMemLp (2 * d : ℕ) univ Dw) (hw : HasWeakGradientOn univ out.w Dw)
    (hP : IsW1pMat (2 * d : ℕ) univ out.P DP)
    (hw0 : ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → out.w x = 0)
    (hPz : ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → out.P x = 0) :
    ∀ᵐ x ∂volume, x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
      out.w x = 0 ∧ Dw x = 0 ∧ out.P x = 0 ∧ ∀ i j, DP i j x = 0 := by
  have hR := (hG.hole D hD).2.2.1
  have h2 : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  let C := closedEBall D.rootCenter (1.65 * D.rootRadius)
  have hC : IsClosed C :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hout {x : Vec d} (hx : x ∉ C) {r : ℝ} (hr : r ≤ 1.65) :
      x ∉ eBall D.rootCenter (r * D.rootRadius) := fun h =>
    hx ((show vecEuclideanNorm (x - D.rootCenter) < r * D.rootRadius from h).le.trans
      (mul_le_mul_of_nonneg_right hr hR.le))
  have hwC : ∀ᵐ x ∂volume, x ∈ Cᶜ → out.w x = 0 :=
    hw0.mono fun x hx hxC => hx (hout hxC (by norm_num))
  have hDwL (k : Fin d) : LocallyIntegrable (fun x => Dw x k) volume := by
    have h := hDw k
    rw [Measure.restrict_univ] at h
    exact h.locallyIntegrable h2
  have hDwC := updRes_grad_ae_zero_on hC.isOpen_compl hw hDwL hwC
  have hPC : ∀ᵐ x ∂volume, x ∈ Cᶜ → out.P x = 0 :=
    hPz.mono fun x hx hxC => hx (hout hxC le_rfl)
  have hDPC (i j : Fin d) : ∀ᵐ x ∂volume, x ∈ Cᶜ → DP i j x = 0 := by
    refine updRes_grad_ae_zero_on hC.isOpen_compl (hP.2.1 i j) (fun k => ?_)
      (hPC.mono fun x hx hxC => by rw [hx hxC]; rfl)
    have h := hP.2.2 i j k
    rw [Measure.restrict_univ] at h
    exact h.locallyIntegrable h2
  filter_upwards [hwC, hDwC, hPC, ae_all_iff.mpr fun i => ae_all_iff.mpr (hDPC i)]
    with x h₁ h₂ h₃ h₄ hx
  exact ⟨h₁ hx, h₂ hx, h₃ hx, fun i j => h₄ i j hx⟩

/-- The nonlinear corrections of one generation form an `NlFamily`. -/
theorem nlx_nlFamily (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hdisj : ∀ D ∈ nlPG p n Pm st ω g, ∀ D' ∈ nlPG p n Pm st ω g, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)))
    (hgen : NlxGen p kit dat n Pm st ω g)
    (hcl : ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D) :
    ∃ (u : Hole d → Vec d → ℝ) (Dw : Hole d → Vec d → Vec d)
      (DP : Hole d → Fin d → Fin d → Vec d → Vec d),
      NlFamily p st (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g)) (nlPG p n Pm st ω g)
        (dat.nl g) (fun D x => u D x • (dat.rhoSeq g x • deltaB p n ω x)) Dw DP := by
  classical
  have hex : ∀ D ∈ nlPG p n Pm st ω g, ∃ (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x).transpose)
        (vecIndicator D.carrier (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)))
        (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
      IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g))
        (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (dat.nl g D) := hgen.1
  choose! u Du hdir hpo using hex
  choose! Dw DP hc using fun D (hD : D ∈ nlPG p n Pm st ω g) =>
    hcl D hD (u D) (Du D) (hdir D hD) (hpo D hD)
  refine ⟨u, Dw, DP, ⟨nlPG_subset, hdisj, fun D hD => ?_, fun D hD i j => ?_,
    fun D hD => (hc D hD).2.2.2.2.1, fun D hD => ?_, fun D hD => (hc D hD).2.2.2.2.2.1,
    fun D hD => (hc D hD).2.2.2.2.2.2.1⟩⟩
  · exact updResBdd_of_w1p hd (hc D hD).1 (hc D hD).2.1 (hc D hD).2.2.1
  · have hP := (hc D hD).2.2.2.1
    exact updResBdd_of_w1p hd (by simpa only [Measure.restrict_univ] using hP.1 i j)
      (hP.2.2 i j) (hP.2.1 i j)
  · have hPz : ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) →
        (dat.nl g D).P x = 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hPe, _⟩ := hpo D hD
      filter_upwards [hPe] with x hx hxn
      rw [hx, indicator_of_notMem hxn]
    exact nlx_correction_support (by omega) hG (nlPG_subset hD) (hc D hD).2.1 (hc D hD).2.2.1
      (hc D hD).2.2.2.1 (hc D hD).2.2.2.2.1 hPz

/-- **Regularity along the generation** (Section 11). -/
theorem nlx_nlW1_succ (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hdisj : ∀ D ∈ nlPG p n Pm st ω g, ∀ D' ∈ nlPG p n Pm st ω g, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)))
    (hgen : NlxGen p kit dat n Pm st ω g)
    (hcl : ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D)
    {Dρ : Vec d → Vec d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hρ : NlW1 (dat.rhoSeq g) Dρ) (hh : ∀ i j, NlW1 (fun x => dat.hSeq g x i j) (Dh i j)) :
    ∃ (Dρ' : Vec d → Vec d) (Dh' : Fin d → Fin d → Vec d → Vec d),
      NlW1 (dat.rhoSeq (g + 1)) Dρ' ∧ ∀ i j, NlW1 (fun x => dat.hSeq (g + 1) x i j) (Dh' i j) := by
  classical
  obtain ⟨u, Dw, DP, hfam⟩ := nlx_nlFamily hd hG hdisj hgen hcl
  obtain ⟨hex, hrho, hhS⟩ := hgen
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

/-- **Skewness along the generation.** -/
theorem nlx_skew_succ (hG : UpdResGeom p n st) (hgen : NlxGen p kit dat n Pm st ω g)
    (hhs : ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew (dat.hSeq g x))
    (hPs : ∀ D ∈ nlPG p n Pm st ω g, ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew ((dat.nl g D).P x)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew (dat.hSeq (g + 1) x) := by
  have hhS := hgen.2.2
  have hcount : (nlPG p n Pm st ω g).Countable := hG.countable_holes.mono nlPG_subset
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ nlPG p n Pm st ω g,
      IsSkew ((dat.nl g D).P x) := (ae_ball_iff hcount).mpr hPs
  filter_upwards [hhS, hhs, hall] with x hx h1 h2
  have hx' : dat.hSeq (g + 1) x = nlChi (nlPG p n Pm st ω g) (dat.nl g) x • dat.hSeq g x +
      ∑ᶠ D ∈ nlPG p n Pm st ω g, (dat.nl g D).P x := hx
  rw [hx']
  exact isSkew_add (isSkew_smul _ h1) (isSkew_finsum_mem _ _ h2)

/-- **The smallness of `l.patch`(b) at a passing hole** (Section 11): the datum `ρ_g Δb_n` is in
`L^{2d}(D)` and `κ_D < 1/2`, with the arithmetic used for the bounds of the corrections. -/
theorem nlx_smallness (hd : 3 ≤ d) {Cb e : ℝ} (hG : UpdResGeom p n st)
    (hω : InRealizationSpace p.Lam ω) (hρn : ∀ x, 0 < st.fields.rho x) {D : Hole d}
    (hD : D ∈ passSet p n Pm st ω g) {ρ : Vec d → ℝ} (hρc : Continuous ρ)
    (hQ1 : ∀ᵐ x ∂(volume : Measure (Vec d)),
      1 / 2 * st.fields.rho x ≤ ρ x ∧ ρ x ≤ 2 * st.fields.rho x)
    (hcD : 1 ≤ p.E.cDepth)
    (hnum : (2 + (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2)) *
        (2 * p.E.cDepth * ((volume (eBall (0 : Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ)))) *
        p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n ≤ e) (he : e < 1) :
    VecMemLp (2 * d : ℕ) D.carrier (fun x => ρ x • deltaB p n ω x) ∧
      vecLpNorm (2 * d : ℕ) D.carrier (fun x => ρ x • deltaB p n ω x) ≠ ⊤ ∧
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier (fun x => ρ x • deltaB p n ω x)).toReal < 1 / 2 ∧
      0 ≤ e ∧
      2 * p.E.cDepth * (p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier (fun x => ρ x • deltaB p n ω x)).toReal) ≤ e ∧
      (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2) *
        (p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
          (vecLpNorm (2 * d : ℕ) D.carrier (fun x => ρ x • deltaB p n ω x)).toReal) ≤ e := by
  have hd0 : 0 < d := by omega
  obtain ⟨hDo, -, hR, -, hDB1, -⟩ := hG.hole D (passSet_subset_holes g hD)
  have hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) :=
    hDB1.trans (eBall_mul_mono (by norm_num) (by norm_num))
  have hvm := datum_memLp (p := p) (n := n) hω hR hDo.measurableSet hDB hρc
  have hvv : ∀ᵐ x ∂(volume.restrict D.carrier : Measure (Vec d)),
      vecEuclideanNorm (ρ x • deltaB p n ω x) ≤
        2 * vecEuclideanNorm (st.fields.rho x • deltaB p n ω x) := by
    filter_upwards [ae_restrict_of_ae hQ1] with x ⟨h1, h2⟩
    have hρ0 := hρn x
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_pos hρ0,
      abs_of_nonneg (by linarith only [h1, hρ0])]
    nlinarith only [h2, vecEuclideanNorm_nonneg (deltaB p n ω x)]
  obtain ⟨hVfin, hT⟩ := pass_size hd0 hR hDB hD.1.2 hvm hvv
  have hY : 0 ≤ p.S.r n ^ (-(1.9 * p.K.tau p.α)) :=
    Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _
  have hε : 0 ≤ p.S.eps n := by
    have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
    unfold ScaleParameters.eps; positivity
  have hKd : 0 ≤ ((volume (eBall (0 : Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ))) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hE : 0 ≤ (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2) := by positivity
  obtain ⟨hκ, hw, hp⟩ := pass_real hcD hKd hY hε hT hE hnum he
  have he0 : 0 ≤ e := by
    have : 0 ≤ (2 + (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2)) *
        (2 * p.E.cDepth * ((volume (eBall (0 : Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ)))) *
        p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n := by
      have := p.E.one_le_cDepth
      positivity
    linarith only [this, hnum]
  refine ⟨hvm, hVfin, ?_, he0, hw, hp⟩
  have : p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
      (vecLpNorm (2 * d : ℕ) D.carrier (fun x => ρ x • deltaB p n ω x)).toReal =
      p.E.cDepth * (p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier (fun x => ρ x • deltaB p n ω x)).toReal) := by
    ring
  rw [this]; exact hκ

/-- **`HoleFacts` at a passing hole** (Section 11), from `l.patch`(b) and the clause of the
generation. -/
theorem nlx_holeFacts (hd : 3 ≤ d) {Cb e : ℝ} (hB : PatchBUsed p kit Cb)
    (hH : IsAdmissibleHierarchy p.S n st.labels) (hG : UpdResGeom p n st)
    (hω : InRealizationSpace p.Lam ω) (hgen : NlxGen p kit dat n Pm st ω g)
    (hρn : ∀ x, 0 < st.fields.rho x) {D : Hole d}
    (hD : D ∈ passSet p n Pm st ω g) {Dρ : Vec d → Vec d}
    {Dh : Fin d → Fin d → Vec d → Vec d}
    (hPH : PatchHyp p Cb n st.labels 2 D ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh)
    (hρc : Continuous (dat.rhoSeq g))
    (hQ1 : ∀ᵐ x ∂(volume : Measure (Vec d)),
      1 / 2 * st.fields.rho x ≤ dat.rhoSeq g x ∧ dat.rhoSeq g x ≤ 2 * st.fields.rho x)
    (hcD : 1 ≤ p.E.cDepth)
    (hnum : (2 + (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2)) *
        (2 * p.E.cDepth * ((volume (eBall (0 : Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ)))) *
        p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n ≤ e) (he : e < 1) :
    HoleFacts p dat n st e g D := by
  obtain ⟨-, -, hR, -⟩ := hG.hole D (passSet_subset_holes g hD)
  obtain ⟨hvm, hVfin, hκ, he0, hw, hp⟩ :=
    nlx_smallness hd hG hω hρn hD hρc hQ1 hcD hnum he
  obtain ⟨u, Du, hdir, hpo⟩ := hgen.1 D hD
  obtain ⟨hU, hrest⟩ := hB n st.labels hH D 2 (passSet_subset_holes g hD) (Or.inr rfl) ω.a
    (dat.rhoSeq g) Dρ (dat.hSeq g) Dh hPH _ hvm hκ u Du hdir
  obtain ⟨hW, hP⟩ := hrest (dat.nl g D) hpo
  have hrr : 0 ≤ p.S.r n ^ (2 * p.K.delta1 p.α) :=
    Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _
  have hE : 0 ≤ (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2) := by positivity
  exact facts_of_norm_bounds (S := eBall D.rootCenter (1.65 * D.rootRadius) \
      (D.carrier ∩ dilatedSet p n st.labels 4)) hR hVfin he0 hW hU hP (by linarith only [hcD]) hrr
    hE (by linarith only [hw]) (by linarith only [hp])

end IsotropicDrift.Construction

end
