/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExistsNl.Steps
public import IsotropicDrift.Proofs.UpdateExistsNl.LinFacts
public import IsotropicDrift.Proofs.UpdateNonlinear.Loop
public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Proofs.UpdateNonlinear.Main
import IsotropicDrift.Proofs.UpdateNonlinear.PrefixNl
import IsotropicDrift.Proofs.UpdateBoundsA.Setup
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Proofs.UpdateBoundsA.Inclusions
import IsotropicDrift.Foundations.PatchCore.ScalarValues
import IsotropicDrift.Proofs.PatchBForall.Main
import IsotropicDrift.Proofs.UpdateResidual.Geometry

/-!
# The facts about one realization used by the nonlinear step

`NlxCtx`: the geometry of the holes, the lemmas `l.patch`(a), (b) at the constants of the prefix,
the numerical absorptions of Section 11, and the construction of `NlSetup` from the identities of the
data.
`nlx_context` proves it for every stage state satisfying (H3), for all sufficiently small constants
and large scales.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.PatchA

variable {d : ℕ}

/-- Existence and almost everywhere uniqueness of the solution `u` of the nonlinear problem of
`l.patch`(b) (Section 11), for the floor constant `C`. -/
@[expose] def NlxPatchSolve (p : ConstructionParams d) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
    ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
      (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
      PatchHyp p C n H tr D a ρ Dρ h Dh →
    ∀ vv : Vec d → Vec d, VecMemLp (2 * d : ℕ) D.carrier vv →
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
          (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2 →
      (∃ (u : Vec d → ℝ) (Du : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose)
          (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
          u Du) ∧
      ∀ (u u' : Vec d → ℝ) (Du Du' : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose)
          (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
          u Du →
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose)
          (vecIndicator D.carrier (fun x => u' x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
          u' Du' →
          u' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] u ∧
          Du' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] Du

/-- The facts about the realization `ω` and the stage state `st` used by the nonlinear step. -/
structure NlxCtx (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (Ca Cb : ℝ) : Prop where
  hH : IsAdmissibleHierarchy p.S n st.labels
  geom : UpdResGeom p n st
  space : InRealizationSpace p.Lam ω
  Lam_one : 1 ≤ p.Lam
  Lam_le : p.Lam ≤ 1 + p.K.c0
  repr : st.fields.IsRepresentative
  rho_pos : ∀ x, 0 < st.fields.rho x
  Ca_one : 1 ≤ Ca
  patchA : PatchAUsed p kit Ca
  Cb_one : 1 ≤ Cb
  patchB : PatchBUsed p kit Cb
  solve : NlxPatchSolve p Cb
  ctx : ∀ D ∈ holes p st.labels, ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
    (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
    PatchHyp p 1 n st.labels 2 D a ρ Dρ h Dh →
    PatchCtx κ p kit n st.labels 2 D (gaugedCoeff a ρ h)
  num : (2 + (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2)) *
      (2 * p.E.cDepth * ((volume (eBall (0 : Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ)))) *
      p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n ≤ p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n
  num_lt : p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n < 1
  scalar : ∀ D ∈ holes p st.labels, ∀ (c : Vec d → Mat d) (F : Vec d → Vec d) (v : Vec d → ℝ)
    (Dv ξ : Vec d → Vec d) (out : PatchOut d),
    IsPatchOut p kit n st.labels 2 D c F v Dv ξ out →
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → out.w x = 0
  setup : ∀ dat : UpdateData d, NlxLinFacts p kit dat n σ Pm st ω →
    (dat.rhoSeq 0 =ᵐ[volume] rhoLin p dat n σ Pm st ω) →
    (dat.hSeq 0 =ᵐ[volume] hLin p kit dat n σ Pm st ω) →
    (∀ᵐ x ∂(volume : Measure (Vec d)), ∀ g < n - 8,
      dat.rhoSeq (g + 1) x = multG p dat n Pm st ω g x * dat.rhoSeq g x ∧
        dat.hSeq (g + 1) x = multG p dat n Pm st ω g x • dat.hSeq g x +
          skewG p dat n Pm st ω g x) →
    (∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.nl g D).w x = 0) →
    (∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).P x = 0) →
    NlSetup p dat n Pm st ω (p.E.cDepth ^ (n + 1) * Mraw p.S n)
      (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n)

/-- `l.patch`(b) in the two forms used here, from the one statement `patch_b_forall`. -/
private theorem nlx_patchB (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 1 ≤ C ∧ BAt d fun K E α S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        PatchBUsed (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) kit C ∧
          NlxPatchSolve (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) C := by
  obtain ⟨C, hC, hB₀⟩ := patch_b_forall hd κ
  refine ⟨C, hC, BAt.mono hB₀ ?_⟩
  intro K E α S η h Lam h1 h2 kit hk
  have hB := h Lam h1 h2 kit hk
  dsimp only at hB
  refine ⟨?_, ?_⟩
  · intro n H hH D tr hD htr a ρ Dρ h' Dh hPH vv hvv hκ u Du hdir
    obtain ⟨-, -, hmain⟩ := hB n H hH D tr hD htr a ρ Dρ h' Dh hPH vv hvv hκ
    obtain ⟨-, -, hnorm, hout⟩ := hmain u Du hdir
    refine ⟨hnorm, fun out hpo => ?_⟩
    obtain ⟨-, hw, -, hP⟩ := hout out hpo
    exact ⟨hw, hP⟩
  · intro n H hH D tr hD htr a ρ Dρ h' Dh hPH vv hvv hκ
    obtain ⟨hex, huniq, -⟩ := hB n H hH D tr hD htr a ρ Dρ h' Dh hPH vv hvv hκ
    exact ⟨hex, huniq⟩

/-- **The context of the nonlinear step** holds for all sufficiently small constants and large
scales. -/
theorem nlx_context (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ Ca Cb : ℝ, BAt d fun K E α S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        ∀ (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d),
          let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
          IsAdmissibleHierarchy S n st.labels → InRealizationSpace Lam ω →
          st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
          (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
            vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
              (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
                vecEuclideanNorm ξ) →
          NlxCtx κ p kit n σ Pm st ω Ca Cb := by
  obtain ⟨Ca, hCa, hpa⟩ := BAt.patchA_used hd κ
  obtain ⟨Cb, hCb, hpb⟩ := nlx_patchB hd κ
  refine ⟨Ca, Cb, ?_⟩
  have hgeo := BAt.of_hierarchy (updateBoundsA_holes_countable hd)
  have hdisj := BAt.of_hierarchy (holes_same_gen_balls_disjoint hd)
  have hearl := BAt.of_hierarchy (hole_earlier_misses_ball hd)
  have hinc := BAt.of_hierarchy (dilated_inclusions hd)
  have hscal := BAt.of_hierarchy (Foundations.PatchCore.patch_out_scalar_geometry hd)
  have hG := BAt.of_hierarchy (updRes_geometry hd)
  have hX := BAt.of_hierarchy (patch_ctx hd κ)
  have hnum := BAt.numeric hd
  have hpn := BAt.pass_numeric hd Cb
  have heta := (BAt.eta (d := d)).and BAt.alpha
  refine BAt.mono (((((((((hgeo.and hdisj).and hearl).and hinc).and hscal).and hpa).and hpb).and
    hG).and hX).and (hpn.and (hnum.and heta))) ?_
  intro K E α S η ⟨⟨⟨⟨⟨⟨⟨⟨⟨hgeo, hdisj⟩, hearl⟩, hinc⟩, hscal⟩, hpa⟩, hpb⟩, hG⟩, hX⟩, hpn, hnum,
    ⟨heta, _⟩⟩ Lam hLam hLamη kit hkit n σ Pm st ω p hH hω hrep hρ hH3
  have hΛ : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [heta.2])
  have hinc' := hinc n _ hH E η Lam
  refine ⟨hH, hG E η Lam n st hH, hω, hLam, hΛ, hrep, hρ, hCa, hpa Lam hLam hLamη kit hkit, hCb,
    (hpb Lam hLam hLamη kit hkit).1, (hpb Lam hLam hLamη kit hkit).2, ?_, (hpn n).1,
    (hpn n).2, ?_, ?_⟩
  · intro D hD a ρ Dρ h Dh hPH
    exact hX E η Lam 1 le_rfl n _ hH D hD 2 (Or.inr rfl) kit hkit a ρ Dρ h Dh hPH
  · intro D hD c F v Dv ξ out hout
    exact (hscal E η Lam n _ hH D hD kit 2 c F v Dv ξ out hout).choose_spec.choose_spec.2.2.2
  intro dat hlin hr0 hh0 hrec hsw hsP
  obtain ⟨he, hne, hB, hB2⟩ := numeric_B_e (p := p) (hnum n) hd
  have hd0 : 0 < d := by omega
  have hr0' : chiG dat st 0 =ᵐ[volume] chiLin p dat n σ Pm st ω := by
    filter_upwards [hr0] with x hx
    unfold chiG rhoLin at *
    rw [hx]
    have := (hρ x).ne'
    field_simp
  refine ⟨he, hne, hB, hB2, hρ, ?_, a_close_ae hω hLam hΛ, ?_, ?_, hrec, hgeo n _ hH,
    hdisj n _ hH, hearl n _ hH, hinc'.2.1, hinc'.2.2.1, hsw, hsP⟩
  · filter_upwards [h3_ae hd0 hH3] with x hx hx0
    exact hx (by rw [hinc'.1]; exact hx0)
  · filter_upwards [hlin.1.1, hr0'] with x hx hx'
    rw [hx']
    linarith only [hx]
  · filter_upwards [hlin.1.2, hr0', hh0] with x hx hx' hx'' hxn
    have := hx hxn
    unfold jjG
    rw [hx', hx'']
    exact this.mono (by linarith only)

end IsotropicDrift.Construction

end
