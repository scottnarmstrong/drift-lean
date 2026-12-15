/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDec.Facts
import IsotropicDrift.Proofs.UpdateExistsNl.Unique
import IsotropicDrift.Proofs.UpdateExistsNl.Loop
import IsotropicDrift.Proofs.UpdateExistsNl.Steps
import IsotropicDrift.Proofs.UpdateNonlinear.Clauses
import IsotropicDrift.Proofs.UpdateNonlinear.LinSkew
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateBoundsA.Inclusions
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Proofs.UpdateBoundsA.Setup
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.UpdateResidual.Geometry

/-!
# `hdec`: `DecFacts` for a datum with the bounds and the regularity of the linear pair

`dec_stage`: from `e.upd.linbd` and the regularity of the linear pair (Section 11) for a
datum of the update with continuous pairs, the generation loop (`NlxCtx.loopInv`), the clauses of
`l.patch`(a), (b) at every hole and the error bound of `l.patch`(b) follow.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.PatchA

variable {d : ℕ}

theorem dec_stage (hd : 3 ≤ d) (κ : KitConstants d) :
    BAt d fun K E α S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        ∀ (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
          (dat : UpdateData d),
          let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
          IsAdmissibleHierarchy S n st.labels → InRealizationSpace Lam ω →
          st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
          (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
          (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
            vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
              (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
                vecEuclideanNorm ξ) →
          (∀ D ∈ holes p st.labels, D.rootRadius ≤ S.r n / 4) →
          IsUpdateData p kit dat n σ Pm st ω →
          (∀ g ≤ n - 8, Continuous (dat.rhoSeq g) ∧ Continuous (dat.hSeq g)) →
          ((∀ᵐ x ∂(volume : Measure (Vec d)),
              |chiLin p dat n σ Pm st ω x - 1| ≤ 1 / 4 * (E.cDepth ^ (n + 1) * Mraw S n)) ∧
            ∀ᵐ x ∂(volume : Measure (Vec d)),
              x ∉ holeUnion p st ∩ dilatedSet p n st.labels 2 →
                OpNormLe (hLin p kit dat n σ Pm st ω x - chiLin p dat n σ Pm st ω x • st.fields.h x)
                  (1 / 4 * (E.cDepth ^ (n + 1) * Mraw S n))) →
          ((∃ Dρ : Vec d → Vec d, NlW1 (rhoLin p dat n σ Pm st ω) Dρ) ∧
            ∀ i j : Fin d, ∃ Dh : Vec d → Vec d,
              NlW1 (fun x => hLin p kit dat n σ Pm st ω x i j) Dh) →
          DecFacts p kit dat n σ Pm st ω := by
  obtain ⟨Ca, Cb, hctx⟩ := nlx_context hd κ
  obtain ⟨C₂, hC₂, hE⟩ := dec_patchE hd κ
  have hgeo := BAt.of_hierarchy (updRes_geometry hd)
  have hinc := BAt.of_hierarchy (dilated_inclusions hd)
  have hrem := BAt.of_hierarchy (removed_subset_holes hd)
  refine BAt.mono ((((((hctx.and hE).and hgeo).and hinc).and hrem).and BAt.two_le_cDepth)) ?_
  intro K E α S η ⟨⟨⟨⟨⟨hctx, hE⟩, hgeo⟩, hinc⟩, hrem⟩, h2⟩ Lam hLam hLamη kit hkit n σ Pm st ω dat p
    hH hω hrep hρ hskew hH3 hrad hdat hcont hl1 hreg
  have X := hctx Lam hLam hLamη kit hkit n σ Pm st ω hH hω hrep hρ hH3
  have hG : UpdResGeom p n st := X.geom
  have hΛ : Lam ≤ 1 + K.c0 := X.Lam_le
  -- the skewness of the linear pair
  have hPHlin : ∀ D ∈ selectedHoles p n Pm st ω, ∃ (Dρ : Vec d → Vec d)
      (Dh : Fin d → Fin d → Vec d → Vec d),
      PatchHyp p Ca n st.labels 0 D ω.a st.fields.rho Dρ st.fields.h Dh := by
    intro D hD
    obtain ⟨hDo, -, hR, -⟩ := hG.hole D hD.1
    exact ⟨_, _, patchHyp_of_state hd X.Ca_one hω hLam hΛ hrep hρ hskew hH3 hDo hR
      (fun x hx => (hD.2.2.2 x hx).1)⟩
  obtain ⟨hlinCl, hlinSkew⟩ := linClauses_of_used X.patchA hH hdat hPHlin
  have hLinSkew := hLin_skew_ae (kit := kit) (σ := σ) (Pm := Pm) (ω := ω) (p := p)
    hG.countable_holes hskew hlinSkew
  have hlin : NlxLinFacts p kit dat n σ Pm st ω := ⟨hl1, hreg, hLinSkew⟩
  obtain ⟨S₀, hinv⟩ := X.loopInv hd hdat hlin hcont
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hW0 : dilatedSet p n st.labels 0 ⊆ holeUnion p st := by
    have h1 := (hinc n st.labels hH E η Lam).1
    have h2 : removedSet p n st.labels ⊆ holeUnion p st :=
      (hrem n st.labels hH).1.trans (hrem n st.labels hH).2
    rw [← h1]; exact h2
  obtain ⟨⟨Dρ0, hρ0⟩, hh0'⟩ := hreg
  choose Dh0 hDh0 using hh0'
  have hFall := (hinv (n - 8) le_rfl).2.2.1
  have hClall := (hinv (n - 8) le_rfl).2.2.2
  have key : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
      (∀ᵐ y ∂(volume : Measure (Vec d)),
        y ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).E y = 0) ∧
      vecLpNorm (2 * d : ℕ) univ (dat.nl g D).E ≤
        ENNReal.ofReal (E.cDepth * E.cDepth ^ (n + 1) * S.r n ^ (2 * K.delta1 α)) *
          vecLpNorm (2 * d : ℕ) D.carrier (fun x => dat.rhoSeq g x • deltaB p n ω x) ∧
      vecLpNorm (2 * d : ℕ) D.carrier (fun x => dat.rhoSeq g x • deltaB p n ω x) ≠ ⊤ ∧
      ∀ᵐ x ∂(volume.restrict D.carrier : Measure (Vec d)),
        vecEuclideanNorm (dat.rhoSeq g x • deltaB p n ω x) ≤
          2 * S.r n ^ K.delta1 α * vecEuclideanNorm (deltaB p n ω x) := by
    intro g hg D hD
    obtain ⟨⟨Dρ, Dh, hρw, hhw⟩, hsk, hFg, -⟩ := hinv g hg.le
    obtain ⟨-, hQ1, hPH⟩ := X.premises hg S₀ hFg (hcont g hg.le).1 (hcont g hg.le).2 hsk hρw hhw
    obtain ⟨hex, -, -⟩ := hdat.2.2.2.2.2.2.2 g hg
    obtain ⟨u, Du, hdir, hpo⟩ := hex D hD
    have hDh : D ∈ holes p st.labels := passSet_subset_holes g hD
    obtain ⟨hDo, -, hR, -⟩ := hG.hole D hDh
    obtain ⟨hvm, hVfin, hκ, -⟩ := nlx_smallness hd X.geom X.space X.rho_pos hD (hcont g hg.le).1
      hQ1 p.E.one_le_cDepth X.num X.num_lt
    refine ⟨?_, ?_, hVfin, ?_⟩
    · have h7 := (hClall g hg D hD u Du hdir hpo)
      obtain ⟨Dw, DP, -, -, -, -, -, -, h7, -⟩ := h7
      filter_upwards [h7] with y hy hyn
      rcases hy with hy | hy
      · exact absurd hy.1 hyn
      · exact hy
    · exact hE Lam hLam hLamη kit hkit n st.labels hH D hDh ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh
        (hPH D hD C₂ hC₂) (fun x => dat.rhoSeq g x • deltaB p n ω x) hvm hκ u Du hdir (dat.nl g D) hpo
    · rw [ae_restrict_iff' hDo.measurableSet]
      filter_upwards [hQ1] with x hx hxD
      obtain ⟨h1, h2⟩ := hx
      have hn0 := X.rho_pos x
      have hsel := (hD.1.1.2.2.2 x hxD).2
      rw [vecEuclideanNorm_smul, abs_of_nonneg (by linarith only [h1, hn0])]
      have := vecEuclideanNorm_nonneg (deltaB p n ω x)
      exact mul_le_mul_of_nonneg_right (by linarith only [h2, hsel]) this
  refine ⟨hG, hrad, h2, hr, hW0, S₀, hFall, hlinCl, ⟨⟨Dρ0, hρ0.1⟩, fun i j => ⟨Dh0 i j, (hDh0 i j).1⟩⟩,
    hClall, fun g hg D hD => (key g hg D hD).1, fun g hg D hD => (key g hg D hD).2.1,
    fun g hg D hD => (key g hg D hD).2.2.1, fun g hg D hD => (key g hg D hD).2.2.2⟩

end IsotropicDrift.Construction

end
