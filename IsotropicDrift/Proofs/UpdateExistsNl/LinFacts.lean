/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExistsNl.Flat
public import IsotropicDrift.Proofs.UpdateNonlinear.NlW1
public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Proofs.UpdateLinReg.Core
import IsotropicDrift.Proofs.UpdateLinReg.PBoundNoCont
import IsotropicDrift.Proofs.UpdateTrialClose.Premises
import IsotropicDrift.Proofs.UpdateTrialClose.Linear
import IsotropicDrift.Proofs.UpdateNonlinear.Main
import IsotropicDrift.Proofs.UpdateNonlinear.LinSkew
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Excess.OpNormFacts

/-!
# The bounds and the regularity of the linear pair for a datum of the linear block

`e.upd.linbd` (Section 11), the `W^{1,2d}_loc` regularity of the linear pair (Section 11) and the
skewness of `h_lin`, for a datum satisfying `IsUpdateData` at the flattened realization (that is, by
`nlx_flat_isUpdateData`, for any datum satisfying the linear block at `ω`). The library lemmas are
applied at the flattened realization and read back at `ω`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- A bound for the operator norm gives `OpNormLe`. -/
private theorem nlx_opNormLe_of_le {M : Mat d} {c : ℝ} (h : matOpNorm M ≤ c) : OpNormLe M c :=
  fun ξ => (opNormLe_matOpNorm M ξ).trans
    (mul_le_mul_of_nonneg_right h (vecEuclideanNorm_nonneg ξ))

/-- The bounds on the linear pair of a datum: `e.upd.linbd`, the regularity and the skewness. -/
@[expose] def NlxLinFacts (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) : Prop :=
  ((∀ᵐ x ∂(volume : Measure (Vec d)),
      |chiLin p dat n σ Pm st ω x - 1| ≤ 1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)) ∧
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ holeUnion p st ∩ dilatedSet p n st.labels 2 →
        OpNormLe (hLin p kit dat n σ Pm st ω x - chiLin p dat n σ Pm st ω x • st.fields.h x)
          (1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n))) ∧
  ((∃ Dρ : Vec d → Vec d, NlW1 (rhoLin p dat n σ Pm st ω) Dρ) ∧
    ∀ i j : Fin d, ∃ Dh : Vec d → Vec d,
      NlW1 (fun x => hLin p kit dat n σ Pm st ω x i j) Dh) ∧
  ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew (hLin p kit dat n σ Pm st ω x)

/-- **The facts about the linear pair**, for data of the linear block (Section 11). -/
theorem nlx_lin_facts (hd : 3 ≤ d) (κ : KitConstants d) :
    BAt d fun K E α S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
          (ω : Realization d),
          let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
          IsAdmissibleHierarchy S n st.labels → InRealizationSpace Lam ω →
          |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm → st.fields.IsRepresentative →
          (∀ x, 0 < st.fields.rho x) → (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
          (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
            vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
              (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
                vecEuclideanNorm ξ) →
          IsUpdateData p kit dat n σ Pm st (nlxFlat p n ω) →
          NlxLinFacts p kit dat n σ Pm st ω := by
  obtain ⟨C₁, -, hprem⟩ := trialClose_update_premises hd κ
  obtain ⟨C₂, -, hjj⟩ := linreg_P_jj_bounds hd κ
  obtain ⟨C₃, -, hchi⟩ := trialClose_linear_chi_bound hd κ
  obtain ⟨Ca, hCa, hpa⟩ := BAt.patchA_used hd κ
  have h1 : BAt d _ := hprem
  have h2 : BAt d _ := hjj
  have h3 : BAt d _ := hchi
  have h4 := BAt.of_hierarchy (linreg_core hd)
  have hgeo := BAt.of_hierarchy (updateBoundsA_holes_countable hd)
  have hG := BAt.of_hierarchy (updRes_geometry hd)
  have heta := (BAt.eta (d := d)).and BAt.alpha
  refine BAt.mono ((((((h1.and h2).and h3).and h4).and hpa).and (hgeo.and hG)).and heta) ?_
  intro K E α S η ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hpa⟩, hgeo, hG⟩, ⟨heta, _⟩⟩ Lam hLam hLamη kit hkit
    dat n σ Pm st ω p hH hω hσ hm hrep hρ hskew hH3 hdat
  have hω' : InRealizationSpace Lam (nlxFlat p n ω) := nlxFlat_mem hω
  have hΛ : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [heta.2])
  have hp := h1 Lam hLam hLamη kit hkit dat n σ Pm st (nlxFlat p n ω) hH hω' hσ hm hrep hρ
    hskew hH3 hdat
  have hc := h3 Lam hLam hLamη kit hkit dat n σ Pm st (nlxFlat p n ω) hH hω' hσ hm hrep hρ
    hskew hH3 hdat
  obtain ⟨-, hjj'⟩ := h2 Lam hLam hLamη kit hkit dat n σ Pm st (nlxFlat p n ω) hp.2.1 hH hω' hσ
    hm hrep hρ hskew hH3 hp.2.2.2.1 hdat
  have hreg := h4 κ E η Lam kit dat n σ Pm st (nlxFlat p n ω) hp.1 hp.2.1 hp.2.2.1 hH hdat
    hp.2.2.2.1 hrep hp.2.2.2.2
  -- the skewness of the linear corrections
  have hPH : ∀ D ∈ selectedHoles p n Pm st (nlxFlat p n ω), ∃ (Dρ : Vec d → Vec d)
      (Dh : Fin d → Fin d → Vec d → Vec d), PatchHyp p Ca n st.labels 0 D (nlxFlat p n ω).a
        st.fields.rho Dρ st.fields.h Dh := by
    intro D hD
    obtain ⟨hDo, -, hR, -⟩ := (hG E η Lam n st hH).hole D hD.1
    exact ⟨_, _, patchHyp_of_state hd hCa hω' hLam hΛ hrep hρ hskew hH3 hDo hR
      (fun x hx => (hD.2.2.2 x hx).1)⟩
  obtain ⟨-, hlinSkew⟩ := linClauses_of_used (hpa Lam hLam hLamη kit hkit) hH hdat hPH
  have hsk := hLin_skew_ae (kit := kit) (σ := σ) (Pm := Pm) (ω := nlxFlat p n ω) (p := p)
    (hgeo n _ hH) hskew hlinSkew
  have echi := nlx_flat_chiLin (p := p) (dat := dat) (n := n) (σ := σ) (Pm := Pm) (st := st)
    (ω := ω)
  have eh := nlx_flat_hLin (p := p) (kit := kit) (dat := dat) (n := n) (σ := σ) (Pm := Pm)
    (st := st) (ω := ω)
  have erho := nlx_flat_rhoLin (p := p) (dat := dat) (n := n) (σ := σ) (Pm := Pm) (st := st)
    (ω := ω)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [echi] at hc
    exact hc
  · filter_upwards [hjj'] with x hx hxn
    have hsub : hLin p kit dat n σ Pm st (nlxFlat p n ω) x -
        chiLin p dat n σ Pm st (nlxFlat p n ω) x • st.fields.h x =
        ∑ ν ∈ Finset.range (nSub d), (jjNu p kit dat n σ Pm st (nlxFlat p n ω) ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm st (nlxFlat p n ω), (dat.lin ν D).P x) := by
      unfold hLin
      rw [add_sub_cancel_left]
    rw [← echi, ← eh, hsub]
    refine nlx_opNormLe_of_le (hx ?_)
    simp only [mem_iUnion, not_exists]
    intro D hD hmem
    exact hxn ⟨mem_iUnion₂.mpr ⟨D, hD.1, hmem.1⟩, hmem.2⟩
  · rw [erho, eh] at hreg
    exact hreg
  · rwa [eh] at hsk

end IsotropicDrift.Construction

end
