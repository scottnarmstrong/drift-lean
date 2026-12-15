/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTrialClose.Residual
public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
import IsotropicDrift.Proofs.UpdateGauge.ZeroOnPassing
import IsotropicDrift.Proofs.UpdateGauge.IterateAll
import IsotropicDrift.Proofs.UpdateGauge.Iterate
import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct

/-!
# `e.upd.final` and `e.upd.lin` for the output pair

`p.update`, Step 1 and Step 7 (Section 11). For a continuous representative `upd` a.e. equal to
the last pair of the generation loop, the residual `e'_{n+1}` of `upd` equals, a.e. on
`E' = ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)`,
`𝔥_tot (f_{n_sub} + (χ_lin - 1) e_n + χ_lin ρ_n Δb_n) + Σ_g 𝔥_{>g} Σ_D ℰ_{g,D}`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

theorem dec_identity (hd : 3 ≤ d) (κ : KitConstants d) :
    BAt d fun K E α S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        ∀ (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
          (dat : UpdateData d) (upd : FieldPair d),
          let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
          IsAdmissibleHierarchy S n st.labels → InRealizationSpace Lam ω →
          |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
          st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
          (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
          (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
            vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
              (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
                vecEuclideanNorm ξ) →
          IsUpdateData p kit dat n σ Pm st ω →
          (∀ g, g < n - 8 → ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D) →
          UpdResLinReg p kit dat n σ Pm st ω →
          upd.IsRepresentative → upd.rho =ᵐ[volume] dat.rhoSeq (n - 8) →
          upd.h =ᵐ[volume] dat.hSeq (n - 8) →
          ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ Pm ∪ holeUnion p st →
            gaugedDrift ω.a (ω.b (S.m (n + 1))) upd.rho upd.drho upd.dh x =
              (∏ g ∈ Finset.range (n - 8), nlChi (nlPG p n Pm st ω g) (dat.nl g) x) •
                  (dat.f (nSub d) x + (chiLin p dat n σ Pm st ω x - 1) • st.residual ω (S.m n) x +
                    (chiLin p dat n σ Pm st ω x * st.fields.rho x) • deltaB p n ω x) +
                ∑ g ∈ Finset.range (n - 8),
                  (∏ g' ∈ (Finset.range (n - 8)).filter (g < ·),
                      nlChi (nlPG p n Pm st ω g') (dat.nl g') x) •
                    ∑ᶠ D ∈ nlPG p n Pm st ω g, (dat.nl g D).E x := by
  obtain ⟨C₁, -, hfin⟩ := trialClose_update_residual_final hd κ
  obtain ⟨C₂, -, hlg⟩ := trialClose_p_update_residual_linear_gradients hd κ
  obtain ⟨C₃, -, hlo⟩ := trialClose_p_update_residual_linear_offHoles hd κ
  have h1 : BAt d _ := hfin
  have h2 : BAt d _ := hlg
  have h3 : BAt d _ := hlo
  refine BAt.mono ((h1.and h2).and h3) ?_
  intro K E α S η ⟨⟨h1, h2⟩, h3⟩ Lam hLam hLamη kit hkit n σ Pm st ω dat upd p hH hω hσ hm hrep hρ
    hskew hH3 hdat hnl hreg hupd hrho hh
  obtain ⟨Dρ, Dh, ⟨hwρ, hlρ⟩, hwh⟩ := h2 Lam hLam hLamη kit hkit dat n σ Pm st ω hH hω hσ hm hrep hρ
    hskew hH3 hdat
  obtain ⟨hli1, hli2⟩ := hupd.locallyIntegrable_grad (by omega : 0 < d)
  have hw1 : HasWeakGradientOn univ (dat.rhoSeq (n - 8)) upd.drho := by
    refine SobolevAdapt.hasWeakGradientOn_congr_ae hupd.2.2.1 ?_ EventuallyEq.rfl
    rw [volumeOn, Measure.restrict_univ]
    exact hrho
  have hw2 (i j : Fin d) :
      HasWeakGradientOn univ (fun x => dat.hSeq (n - 8) x i j) (upd.dh i j) := by
    refine SobolevAdapt.hasWeakGradientOn_congr_ae (hupd.2.2.2.1 i j) ?_ EventuallyEq.rfl
    rw [volumeOn, Measure.restrict_univ]
    filter_upwards [hh] with x hx
    rw [hx]
  have hfinal := h1 Lam hLam hLamη kit hkit dat n σ Pm st ω hH hω hσ hm hrep hρ hskew hH3 hdat hnl
    hreg Dρ Dh hwρ hlρ (fun i j => (hwh i j).1) (fun i j k => (hwh i j).2 k) upd.drho upd.dh hw1
    hli1 hw2 hli2
  have hlin := h3 Lam hLam hLamη kit hkit dat n σ Pm st ω hH hω hσ hm hrep hρ hskew hH3 hdat Dρ Dh
    hwρ hlρ (fun i j => (hwh i j).1) (fun i j k => (hwh i j).2 k)
  have e1 := gaugedDrift_congr_ae (a := ω.a) (b := ω.b (S.m (n + 1))) (Dρ := upd.drho)
    (Dh := upd.dh) hrho
  filter_upwards [e1, hfinal, hlin] with x hx1 hx2 hx3 hxE
  rw [hx1, hx2 hxE, hx3 hxE]

end IsotropicDrift.Construction

end
