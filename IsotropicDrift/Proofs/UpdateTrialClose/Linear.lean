/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.PatchAFinal.Statement
import IsotropicDrift.Proofs.UpdateBounds.ChiCore
import IsotropicDrift.Proofs.UpdateBounds.LinearBounds
import IsotropicDrift.Proofs.UpdateBounds.LinearChi
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateTrialClose.Currents
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix

/-!
# `p.update`, Step 2: the bounds for the linear corrections and for `χ_lin`

Section 11. The results `linear_w_bound` and `linear_chi_bound` of
`UpdateBounds`, with `l.patch`(a) supplied by the library theorem `patch_a`; the standing
assumptions of Section 8 hold at large scales, and the continuity of the stored trial values is
no longer a premise.

* `trialClose_linear_w_bound_of_trialQ`, `trialClose_linear_chi_bound_of_trialQ`: the premise
  that the trial currents are in `L^{2d}(B_{4S}(z))` is kept;
* `trialClose_linear_w_bound`, `trialClose_linear_chi_bound`: for a measurable mask that
  premise follows from the data of the run.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`‖w_{ν,D}‖_∞ ≤ 3 C_cap M`** (Section 11) on a selected hole `D`, with
`M = L^{1/n_sub} ε_n L^{-5/4}`: `linear_w_bound` without `l.patch`(a), the standing assumptions
and the continuity of the trial values as premises. -/
theorem trialClose_linear_w_bound_of_trialQ (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ) (D : Hole d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν' + 1)))
          (trialQ p dat n σ Pm st ω ν' z)) →
      IsUpdateData p kit dat n σ Pm st ω → ν < nSub d → D ∈ selectedHoles p n Pm st ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), |(dat.lin ν D).w x| ≤
        3 * (p.E.cCap * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
          p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  refine forParamsK_of_and_threshold (Γ := ℝ → ℝ) (P := fun γ => ∀ a > 0, 0 ≤ γ a) (patch_a hd)
    (fun κ => (trialClose_current_skew_gradient_bounds hd κ).imp fun C₃ h => ⟨h.1,
      ForHierarchyScales.and h.2 (ForHierarchyScales.and (updRes_geometry hd)
        (ForHierarchyScales.and (Foundations.PatchCore.patch_standing hd κ)
        (ForHierarchyScales.and (Foundations.PatchCore.patch_out_w_sup hd) (vLin_bound hd))))⟩) ?_
  intro κ γ C K E α hγ hC hα hαd
  obtain ⟨M₀, hM₀⟩ := substep_absorb hd K hα
    (Real.sqrt 1.01 * E.cDepth * (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * γ E.cCap / E.cCap)
  refine ⟨M₀, fun S hS η Lam hηc0 hLam hLamη kit hkit hΨ₁ hΨ₂ => ?_⟩
  obtain ⟨hK3, hgeo, hstand, hwsup, hvlin⟩ := hΨ₂
  intro dat n σ Pm st ω ν D hH hω hσ hrep hρ hskew hH3 hq hdat hν hD
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hG : UpdResGeom p n st := hgeo E η Lam n st hH
  have hη : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [hηc0])
  set M := S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) with hMdef
  have hMnn : 0 ≤ M := by
    have hr (k : ℕ) : 0 < S.r k := by unfold ScaleParameters.r; positivity
    have hL : 0 < S.bigL n := div_pos (hr _) (hr _)
    have he : 0 < S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
  -- the bound for `𝐠_ν`
  have hgb := (hK3 E η Lam kit dat n σ Pm st ω ⟨ν, hν⟩ hkit.2.2.2.2.2.2.2.1 hkit.1
    (hstand E η Lam) hH hLam hη hω hσ hρ hH3 hdat (fun z => hq ν hν z)).2.2
  refine linear_w_core hd hC hMnn (hγ _ p.E.cCap_pos) hω hLam hη hrep hρ hskew hH3 hdat hν hD
    hG ?_ ?_ (hvlin E η Lam dat n σ Pm st ω ν hH D hD.1) ?_ ?_
  · intro D' hD' hPH F v Dv ξ hPD out hout
    obtain ⟨-, hrest⟩ := hΨ₁ n st.labels hH D' 0 hD' (Or.inl rfl) ω.a st.fields.rho
      st.fields.drho st.fields.h st.fields.dh hPH
    obtain ⟨-, hmain⟩ := hrest F v Dv ξ hPD
    obtain ⟨-, dF, DdF, Dw, P₀, DP, hsol, -, -, -, -, -, -, -, -, -, -, -, -, -, hbound, -⟩ :=
      hmain out hout
    exact ⟨dF, DdF, hsol, (le_self_add.trans le_self_add).trans hbound⟩
  · intro tr c F v Dv ξ out hout
    obtain ⟨dF, DdF, h1, h2, -⟩ :=
      hwsup E η Lam n st.labels hH D hD.1 kit tr c F v Dv ξ out hout
    exact ⟨dF, DdF, h1, h2⟩
  · filter_upwards [hgb] with x hx
    exact hx
  · exact hM₀ S hS E η Lam n ν

/-- **`‖w_{ν,D}‖_∞ ≤ 3 C_cap M`** (Section 11) for a run of `d.update` with a measurable mask on
a stage satisfying `𝒮(n)`(H3). -/
theorem trialClose_linear_w_bound (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ) (D : Hole d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω → ν < nSub d → D ∈ selectedHoles p n Pm st ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), |(dat.lin ν D).w x| ≤
        3 * (p.E.cCap * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
          p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_linear_w_bound_of_trialQ hd)
    (Ψ₂ := fun _ _ _ _ => True)
    (fun _ => ForHierarchyScales.mono (updRes_geometry hd) fun _ _ _ _ => trivial) ?_
  intro κ C K E α S η Lam kit _ hΛ1 _ _ h _ dat n σ Pm st ω ν D hH hω hσ hPm hrep hρ hskew hH3
    hdat hν hD
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
  exact h dat n σ Pm st ω ν D hH hω hσ hrep hρ hskew hH3
    (trialClose_trialQ_vecMemLp (p := ⟨K, E, α, S, η, Lam⟩) hω hΛ1 hσpos hPm hrep hρ hskew
      hdat) hdat hν hD

/-- **`‖χ_lin - 1‖_∞ ≤ ¼ Λ_n M`** (Section 11), `Λ_n = C_d^{n+1}`: `linear_chi_bound` without
`l.patch`(a), the standing assumptions and the continuity of the trial values as premises. -/
theorem trialClose_linear_chi_bound_of_trialQ (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν' + 1)))
          (trialQ p dat n σ Pm st ω ν' z)) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), |chiLin p dat n σ Pm st ω x - 1| ≤
        (1 / 4) * (p.E.cDepth ^ (n + 1) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
          p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  refine trialClose_forParamsK_of_hierarchy_depth
    (fun cCap => max 16 (16 * (nSub d : ℝ) * cCap))
    (trialClose_linear_w_bound_of_trialQ hd)
    (fun _ => ForHierarchyScales.and (updRes_geometry hd)
      (ForHierarchyScales.and (Foundations.PatchCore.patch_out_w_sup hd)
      (ForHierarchyScales.and (psiNu_bound hd)
      (ForHierarchyScales.and (same_generation_balls_disjoint hd) (holeRootGen_le hd))))) ?_
  intro κ _ K E α S η Lam kit hdepth _ hw ⟨hgeo, hwsup, hpsi, hdis, hgenle⟩ dat n σ Pm st ω hH
    hω hσ hrep hρ hskew hH3 hq hdat
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hG : UpdResGeom p n st := hgeo E η Lam n st hH
  set M := S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) with hMdef
  have hMnn : 0 ≤ M := by
    have hr (k : ℕ) : 0 < S.r k := by unfold ScaleParameters.r; positivity
    have hL : 0 < S.bigL n := div_pos (hr _) (hr _)
    have he : 0 < S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
  have hcap0 : 0 ≤ E.cCap * M := mul_nonneg E.cCap_pos.le hMnn
  -- the support of `w_{ν,D}`
  have hsupp : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
      ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ eBall D.rootCenter (1.41 * D.rootRadius) → (dat.lin ν D).w x = 0 := by
    intro ν hν D hD
    have hlin := (hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD
    obtain ⟨-, -, -, -, hs⟩ := hwsup E η Lam n st.labels hH D hD.1 kit 0 _ _ _ _ _ _ hlin
    exact hs
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable hG).mono fun D hD => hD.1
  have hbound := chiLin_sub_one_le (Aψ := E.cCap * M) (Aw := 3 * (E.cCap * M))
    (by linarith only [hcap0]) hcount
    (fun D hD D' hD' hne hg => hdis n st.labels hH D hD.1 D' hD'.1 hne hg)
    (fun D hD => hgenle n st.labels hH D hD.1)
    (fun ν _ => hpsi E η Lam dat n σ Pm st ω ν hH)
    (fun ν hν D hD => hw dat n σ Pm st ω ν D hH hω hσ hrep hρ hskew hH3 hq hdat hν hD) hsupp
  filter_upwards [hbound] with x hx
  refine hx.trans ?_
  have hc16 : (16 : ℝ) ≤ E.cDepth := (le_max_left _ _).trans hdepth
  have hc2 : 16 * (nSub d : ℝ) * E.cCap ≤ E.cDepth := (le_max_right _ _).trans hdepth
  have hpow : (16 : ℝ) ^ n ≤ E.cDepth ^ n := pow_le_pow_left₀ (by norm_num) hc16 n
  have h3 := three_n_add_four_le n
  have hnS : (0 : ℝ) ≤ nSub d := Nat.cast_nonneg _
  have hcc : 0 < E.cCap := E.cCap_pos
  have e1 : (nSub d : ℝ) * (E.cCap * M + ((n : ℝ) + 1) * (3 * (E.cCap * M))) =
      ((nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)) * M := by ring
  rw [e1]
  have e2 : ((nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)) ≤
      (1 / 4) * E.cDepth ^ (n + 1) := by
    calc (nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)
        ≤ (nSub d : ℝ) * E.cCap * (4 * 16 ^ n) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (1 / 4) * ((16 * (nSub d : ℝ) * E.cCap) * 16 ^ n) := by ring
      _ ≤ (1 / 4) * (E.cDepth * E.cDepth ^ n) := by
          gcongr
      _ = (1 / 4) * E.cDepth ^ (n + 1) := by rw [pow_succ]; ring
  calc ((nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)) * M
      ≤ ((1 / 4) * E.cDepth ^ (n + 1)) * M := mul_le_mul_of_nonneg_right e2 hMnn
    _ = _ := by ring

/-- **`‖χ_lin - 1‖_∞ ≤ ¼ Λ_n M`** (Section 11) for a run of `d.update` with a measurable mask on
a stage satisfying `𝒮(n)`(H3). -/
theorem trialClose_linear_chi_bound (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), |chiLin p dat n σ Pm st ω x - 1| ≤
        (1 / 4) * (p.E.cDepth ^ (n + 1) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
          p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  refine trialClose_forParamsK_of_hierarchy (trialClose_linear_chi_bound_of_trialQ hd)
    (Ψ₂ := fun _ _ _ _ => True)
    (fun _ => ForHierarchyScales.mono (updRes_geometry hd) fun _ _ _ _ => trivial) ?_
  intro κ C K E α S η Lam kit _ hΛ1 _ _ h _ dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
  exact h dat n σ Pm st ω hH hω hσ hrep hρ hskew hH3
    (trialClose_trialQ_vecMemLp (p := ⟨K, E, α, S, η, Lam⟩) hω hΛ1 hσpos hPm hrep hρ hskew
      hdat) hdat

end IsotropicDrift.Construction

end
