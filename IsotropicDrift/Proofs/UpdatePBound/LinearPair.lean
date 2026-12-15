/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdatePBound.LinearP
public import IsotropicDrift.Proofs.UpdateBounds.LinearChi
import IsotropicDrift.Proofs.PatchAFinal.Statement

/-!
# `p.update`, Step 2: the linear pair, `e.upd.linbd` (Section 11)

* `linear_P_bound`: `|P_{ν,D}| ≤ r^{-0.9τ} M` off `D ∩ 𝒲_2` (Section 11);
* `linear_pair_bounds`: `‖χ_lin - 1‖_{L^∞} ≤ ¼ Λ_n M` and `|𝕛_lin| ≤ ¼ Λ_n M` off
  `⋃_D (D ∩ 𝒲_2)` (`e.upd.linbd`, Section 11), with `Λ_n = C_d^{n+1}` and `l.patch`(a) the library
  `patch_a`.

Two `ForParamsK` statements which do not depend on the floor constant `C` combine to one.
-/

public section

open MeasureTheory Set Filter PDE
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem forParamsK_mono
    {Ψ Ψ' : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    (h : ∀ κ C p kit, Ψ κ C p kit → Ψ' κ C p kit) (H : ForParamsK Ψ) : ForParamsK Ψ' := by
  intro κ
  obtain ⟨C, hC1, hP⟩ := H κ
  refine ⟨C, hC1, ?_⟩
  unfold EventuallyDim EventuallyScales at hP ⊢
  filter_upwards [hP] with γA hP
  filter_upwards [hP] with cEff hP
  filter_upwards [hP] with rSep hP
  filter_upwards [hP] with cShell hP
  filter_upwards [hP] with cB hP
  filter_upwards [hP] with cCap hP
  filter_upwards [hP] with cDep hP
  filter_upwards [hP] with c0 hP
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [hP K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd] with m hm
  filter_upwards [hm] with η hη
  intro S hS Lam h1 h2 kit hkit
  exact h _ _ _ _ (hη S hS Lam h1 h2 kit hkit)

/-- Two `ForParamsK` statements which do not depend on the floor constant combine. -/
theorem forParamsK_and_indep
    {Ψ₁ Ψ₂ : KitConstants d → ConstructionParams d → Kit d → Prop}
    (H₁ : ForParamsK fun κ _ p kit => Ψ₁ κ p kit)
    (H₂ : ForParamsK fun κ _ p kit => Ψ₂ κ p kit) :
    ForParamsK fun κ _ p kit => Ψ₁ κ p kit ∧ Ψ₂ κ p kit := by
  intro κ
  obtain ⟨C₁, hC₁, hP₁⟩ := H₁ κ
  obtain ⟨C₂, hC₂, hP₂⟩ := H₂ κ
  refine ⟨C₁, hC₁, ?_⟩
  unfold EventuallyDim EventuallyScales at hP₁ hP₂ ⊢
  filter_upwards [hP₁, hP₂] with γA hP₁ hP₂
  filter_upwards [hP₁, hP₂] with cEff hP₁ hP₂
  filter_upwards [hP₁, hP₂] with rSep hP₁ hP₂
  filter_upwards [hP₁, hP₂] with cShell hP₁ hP₂
  filter_upwards [hP₁, hP₂] with cB hP₁ hP₂
  filter_upwards [hP₁, hP₂] with cCap hP₁ hP₂
  filter_upwards [hP₁, hP₂] with cDep hP₁ hP₂
  filter_upwards [hP₁, hP₂] with c0 hP₁ hP₂
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [hP₁ K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd,
    hP₂ K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd] with m hm₁ hm₂
  filter_upwards [hm₁, hm₂] with η hη₁ hη₂
  intro S hS Lam h1 h2 kit hkit
  exact ⟨hη₁ S hS Lam h1 h2 kit hkit, hη₂ S hS Lam h1 h2 kit hkit⟩

/-- **`p.update`, Step 2, `Linear corrections`, `e.upd.linbd`** (Section 11): for the selected holes
of one run of `d.update`, with `M = L^{1/n_sub} ε_n L^{-5/4}` and `Λ_n = C_d^{n+1}`:
`‖χ_lin - 1‖_{L^∞} ≤ ¼ Λ_n M` and `|𝕛_lin| ≤ ¼ Λ_n M` off `⋃_D (D ∩ 𝒲_2)`, where
`𝕛_lin = Σ_ν (𝕛_ν + Σ_D P_{ν,D})`; and `|P_{ν,D}| ≤ r^{-0.9τ} M` off `D ∩ 𝒲_2`. The
standing hypotheses are those of `linear_w_bound` and the measurability of the mask `𝒫_n^-`. -/
theorem linear_pair_bounds (hd : 3 ≤ d) :
    ForParamsK fun κ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      κ.Standing p → IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ, ContinuousOn (dat.phi ν' z)
        (eBall (latticePoint z) (6 * substepScale p n (ν' + 1)))) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν' + 1)))
          (trialQ p dat n σ Pm st ω ν' z)) →
      IsUpdateData p kit dat n σ Pm st ω →
      (∀ᵐ x ∂(volume : Measure (Vec d)), |chiLin p dat n σ Pm st ω x - 1| ≤
        (1 / 4) * (p.E.cDepth ^ (n + 1) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
          p.S.bigL n ^ (-(5 / 4 : ℝ))))) ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ ⋃ D ∈ selectedHoles p n Pm st ω,
          (D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2)) →
        matOpNorm (∑ ν ∈ Finset.range (nSub d), (jjNu p kit dat n σ Pm st ω ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x)) ≤
          (1 / 4) * (p.E.cDepth ^ (n + 1) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
            p.S.bigL n ^ (-(5 / 4 : ℝ))))) ∧
      (∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2) →
          matNorm ((dat.lin ν D).P x) ≤
            p.S.r n ^ (-(0.9 * p.K.tau p.α)) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
              p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  have hchi := linear_chi_bound hd (patch_a hd)
  have hPJ := linear_P_jj_bounds hd
  refine forParamsK_mono ?_ (forParamsK_and_indep hchi hPJ)
  intro κ C p kit ⟨h1, h2⟩ dat n σ Pm st ω hSt hH hω hσ hPm hrep hρ hskew hH3 hcont hq hdat
  obtain ⟨hP, hjj⟩ := h2 dat n σ Pm st ω hSt hH hω hσ hPm hrep hρ hskew hH3 hcont hq hdat
  exact ⟨h1 dat n σ Pm st ω hSt hH hω hσ hrep hρ hskew hH3 hcont hq hdat, hjj, hP⟩

/-- **`p.update`, Step 2, `Linear corrections`: the bound of `P`** (Section 11), item (3):
`|P_{ν,D}| ≤ r^{-0.9τ} M` off `D ∩ 𝒲_2` (and `P_{ν,D} = 0` off `B_{1.65 R}(x_D)`), for the selected
holes. The hypotheses are those of `linear_pair_bounds`. -/
theorem linear_P_bound (hd : 3 ≤ d) :
    ForParamsK fun κ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      κ.Standing p → IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ, ContinuousOn (dat.phi ν' z)
        (eBall (latticePoint z) (6 * substepScale p n (ν' + 1)))) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν' + 1)))
          (trialQ p dat n σ Pm st ω ν' z)) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2) →
          matNorm ((dat.lin ν D).P x) ≤
            p.S.r n ^ (-(0.9 * p.K.tau p.α)) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
              p.S.bigL n ^ (-(5 / 4 : ℝ))) :=
  forParamsK_mono (fun _ _ _ _ h dat n σ Pm st ω hSt hH hω hσ hPm hrep hρ hskew hH3 hcont hq
    hdat => (h dat n σ Pm st ω hSt hH hω hσ hPm hrep hρ hskew hH3 hcont hq hdat).2.2)
    (linear_pair_bounds hd)

end IsotropicDrift.Construction

end
