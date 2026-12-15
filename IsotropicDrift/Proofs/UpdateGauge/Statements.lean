/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.Final
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import IsotropicDrift.Proofs.UpdateSteps.ResidualBookkeeping

/-!
# `p.update`, Step 1, second half: the printed statements (Section 11)

* `update_residual_invariant`: the invariant of Section 11 after every generation;
* `update_residual_final`: the identity `e.upd.final` (Section 11) on `E'`.

For the hypotheses see the module docstring of `UpdateGauge/Final.lean`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- **The invariant of the nonlinear step** (Section 11). After `g ≤ n - 8` generations the
current pair `(ρ_g, h_g)` has weak gradients, and its residual `e` for `b_{m_{n+1}}` satisfies
`e = 0` a.e. on every selected hole already treated (a passing hole of root generation
`> n - g`) and `e = ρ_g Δb_n` a.e. on every other selected hole. -/
theorem update_residual_invariant (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      st.fields.IsRepresentative → LinPatchClauses p kit dat n σ Pm st ω →
      (∀ g, g < n - 8 → ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D) →
      UpdResLinReg p kit dat n σ Pm st ω →
      ∀ g, g ≤ n - 8 → ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        (HasWeakGradientOn univ (dat.rhoSeq g) Dρ ∧
          ∀ k, LocallyIntegrable (fun x => Dρ x k) volume) ∧
        (∀ i j, HasWeakGradientOn univ (fun x => dat.hSeq g x i j) (Dh i j) ∧
          ∀ k, LocallyIntegrable (fun x => Dh i j x k) volume) ∧
        (∀ D ∈ selectedHoles p n Pm st ω, IsPassingHole p n Pm st ω D →
          n - g < holeGen p st.labels D → ∀ᵐ x ∂volume.restrict D.carrier,
            gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq g) Dρ Dh x = 0) ∧
        (∀ D ∈ selectedHoles p n Pm st ω,
          ¬ (IsPassingHole p n Pm st ω D ∧ n - g < holeGen p st.labels D) →
          ∀ᵐ x ∂volume.restrict D.carrier,
            gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq g) Dρ Dh x =
              dat.rhoSeq g x • deltaB p n ω x) := by
  apply ForHierarchyScales.mono (update_residual_core hd)
  intro K α T hcore κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq hrep hlin hnl hreg g hg
  obtain ⟨_, _, _, _, hall⟩ := hcore κ E η Λ kit dat n σ Pm st ω hKit hstand hΦ hH hdat hq hrep
    hlin hnl hreg
  obtain ⟨Dρ, Dh, h⟩ := hall g hg
  exact ⟨Dρ, Dh, ⟨h.bdd_rho.1.weak, fun k => h.bdd_rho.1.locallyIntegrable_grad k⟩,
    fun i j => ⟨(h.bdd_h i j).1.weak, fun k => (h.bdd_h i j).1.locallyIntegrable_grad k⟩,
    fun D hD hp hlt => h.treated D hD ⟨hp, hlt⟩, fun D hD hn => h.untreated D hD hn⟩

/-- **`e.upd.final`** (Section 11): off the mask and the holes,
`e'_{n+1} = 𝔥_tot e_lin + Σ_D 𝔥_{>D} 𝓔(u_D ρ_D Δb_n)` a.e., where `e'_{n+1}` is the residual of
the last pair `(ρ_{n-8}, h_{n-8})` of the generation loop and `e_lin` that of the linear pair,
both for `b_{m_{n+1}}`; `𝔥_tot = ∏_g ∏_{D ∈ PG_g} (1 + w_{g,D})` is the product of all
multipliers (`nlChi`), `𝔥_{>D}` (`D` of generation step `g`) the product over the later
generation steps `g' > g`, and `(dat.nl g D).E` is `𝓔(u_D ρ_D Δb_n)`. -/
theorem update_residual_final (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      st.fields.IsRepresentative → LinPatchClauses p kit dat n σ Pm st ω →
      (∀ g, g < n - 8 → ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D) →
      UpdResLinReg p kit dat n σ Pm st ω →
      ∀ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (rhoLin p dat n σ Pm st ω) Dρ →
        (∀ k, LocallyIntegrable (fun x => Dρ x k) volume) →
        (∀ i j, HasWeakGradientOn univ (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dh i j x k) volume) →
      ∀ (Dρ' : Vec d → Vec d) (Dh' : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (dat.rhoSeq (n - 8)) Dρ' →
        (∀ k, LocallyIntegrable (fun x => Dρ' x k) volume) →
        (∀ i j, HasWeakGradientOn univ (fun x => dat.hSeq (n - 8) x i j) (Dh' i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dh' i j x k) volume) →
        ∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
          gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq (n - 8)) Dρ' Dh' x =
            (∏ g ∈ Finset.range (n - 8), nlChi (nlPG p n Pm st ω g) (dat.nl g) x) •
                gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x +
              ∑ g ∈ Finset.range (n - 8),
                (∏ g' ∈ (Finset.range (n - 8)).filter (g < ·),
                    nlChi (nlPG p n Pm st ω g') (dat.nl g') x) •
                  ∑ᶠ D ∈ nlPG p n Pm st ω g, (dat.nl g D).E x := by
  apply ForHierarchyScales.mono (update_residual_core hd)
  intro K α T hcore κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq hrep hlin hnl hreg Dρ Dh hwρ hlρ hwh hlh Dρ' Dh' hwρ' hlρ'
    hwh' hlh'
  obtain ⟨Dρ₀, Dh₀, hρ₀, hh₀, hall⟩ := hcore κ E η Λ kit dat n σ Pm st ω hKit hstand hΦ hH hdat
    hq hrep hlin hnl hreg
  obtain ⟨DρN, DhN, hN⟩ := hall (n - 8) le_rfl
  have e₁ : Dρ =ᵐ[volume] Dρ₀ :=
    updRes_grad_ae_eq hwρ hρ₀.1.weak hlρ fun k => hρ₀.1.locallyIntegrable_grad k
  have e₂ : ∀ i j, Dh i j =ᵐ[volume] Dh₀ i j := fun i j =>
    updRes_grad_ae_eq (hwh i j) (hh₀ i j).1.weak (hlh i j)
      fun k => (hh₀ i j).1.locallyIntegrable_grad k
  have e₃ : Dρ' =ᵐ[volume] DρN :=
    updRes_grad_ae_eq hwρ' hN.bdd_rho.1.weak hlρ' fun k => hN.bdd_rho.1.locallyIntegrable_grad k
  have e₄ : ∀ i j, Dh' i j =ᵐ[volume] DhN i j := fun i j =>
    updRes_grad_ae_eq (hwh' i j) (hN.bdd_h i j).1.weak (hlh' i j)
      fun k => (hN.bdd_h i j).1.locallyIntegrable_grad k
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have h1 := gaugedDrift_congr_grad_ae (a := ω.a) (b := ω.b (p.S.m (n + 1)))
    (ρ := rhoLin p dat n σ Pm st ω) e₁ e₂
  have h2 := gaugedDrift_congr_grad_ae (a := ω.a) (b := ω.b (p.S.m (n + 1)))
    (ρ := dat.rhoSeq (n - 8)) e₃ e₄
  filter_upwards [h1, h2, hN.offHoles] with x hx1 hx2 hx3 hxE
  rw [hx2, hx3 hxE, hx1]
  exact update_residual_affine_iteration (n - 8)
    (fun k => nlChi (nlPG ⟨K, E, α, T, η, Λ⟩ n Pm st ω k) (dat.nl k) x)
    (nlAffine (fun k => nlChi (nlPG ⟨K, E, α, T, η, Λ⟩ n Pm st ω k) (dat.nl k) x)
      (fun k => ∑ᶠ D ∈ nlPG ⟨K, E, α, T, η, Λ⟩ n Pm st ω k, (dat.nl k D).E x)
      (gaugedDrift ω.a (ω.b ((⟨K, E, α, T, η, Λ⟩ : ConstructionParams d).S.m (n + 1)))
        (rhoLin ⟨K, E, α, T, η, Λ⟩ dat n σ Pm st ω) Dρ₀ Dh₀ x))
    (fun k => ∑ᶠ D ∈ nlPG ⟨K, E, α, T, η, Λ⟩ n Pm st ω k, (dat.nl k D).E x) (fun k _ => rfl)

end IsotropicDrift.Construction

end
