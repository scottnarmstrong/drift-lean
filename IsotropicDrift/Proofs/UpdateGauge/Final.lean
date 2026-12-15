/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.IterateAll
import IsotropicDrift.Proofs.UpdateGauge.BallsDisjoint
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `p.update`, Step 1, second half: the invariant and `e.upd.final` (Section 11)

* `update_residual_invariant` (Section 11): after `g ≤ n - 8` generations the residual of the
  current pair for `b_{m_{n+1}}` is `0` a.e. on the selected holes already treated and
  `ρ_g Δb_n` on the others;
* `update_residual_final` (Section 11): `e'_{n+1} = 𝔥_tot e_lin + Σ_D 𝔥_{>D} 𝓔(u_D ρ_D Δb_n)` a.e.
  on `E' = ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)`.

Hypotheses beyond those of the library first half (`p_update_residual_linear_*`): the clauses of
`l.patch`(a), (b) for each nonlinear correction (`NlPatchClauses`), and the `W^{1,2d}_loc`
regularity of the linear pair (Section 11; `UpdResLinReg`), which is used for the product rule
along the generations.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The clauses of `l.patch`(a) which Step 1 cites for the linear corrections (Section 11). -/
def LinPatchClauses (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) : Prop :=
  ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
    ∃ (Dw : Vec d → Vec d) (DP : Fin d → Fin d → Vec d → Vec d),
    MemLp (dat.lin ν D).w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) univ Dw ∧
    HasWeakGradientOn univ (dat.lin ν D).w Dw ∧
    IsW1pMat (2 * d : ℕ) univ (dat.lin ν D).P DP ∧
    (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) →
      (dat.lin ν D).w x = 0) ∧
    (∀ᵐ x ∂volume, matTVec (st.coeff ω x) (Dw x) - colDiv DP x =
      -(vecIndicator D.carrier (gNu p kit dat n σ Pm st ω ν) x) -
        xiLin p kit dat n σ Pm st ω ν D x + (dat.lin ν D).E x) ∧
    ∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
        ⋃ D' ∈ holes p st.labels, D'.carrier) ∨ (dat.lin ν D).E x = 0

/-- `W^{1,2d}_loc` regularity of the linear pair in the form used for the product rule:
locally bounded with locally square-integrable weak gradients (Section 11). -/
def UpdResLinReg (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) : Prop :=
  (∃ Dρ, UpdResBdd (rhoLin p dat n σ Pm st ω) Dρ) ∧
    ∀ i j, ∃ Dh, UpdResBdd (fun x => hLin p kit dat n σ Pm st ω x i j) Dh

/-- The core: for the linear pair with weak gradients `Dρ₀`, `Dh₀`, the invariant holds after
every generation `g ≤ n - 8`, with the residual `e_lin` of the linear pair. -/
theorem update_residual_core (hd : 3 ≤ d) :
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
      ∃ (Dρ₀ : Vec d → Vec d) (Dh₀ : Fin d → Fin d → Vec d → Vec d),
        UpdResBdd (rhoLin p dat n σ Pm st ω) Dρ₀ ∧
        (∀ i j, UpdResBdd (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh₀ i j)) ∧
        ∀ g, g ≤ n - 8 → ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
          NlInv p kit dat n Pm st ω g Dρ Dh
            (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ₀ Dh₀) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (updRes_geometry hd)
    (ForHierarchyScales.and (update_hole_balls_disjoint hd)
      (ForHierarchyScales.and (update_hole_gen_bounds hd)
        (p_update_residual_linear_onHole hd))))
  intro K α T ⟨hgeo, hdis, hgb, hlin⟩ κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq hrep hpatch hcl hreg
  have hG := hgeo E η Λ n st hH
  obtain ⟨⟨Dρ₀, hρ₀⟩, hh₀⟩ := hreg
  choose Dh₀ hh₀ using hh₀
  have hon := hlin κ E η Λ kit dat n σ Pm st ω hKit hstand hΦ hH hdat hq hrep hpatch Dρ₀ Dh₀
    hρ₀.1.weak (fun k => hρ₀.1.locallyIntegrable_grad k) (fun i j => (hh₀ i j).1.weak)
    (fun i j k => (hh₀ i j).1.locallyIntegrable_grad k)
  have hgen : ∀ D ∈ holes ⟨K, E, α, T, η, Λ⟩ st.labels,
      holeGen ⟨K, E, α, T, η, Λ⟩ st.labels D ≤ n :=
    fun D hD => (hgb E η Λ n st.labels hH D hD).2
  have hdisj : ∀ g, ∀ D ∈ nlPG ⟨K, E, α, T, η, Λ⟩ n Pm st ω g,
      ∀ D' ∈ nlPG ⟨K, E, α, T, η, Λ⟩ n Pm st ω g, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)) :=
    fun g D hD D' hD' hne => hdis E η Λ n st.labels hH D (nlPG_subset hD) D' (nlPG_subset hD') hne
      (hD.2.trans hD'.2.symm)
  have h0 := nlInv_zero hgen hdat hρ₀ (fun i j => hh₀ i j) hon
  exact ⟨Dρ₀, Dh₀, hρ₀, hh₀, nlInv_all hd hG hdisj hdat hcl h0⟩

end IsotropicDrift.Construction

end
