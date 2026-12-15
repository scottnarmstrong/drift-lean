/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateResidual.Substep
import IsotropicDrift.Proofs.UpdateResidual.Linear
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `p.update`, Step 1: the exact residuals (Section 11)

One theorem for each printed identity, for data `dat` satisfying `IsUpdateData`:

* `p_update_residual_trial_offHoles`, `p_update_residual_trial_onHole`: the residual of
  `(ψ_ν, 𝕛_ν)` off the mask and the holes, and on a selected hole (Section 11);
* `p_update_residual_substep_offHoles`, `p_update_residual_substep_onHole`: the residual of
  `(Δχ_ν, Δh_ν)` (Section 11);
* `p_update_residual_linear_offHoles`, `p_update_residual_linear_onHole`: the residual of the
  linear pair, `e.upd.lin` (Section 11).

The identities hold for every choice of locally integrable weak gradients; the theorems
`p_update_residual_trial_gradients`, `p_update_residual_substep_gradients` and
`p_update_residual_linear_gradients` show that such gradients exist.

Besides `IsUpdateData`, the hypotheses are: the specification of the annular lift
(`LiftSpec`, used for the support of `𝐰_{zi}`), the specification of the mollifier, the
admissibility of the hierarchy at a large base scale, and `L^{2d}` integrability of the trial
currents `𝐪_z` on `B_{4S}(z)` (Section 11). The identities for `Δχ_ν` and for the linear pair
also assume, for each correction on a selected hole, the clauses of `l.patch`(a) which Step 1
cites (Section 11); the last also assumes that the stage fields are representatives with weak
gradients (`FieldPair.IsRepresentative`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The functions `ψ_ν` and `𝕛_ν` have locally integrable weak gradients. -/
theorem p_update_residual_trial_gradients (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      ∀ ν < nSub d,
        (∃ Dψ : Vec d → Vec d,
          HasWeakGradientOn univ (psiNu p dat n σ Pm st ω ν) Dψ ∧
          ∀ k, LocallyIntegrable (fun x => Dψ x k) volume) ∧
        ∃ Dj : Fin d → Fin d → Vec d → Vec d,
          (∀ i j, HasWeakGradientOn univ
            (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (Dj i j)) ∧
          ∀ i j k, LocallyIntegrable (fun x => Dj i j x k) volume := by
  apply ForHierarchyScales.mono (updRes_setup hd)
  intro K α T hS κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq ν hν
  obtain ⟨hG, hA⟩ := hS κ E η Λ kit dat n σ Pm st ω hKit hstand hH hdat hq
  have hψ := updRes_psi_h1 hG (hA ν hν) hdat hν
  obtain ⟨Dj, hj⟩ := updRes_exists_grad_jj hd hΦ hG hdat hν
  exact ⟨⟨_, hψ.weak, hψ.locallyIntegrable_grad⟩, Dj, fun i j => (hj i j).weak,
    fun i j => (hj i j).locallyIntegrable_grad⟩

/-- **`p.update`, Step 1** (Section 11): on `E' = ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)`,
`a_nᵗ∇ψ_ν - ∇·𝕛_ν = 𝐠_ν - Σ_z η_z ϑ_z f_ν` a.e. -/
theorem p_update_residual_trial_offHoles (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      ∀ ν < nSub d, ∀ (Dψ : Vec d → Vec d) (Dj : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (psiNu p dat n σ Pm st ω ν) Dψ →
        (∀ k, LocallyIntegrable (fun x => Dψ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (Dj i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dj i j x k) volume) →
        ∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
          matTVec (st.coeff ω x) (Dψ x) - colDiv Dj x =
            gNu p kit dat n σ Pm st ω ν x -
              (∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
                capTheta p dat n σ Pm st ω ν z) • dat.f ν x := by
  apply ForHierarchyScales.mono (updRes_setup hd)
  intro K α T hS κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq ν hν Dψ Dj hwψ hlψ hwj hlj
  obtain ⟨hG, hA⟩ := hS κ E η Λ kit dat n σ Pm st ω hKit hstand hH hdat hq
  have hψ := updRes_psi_h1 hG (hA ν hν) hdat hν
  filter_upwards [updRes_offHoles hd hΦ hG (hA ν hν) hdat hν hwj fun i j => hlj i j i,
    updRes_grad_ae_eq hwψ hψ.weak hlψ hψ.locallyIntegrable_grad] with x hx he hxE
  rw [he]
  exact hx hxE

/-- **`p.update`, Step 1** (Section 11): on a selected hole,
`a_nᵗ∇ψ_ν - ∇·𝕛_ν = ξ + 𝐠_ν` a.e. -/
theorem p_update_residual_trial_onHole (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      ∀ ν < nSub d, ∀ (Dψ : Vec d → Vec d) (Dj : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (psiNu p dat n σ Pm st ω ν) Dψ →
        (∀ k, LocallyIntegrable (fun x => Dψ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (Dj i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dj i j x k) volume) →
        ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume.restrict D.carrier,
          matTVec (st.coeff ω x) (Dψ x) - colDiv Dj x =
            xiLin p kit dat n σ Pm st ω ν D x + gNu p kit dat n σ Pm st ω ν x := by
  apply ForHierarchyScales.mono (updRes_setup hd)
  intro K α T hS κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq ν hν Dψ Dj hwψ hlψ hwj hlj D hD
  obtain ⟨hG, hA⟩ := hS κ E η Λ kit dat n σ Pm st ω hKit hstand hH hdat hq
  have hψ := updRes_psi_h1 hG (hA ν hν) hdat hν
  filter_upwards [updRes_onHole hd hΦ hG (hA ν hν) hdat hν hwj (fun i j => hlj i j i)
      hD.1 hD.2.1,
    ae_restrict_of_ae (updRes_grad_ae_eq hwψ hψ.weak hlψ hψ.locallyIntegrable_grad)]
    with x hx he
  rw [he]
  exact hx

/-- The functions `Δχ_ν = ψ_ν + Σ_D w_{ν,D}` and `Δh_ν = 𝕛_ν + Σ_D P_{ν,D}` have locally
integrable weak gradients, given the clauses of `l.patch`(a) for the corrections. -/
theorem p_update_residual_substep_gradients (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      ∀ ν < nSub d,
      (∀ D ∈ selectedHoles p n Pm st ω,
        ∃ (Dw : Vec d → Vec d) (DP : Fin d → Fin d → Vec d → Vec d),
        MemLp (dat.lin ν D).w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) univ Dw ∧
        HasWeakGradientOn univ (dat.lin ν D).w Dw ∧
        IsW1pMat (2 * d : ℕ) univ (dat.lin ν D).P DP ∧
        ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) →
          (dat.lin ν D).w x = 0) →
      ∃ (Dχ : Vec d → Vec d) (DH : Fin d → Fin d → Vec d → Vec d),
        (HasWeakGradientOn univ (updResDeltaChi p dat n σ Pm st ω ν) Dχ ∧
          ∀ k, LocallyIntegrable (fun x => Dχ x k) volume) ∧
        ∀ i j, HasWeakGradientOn univ
            (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j) (DH i j) ∧
          ∀ k, LocallyIntegrable (fun x => DH i j x k) volume := by
  apply ForHierarchyScales.mono (updRes_setup hd)
  intro K α T hS κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq ν hν hpatch
  obtain ⟨hG, hA⟩ := hS κ E η Λ kit dat n σ Pm st ω hKit hstand hH hdat hq
  obtain ⟨Dj, hj⟩ := updRes_exists_grad_jj hd hΦ hG hdat hν
  choose! Dw DP hP using hpatch
  have h := updRes_delta_h1 (by omega) hG (hA ν hν) hdat hν hj (Dw := Dw) (DP := DP) hP
  exact ⟨_, _, ⟨h.1.weak, h.1.locallyIntegrable_grad⟩,
    fun i j => ⟨(h.2 i j).weak, (h.2 i j).locallyIntegrable_grad⟩⟩

/-- **`p.update`, Step 1** (Section 11): `a_nᵗ∇Δχ_ν - ∇·Δh_ν = f_{ν+1} - f_ν` a.e. on
`E'`, given the clauses of `l.patch`(a) for the corrections. -/
theorem p_update_residual_substep_offHoles (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      ∀ ν < nSub d,
      (∀ D ∈ selectedHoles p n Pm st ω,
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
            ⋃ D' ∈ holes p st.labels, D'.carrier) ∨ (dat.lin ν D).E x = 0) →
      ∀ (Dχ : Vec d → Vec d) (DH : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (updResDeltaChi p dat n σ Pm st ω ν) Dχ →
        (∀ k, LocallyIntegrable (fun x => Dχ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j) (DH i j)) →
        (∀ i j k, LocallyIntegrable (fun x => DH i j x k) volume) →
        ∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
          matTVec (st.coeff ω x) (Dχ x) - colDiv DH x = dat.f (ν + 1) x - dat.f ν x := by
  apply ForHierarchyScales.mono (updRes_setup hd)
  intro K α T hS κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq ν hν hpatch Dχ DH hwχ hlχ hwH hlH
  obtain ⟨hG, hA⟩ := hS κ E η Λ kit dat n σ Pm st ω hKit hstand hH hdat hq
  obtain ⟨Dj, hj⟩ := updRes_exists_grad_jj hd hΦ hG hdat hν
  choose! Dw DP hP using hpatch
  have h := updRes_delta_h1 (by omega) hG (hA ν hν) hdat hν hj (Dw := Dw) (DP := DP)
    fun D hD => ⟨(hP D hD).1, (hP D hD).2.1, (hP D hD).2.2.1, (hP D hD).2.2.2.1,
      (hP D hD).2.2.2.2.1⟩
  have hsub := (updRes_substep_formula hd hΦ hG (hA ν hν) hdat hν hj (Dw := Dw) (DP := DP) hP).1
  let DH₀ (i j : Fin d) (x : Vec d) := Dj i j x +
    ∑ᶠ D ∈ selectedHoles (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n Pm st ω, DP D i j x
  have heH : ∀ᵐ x ∂volume, ∀ i j, DH i j x = DH₀ i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      updRes_grad_ae_eq (hwH i j) (h.2 i j).weak (hlH i j) (h.2 i j).locallyIntegrable_grad
  filter_upwards [hsub, updRes_grad_ae_eq hwχ h.1.weak hlχ h.1.locallyIntegrable_grad, heH]
    with x hx hχ hHx hxE
  rw [hχ, ← hx hxE]
  congr 1
  funext j
  exact Finset.sum_congr rfl fun i _ => congrFun (hHx i j) i

/-- **`p.update`, Step 1** (Section 11): `a_nᵗ∇Δχ_ν - ∇·Δh_ν = 0` a.e. on every selected
hole, given the clauses of `l.patch`(a) for the corrections. -/
theorem p_update_residual_substep_onHole (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      ∀ ν < nSub d,
      (∀ D ∈ selectedHoles p n Pm st ω,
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
            ⋃ D' ∈ holes p st.labels, D'.carrier) ∨ (dat.lin ν D).E x = 0) →
      ∀ (Dχ : Vec d → Vec d) (DH : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (updResDeltaChi p dat n σ Pm st ω ν) Dχ →
        (∀ k, LocallyIntegrable (fun x => Dχ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j) (DH i j)) →
        (∀ i j k, LocallyIntegrable (fun x => DH i j x k) volume) →
        ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume.restrict D.carrier,
          matTVec (st.coeff ω x) (Dχ x) - colDiv DH x = 0 := by
  apply ForHierarchyScales.mono (updRes_setup hd)
  intro K α T hS κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq ν hν hpatch Dχ DH hwχ hlχ hwH hlH D0 hD0
  obtain ⟨hG, hA⟩ := hS κ E η Λ kit dat n σ Pm st ω hKit hstand hH hdat hq
  obtain ⟨Dj, hj⟩ := updRes_exists_grad_jj hd hΦ hG hdat hν
  choose! Dw DP hP using hpatch
  have h := updRes_delta_h1 (by omega) hG (hA ν hν) hdat hν hj (Dw := Dw) (DP := DP)
    fun D hD => ⟨(hP D hD).1, (hP D hD).2.1, (hP D hD).2.2.1, (hP D hD).2.2.2.1,
      (hP D hD).2.2.2.2.1⟩
  have hsub := (updRes_substep_formula hd hΦ hG (hA ν hν) hdat hν hj (Dw := Dw) (DP := DP) hP).2
    D0 hD0
  let DH₀ (i j : Fin d) (x : Vec d) := Dj i j x +
    ∑ᶠ D ∈ selectedHoles (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n Pm st ω, DP D i j x
  have heH : ∀ᵐ x ∂volume, ∀ i j, DH i j x = DH₀ i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      updRes_grad_ae_eq (hwH i j) (h.2 i j).weak (hlH i j) (h.2 i j).locallyIntegrable_grad
  filter_upwards [hsub, ae_restrict_of_ae
    (updRes_grad_ae_eq hwχ h.1.weak hlχ h.1.locallyIntegrable_grad), ae_restrict_of_ae heH]
    with x hx hχ hHx
  rw [hχ, ← hx]
  congr 1
  funext j
  exact Finset.sum_congr rfl fun i _ => congrFun (hHx i j) i

/-- The linear pair `(χ_lin ρ_n, h_lin)` has locally integrable weak gradients. -/
theorem p_update_residual_linear_gradients (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      st.fields.IsRepresentative →
      (∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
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
            ⋃ D' ∈ holes p st.labels, D'.carrier) ∨ (dat.lin ν D).E x = 0) →
      ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        (HasWeakGradientOn univ (rhoLin p dat n σ Pm st ω) Dρ ∧
          ∀ k, LocallyIntegrable (fun x => Dρ x k) volume) ∧
        ∀ i j, HasWeakGradientOn univ (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j) ∧
          ∀ k, LocallyIntegrable (fun x => Dh i j x k) volume := by
  apply ForHierarchyScales.mono (updRes_setup hd)
  intro K α T hS κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq hrep hpatch
  obtain ⟨hG, hA⟩ := hS κ E η Λ kit dat n σ Pm st ω hKit hstand hH hdat hq
  obtain ⟨Dρ, Dh, hρ, hh, _⟩ := updRes_linear_formula hd hΦ hG hA hdat hrep hpatch
  exact ⟨Dρ, Dh, hρ, hh⟩

/-- **`p.update`, Step 1, `e.upd.lin`** (Section 11), off the mask and the holes: the residual
of the linear pair for `b_{m_{n+1}}` is
`f_{n_sub} + (χ_lin - 1) e_n + χ_lin ρ_n Δb_n` a.e. on `E'`. -/
theorem p_update_residual_linear_offHoles (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      st.fields.IsRepresentative →
      (∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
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
            ⋃ D' ∈ holes p st.labels, D'.carrier) ∨ (dat.lin ν D).E x = 0) →
      ∀ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (rhoLin p dat n σ Pm st ω) Dρ →
        (∀ k, LocallyIntegrable (fun x => Dρ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dh i j x k) volume) →
        ∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
          gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x =
            dat.f (nSub d) x +
              (chiLin p dat n σ Pm st ω x - 1) • st.residual ω (p.S.m n) x +
              (chiLin p dat n σ Pm st ω x * st.fields.rho x) • deltaB p n ω x := by
  apply ForHierarchyScales.mono (updRes_setup hd)
  intro K α T hS κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq hrep hpatch Dρ Dh hwρ hlρ hwh hlh
  obtain ⟨hG, hA⟩ := hS κ E η Λ kit dat n σ Pm st ω hKit hstand hH hdat hq
  obtain ⟨Dρ', Dh', hρ, hh, hoff, _⟩ := updRes_linear_formula hd hΦ hG hA hdat hrep hpatch
  have heh : ∀ᵐ x ∂volume, ∀ i j, Dh i j x = Dh' i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      updRes_grad_ae_eq (hwh i j) (hh i j).1 (hlh i j) (hh i j).2
  filter_upwards [hoff, updRes_grad_ae_eq hwρ hρ.1 hlρ hρ.2, heh] with x hx hρx hhx hxE
  rw [← hx hxE]
  funext j
  simp only [gaugedDrift, hρx, hhx]

/-- **`p.update`, Step 1, `e.upd.lin`** (Section 11), on the selected holes: the residual of
the linear pair for `b_{m_{n+1}}` is `χ_lin ρ_n Δb_n` a.e. on every selected hole. -/
theorem p_update_residual_linear_onHole (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      st.fields.IsRepresentative →
      (∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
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
            ⋃ D' ∈ holes p st.labels, D'.carrier) ∨ (dat.lin ν D).E x = 0) →
      ∀ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        HasWeakGradientOn univ (rhoLin p dat n σ Pm st ω) Dρ →
        (∀ k, LocallyIntegrable (fun x => Dρ x k) volume) →
        (∀ i j, HasWeakGradientOn univ
          (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j)) →
        (∀ i j k, LocallyIntegrable (fun x => Dh i j x k) volume) →
        ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume.restrict D.carrier,
          gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x =
            (chiLin p dat n σ Pm st ω x * st.fields.rho x) • deltaB p n ω x := by
  apply ForHierarchyScales.mono (updRes_setup hd)
  intro K α T hS κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hΦ hH hdat hq hrep hpatch Dρ Dh hwρ hlρ hwh hlh D hD
  obtain ⟨hG, hA⟩ := hS κ E η Λ kit dat n σ Pm st ω hKit hstand hH hdat hq
  obtain ⟨Dρ', Dh', hρ, hh, _, hon⟩ := updRes_linear_formula hd hΦ hG hA hdat hrep hpatch
  have heh : ∀ᵐ x ∂volume, ∀ i j, Dh i j x = Dh' i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      updRes_grad_ae_eq (hwh i j) (hh i j).1 (hlh i j) (hh i j).2
  filter_upwards [hon D hD, ae_restrict_of_ae (updRes_grad_ae_eq hwρ hρ.1 hlρ hρ.2),
    ae_restrict_of_ae heh] with x hx hρx hhx
  rw [← hx]
  funext j
  simp only [gaugedDrift, hρx, hhx]

end IsotropicDrift.Construction

end
