/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateLinReg.PsiGrad
public import IsotropicDrift.Proofs.UpdateResidual.Substep
import IsotropicDrift.Foundations.UpdateKernel.Skew

/-!
# `Δχ_ν` and the entries of `Δh_ν` are `NlW1` (Section 11)

`Δχ_ν = ψ_ν + Σ_D w_{ν,D}`, `Δh_ν = 𝕛_ν + Σ_D P_{ν,D}`: the sums over the selected holes are locally
finite up to null sets (the corrections vanish off the `1.65`-balls of the holes), the terms are
`W^{1,2d}(ℝ^d)` by `l.patch`(a), `ψ_ν` is `NlW1` by `nlW1_psi` and `𝕛_ν` by Calderón–Zygmund
(`memW1p_updateSkew_on_ball`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

theorem linreg_selected_subset :
    selectedHoles p n Pm st ω ⊆ holes p st.labels := fun _ hD => hD.1

theorem linreg_finite_selected (hG : UpdResGeom p n st) {K : Set (Vec d)}
    (hK : IsCompact K) :
    ∃ s : Finset (Hole d), ↑s ⊆ selectedHoles p n Pm st ω ∧
      ∀ x ∈ K, ∀ D ∈ selectedHoles p n Pm st ω, D ∉ s →
        x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hfin : {D ∈ selectedHoles p n Pm st ω |
      D.rootCenter ∈ Metric.closedBall (0 : Vec d) (C + 1.65 * p.S.r n)}.Finite :=
    (hG.finite _ Metric.isBounded_closedBall).subset fun D hD =>
      ⟨linreg_selected_subset hD.1, hD.2⟩
  refine ⟨hfin.toFinset, fun D hD => (hfin.mem_toFinset.mp hD).1,
    fun x hx D hD hDs hxD => hDs (hfin.mem_toFinset.mpr ⟨hD, ?_⟩)⟩
  obtain ⟨_, _, hR, hRr, _⟩ := hG.hole D (linreg_selected_subset hD)
  have h₁ : ‖D.rootCenter - x‖ ≤ 1.65 * D.rootRadius :=
    (norm_le_vecEuclideanNorm _).trans
      ((vecEuclideanNorm_sub_comm D.rootCenter x).le.trans hxD)
  have h₂ : ‖x‖ ≤ C := hC x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h₃ := norm_le_norm_sub_add D.rootCenter x
  linarith only [h₁, h₂, h₃, hRr]

/-- The correction `(w, P)` of a selected hole vanishes, with its gradients, away from the
`1.65`-ball of the hole. -/
theorem linreg_correction_support (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hν : ν < nSub d) (hG : UpdResGeom p n st) {D : Hole d}
    (hD : D ∈ selectedHoles p n Pm st ω) {Dw : Vec d → Vec d}
    {DP : Fin d → Fin d → Vec d → Vec d}
    (hDw : VecMemLp (2 * d : ℕ) univ Dw) (hw : HasWeakGradientOn univ (dat.lin ν D).w Dw)
    (hP : IsW1pMat (2 * d : ℕ) univ (dat.lin ν D).P DP) (hd : 0 < d)
    (hw0 : ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) →
      (dat.lin ν D).w x = 0) :
    ∀ᵐ x ∂volume, x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
      (dat.lin ν D).w x = 0 ∧ Dw x = 0 ∧ (dat.lin ν D).P x = 0 ∧ ∀ i j, DP i j x = 0 := by
  have hR := (hG.hole D (linreg_selected_subset hD)).2.2.1
  have h2 : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  let C := closedEBall D.rootCenter (1.65 * D.rootRadius)
  have hC : IsClosed C :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hout {x : Vec d} (hx : x ∉ C) {r : ℝ} (hr : r ≤ 1.65) :
      x ∉ eBall D.rootCenter (r * D.rootRadius) := fun h =>
    hx ((show vecEuclideanNorm (x - D.rootCenter) < r * D.rootRadius from h).le.trans
      (mul_le_mul_of_nonneg_right hr hR.le))
  have hwC : ∀ᵐ x ∂volume, x ∈ Cᶜ → (dat.lin ν D).w x = 0 :=
    hw0.mono fun x hx hxC => hx (hout hxC (by norm_num))
  have hDwL (k : Fin d) : LocallyIntegrable (fun x => Dw x k) volume := by
    have h := hDw k
    rw [Measure.restrict_univ] at h
    exact h.locallyIntegrable h2
  have hDwC := updRes_grad_ae_zero_on hC.isOpen_compl hw hDwL hwC
  have hPC : ∀ᵐ x ∂volume, x ∈ Cᶜ → (dat.lin ν D).P x = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hPe, _⟩ :=
      (hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD
    filter_upwards [hPe] with x hx hxC
    rw [hx, indicator_of_notMem (hout hxC le_rfl)]
  have hDPC (i j : Fin d) : ∀ᵐ x ∂volume, x ∈ Cᶜ → DP i j x = 0 := by
    refine updRes_grad_ae_zero_on hC.isOpen_compl (hP.2.1 i j) (fun k => ?_)
      (hPC.mono fun x hx hxC => by rw [hx hxC]; rfl)
    have h := hP.2.2 i j k
    rw [Measure.restrict_univ] at h
    exact h.locallyIntegrable h2
  filter_upwards [hwC, hDwC, hPC, ae_all_iff.mpr fun i => ae_all_iff.mpr (hDPC i)]
    with x h₁ h₂ h₃ h₄ hx
  exact ⟨h₁ hx, h₂ hx, h₃ hx, fun i j => h₄ i j hx⟩
/-- The clauses of `l.patch`(a) for the corrections of substep `ν`, with chosen gradients. -/
@[expose] def LinPatchAt (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (Dw : Hole d → Vec d → Vec d)
    (DP : Hole d → Fin d → Fin d → Vec d → Vec d) : Prop :=
  ∀ D ∈ selectedHoles p n Pm st ω,
    MemLp (dat.lin ν D).w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) univ (Dw D) ∧
    HasWeakGradientOn univ (dat.lin ν D).w (Dw D) ∧
    IsW1pMat (2 * d : ℕ) univ (dat.lin ν D).P (DP D) ∧
    ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.lin ν D).w x = 0

private theorem linreg_hsupp (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d)
    (hG : UpdResGeom p n st) (hd : 0 < d) {Dw : Hole d → Vec d → Vec d}
    {DP : Hole d → Fin d → Fin d → Vec d → Vec d} (hpatch : LinPatchAt p dat n Pm st ω ν Dw DP) :
    ∀ᵐ x ∂volume, ∀ D ∈ selectedHoles p n Pm st ω,
      x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
        (dat.lin ν D).w x = 0 ∧ Dw D x = 0 ∧ (dat.lin ν D).P x = 0 ∧
          ∀ i j, DP D i j x = 0 := by
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    hG.countable_holes.mono linreg_selected_subset
  exact (ae_ball_iff hcount).mpr fun D hD =>
    linreg_correction_support hdat hν hG hD (hpatch D hD).2.1 (hpatch D hD).2.2.1
      (hpatch D hD).2.2.2.1 hd (hpatch D hD).2.2.2.2

/-- `Δχ_ν = ψ_ν + Σ_D w_{ν,D}` is `NlW1` (Section 11). -/
theorem nlW1_deltaChi (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hA : UpdResAE p kit dat n σ Pm st ω ν) (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hν : ν < nSub d) {B : ℝ} (hB : ∀ᵐ x ∂volume, |psiNu p dat n σ Pm st ω ν x| ≤ B)
    {Dw : Hole d → Vec d → Vec d} {DP : Hole d → Fin d → Fin d → Vec d → Vec d}
    (hpatch : LinPatchAt p dat n Pm st ω ν Dw DP) :
    NlW1 (updResDeltaChi p dat n σ Pm st ω ν)
      (fun x => updResGradPsi p dat n σ Pm st ω ν x +
        ∑ᶠ D ∈ selectedHoles p n Pm st ω, Dw D x) := by
  have hsupp := linreg_hsupp hdat hν hG (by omega) hpatch
  have hsum : NlW1 (fun x => ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).w x)
      (fun x => ∑ᶠ D ∈ selectedHoles p n Pm st ω, Dw D x) := by
    refine NlW1.finsum_mem (fun D hD => NlW1.of_w1p hd (hpatch D hD).1 (hpatch D hD).2.1
      (hpatch D hD).2.2.1) fun K hK => ?_
    obtain ⟨s, hs, hfar⟩ := linreg_finite_selected (Pm := Pm) (ω := ω) hG hK
    refine ⟨s, hs, hsupp.mono fun x hx hxK D hD hDs => ?_⟩
    have h := hx D hD (hfar x hxK D hD hDs)
    exact ⟨h.1, h.2.1⟩
  exact (nlW1_psi hd hG hA hdat hν hB).add hsum

/-- The entries of `Δh_ν = 𝕛_ν + Σ_D P_{ν,D}` are `NlW1` (Section 11). -/
theorem nlW1_deltaH (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d)
    {Dw : Hole d → Vec d → Vec d} {DP : Hole d → Fin d → Fin d → Vec d → Vec d}
    (hpatch : LinPatchAt p dat n Pm st ω ν Dw DP) (i j : Fin d) {Dj : Vec d → Vec d}
    (hj : NlW1 (fun x => jjNu p kit dat n σ Pm st ω ν x i j) Dj) :
    NlW1 (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j)
      (fun x => Dj x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x) := by
  have hsupp := linreg_hsupp hdat hν hG (by omega) hpatch
  have hsum : NlW1 (fun x => ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x i j)
      (fun x => ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x) := by
    refine NlW1.finsum_mem (fun D hD => ?_) fun K hK => ?_
    · have hP := (hpatch D hD).2.2.2.1
      refine NlW1.of_w1p hd ?_ (hP.2.2 i j) (hP.2.1 i j)
      have h := hP.1 i j
      rwa [Measure.restrict_univ] at h
    · obtain ⟨s, hs, hfar⟩ := linreg_finite_selected (Pm := Pm) (ω := ω) hG hK
      refine ⟨s, hs, hsupp.mono fun x hx hxK D hD hDs => ?_⟩
      have h := hx D hD (hfar x hxK D hD hDs)
      exact ⟨by rw [h.2.2.1]; rfl, h.2.2.2 i j⟩
  refine (hj.add hsum).congr_ae ?_
  have hae : ∀ᵐ x ∂volume, (∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x) i j =
      ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x i j := by
    filter_upwards [hsupp] with x hx
    obtain ⟨s, hs, hfar⟩ := linreg_finite_selected (Pm := Pm) (ω := ω) hG
      (isCompact_singleton (x := x))
    have h0 (D : Hole d) (hD : D ∈ selectedHoles p n Pm st ω) (hDs : D ∉ s) :
        (dat.lin ν D).P x = 0 :=
      (hx D hD (hfar x (mem_singleton x) D hD hDs)).2.2.1
    rw [finsum_mem_eq_sum_of_subset (fun D => (dat.lin ν D).P x) (t := s)
        (fun D hD => by
          by_contra hn
          exact hD.2 (h0 D hD.1 hn)) hs,
      finsum_mem_eq_sum_of_subset (fun D => (dat.lin ν D).P x i j) (t := s)
        (fun D hD => by
          by_contra hn
          exact hD.2 (by change (dat.lin ν D).P x i j = 0; rw [h0 D hD.1 hn]; rfl)) hs,
      Matrix.sum_apply]
  refine hae.mono fun x hx => ?_
  change _ = jjNu p kit dat n σ Pm st ω ν x i j +
    (∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x) i j
  rw [hx]

/-- The potential `𝕛_ν` has `NlW1` entries (Section 11, Calderón–Zygmund). -/
theorem exists_nlW1_jj (hd : 3 ≤ d) (hΦ : MollifierSpec kit.mollifier) (hG : UpdResGeom p n st)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d) (i j : Fin d) :
    ∃ Dj : Vec d → Vec d, NlW1 (fun x => jjNu p kit dat n σ Pm st ω ν x i j) Dj := by
  have hJ (k : Fin d) : MemLpLocOn univ (2 * d : ℕ)
      (fun x => jNu p kit dat n σ Pm st ω ν x k) :=
    fun K hK _ => ((hdat.2.2.2.2.1 ν hν).2.2.1 K hK).1 k
  exact exists_nlW1_of_balls hd fun k =>
    Foundations.UpdateKernel.memW1p_updateSkew_on_ball hd kit hΦ (hG.scale_pos ν) hJ 0
      (show (0 : ℝ) < k + 1 by positivity) i j

end IsotropicDrift.Construction

end
