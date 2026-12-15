/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateResidual.Residual
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import IsotropicDrift.Proofs.UpdateSteps.ResidualBookkeeping

/-!
# The residual of one substep, with the linear corrections

`p.update`, Step 1 (Section 11): `a_nᵗ∇Δχ_ν - ∇·Δh_ν` is `f_{ν+1} - f_ν` off the mask and the
holes and vanishes on the selected holes. The conclusions of `l.patch`(a) for the linear
corrections are hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- `Δχ_ν = ψ_ν + Σ_D w_{ν,D}` (Section 11). -/
noncomputable def updResDeltaChi (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (x : Vec d) : ℝ :=
  psiNu p dat n σ Pm st ω ν x +
    ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).w x

/-- `Δh_ν = 𝕛_ν + Σ_D P_{ν,D}` (Section 11). -/
noncomputable def updResDeltaH (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d)
    (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ)
    (x : Vec d) : Mat d :=
  jjNu p kit dat n σ Pm st ω ν x +
    ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x

variable {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

/-- `χ_lin = 1 + Σ_ν Δχ_ν` (Section 11). -/
theorem updRes_chiLin_eq :
    chiLin p dat n σ Pm st ω =
      fun x => 1 + ∑ ν ∈ Finset.range (nSub d), updResDeltaChi p dat n σ Pm st ω ν x :=
  rfl

/-- `h_lin = χ_lin h_n + Σ_ν Δh_ν` (Section 11). -/
theorem updRes_hLin_eq :
    hLin p kit dat n σ Pm st ω =
      fun x => chiLin p dat n σ Pm st ω x • st.fields.h x +
        ∑ ν ∈ Finset.range (nSub d), updResDeltaH p kit dat n σ Pm st ω ν x :=
  rfl

private theorem updRes_selected_subset :
    selectedHoles p n Pm st ω ⊆ holes p st.labels := fun _ hD => hD.1

private theorem updRes_finite_selected (hG : UpdResGeom p n st) {K : Set (Vec d)}
    (hK : IsCompact K) :
    ∃ s : Finset (Hole d), ↑s ⊆ selectedHoles p n Pm st ω ∧
      ∀ x ∈ K, ∀ D ∈ selectedHoles p n Pm st ω, D ∉ s →
        x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hfin : {D ∈ selectedHoles p n Pm st ω |
      D.rootCenter ∈ Metric.closedBall (0 : Vec d) (C + 1.65 * p.S.r n)}.Finite :=
    (hG.finite _ Metric.isBounded_closedBall).subset fun D hD =>
      ⟨updRes_selected_subset hD.1, hD.2⟩
  refine ⟨hfin.toFinset, fun D hD => (hfin.mem_toFinset.mp hD).1,
    fun x hx D hD hDs hxD => hDs (hfin.mem_toFinset.mpr ⟨hD, ?_⟩)⟩
  obtain ⟨_, _, hR, hRr, _⟩ := hG.hole D (updRes_selected_subset hD)
  have h₁ : ‖D.rootCenter - x‖ ≤ 1.65 * D.rootRadius :=
    (norm_le_vecEuclideanNorm _).trans
      ((vecEuclideanNorm_sub_comm D.rootCenter x).le.trans hxD)
  have h₂ : ‖x‖ ≤ C := hC x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h₃ := norm_le_norm_sub_add D.rootCenter x
  linarith only [h₁, h₂, h₃, hRr]

/-- The correction `(w, P)` of a selected hole vanishes, with its gradients, away from the
`1.65`-ball of the hole. -/
private theorem updRes_correction_support (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hν : ν < nSub d) (hG : UpdResGeom p n st) {D : Hole d}
    (hD : D ∈ selectedHoles p n Pm st ω) {Dw : Vec d → Vec d}
    {DP : Fin d → Fin d → Vec d → Vec d}
    (hDw : VecMemLp (2 * d : ℕ) univ Dw) (hw : HasWeakGradientOn univ (dat.lin ν D).w Dw)
    (hP : IsW1pMat (2 * d : ℕ) univ (dat.lin ν D).P DP) (hd : 0 < d)
    (hw0 : ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) →
      (dat.lin ν D).w x = 0) :
    ∀ᵐ x ∂volume, x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
      (dat.lin ν D).w x = 0 ∧ Dw x = 0 ∧ (dat.lin ν D).P x = 0 ∧ ∀ i j, DP i j x = 0 := by
  have hR := (hG.hole D (updRes_selected_subset hD)).2.2.1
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

/-- Weak gradients of `Δχ_ν` and `Δh_ν` given by the sums of the gradients of the terms. -/
theorem updRes_delta_h1 (hd : 0 < d) (hG : UpdResGeom p n st)
    (hA : UpdResAE p kit dat n σ Pm st ω ν) (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hν : ν < nSub d) {Dj : Fin d → Fin d → Vec d → Vec d}
    (hj : ∀ i j, UpdResH1 (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (Dj i j))
    {Dw : Hole d → Vec d → Vec d} {DP : Hole d → Fin d → Fin d → Vec d → Vec d}
    (hpatch : ∀ D ∈ selectedHoles p n Pm st ω,
      MemLp (dat.lin ν D).w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) univ (Dw D) ∧
      HasWeakGradientOn univ (dat.lin ν D).w (Dw D) ∧
      IsW1pMat (2 * d : ℕ) univ (dat.lin ν D).P (DP D) ∧
      ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) →
        (dat.lin ν D).w x = 0) :
    UpdResH1 (updResDeltaChi p dat n σ Pm st ω ν)
      (fun x => updResGradPsi p dat n σ Pm st ω ν x +
        ∑ᶠ D ∈ selectedHoles p n Pm st ω, Dw D x) ∧
    ∀ i j, UpdResH1 (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j)
      (fun x => Dj i j x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x) := by
  have h2 : (2 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    hG.countable_holes.mono updRes_selected_subset
  have hsupp : ∀ᵐ x ∂volume, ∀ D ∈ selectedHoles p n Pm st ω,
      x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
        (dat.lin ν D).w x = 0 ∧ Dw D x = 0 ∧ (dat.lin ν D).P x = 0 ∧
          ∀ i j, DP D i j x = 0 :=
    (ae_ball_iff hcount).mpr fun D hD =>
      updRes_correction_support hdat hν hG hD (hpatch D hD).2.1 (hpatch D hD).2.2.1
        (hpatch D hD).2.2.2.1 hd (hpatch D hD).2.2.2.2
  have hloc {f : Vec d → ℝ} (hf : MemLp f (2 * d : ℕ) (volume.restrict univ)) :
      MemLpLocOn univ 2 f := by
    rw [Measure.restrict_univ] at hf
    exact updRes_memLpLocOn_of_memLp h2 hf
  refine ⟨(updRes_psi_h1 hG hA hdat hν).add ?_, fun i j => ?_⟩
  · refine UpdResH1.finsum_mem (fun D hD => ⟨updRes_memLpLocOn_of_memLp h2 (hpatch D hD).1,
      fun k => hloc ((hpatch D hD).2.1 k), (hpatch D hD).2.2.1⟩) fun K hK => ?_
    obtain ⟨s, hs, hfar⟩ := updRes_finite_selected (Pm := Pm) (ω := ω) hG hK
    refine ⟨s, hs, hsupp.mono fun x hx hxK D hD hDs => ?_⟩
    have h := hx D hD (hfar x hxK D hD hDs)
    exact ⟨h.1, h.2.1⟩
  · have hsum : UpdResH1
        (fun x => ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x i j)
        (fun x => ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x) := by
      refine UpdResH1.finsum_mem (fun D hD => ?_) fun K hK => ?_
      · have hP := (hpatch D hD).2.2.2.1
        exact ⟨hloc (hP.1 i j), fun k => hloc (hP.2.2 i j k), hP.2.1 i j⟩
      · obtain ⟨s, hs, hfar⟩ := updRes_finite_selected (Pm := Pm) (ω := ω) hG hK
        refine ⟨s, hs, hsupp.mono fun x hx hxK D hD hDs => ?_⟩
        have h := hx D hD (hfar x hxK D hD hDs)
        exact ⟨by rw [h.2.2.1]; rfl, h.2.2.2 i j⟩
    have h := (hj i j).add hsum
    -- the entries of the pointwise finite sum of matrices
    have hentry : (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j) =ᵐ[volume]
        fun x => jjNu p kit dat n σ Pm st ω ν x i j +
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x i j := by
      have hae : ∀ᵐ x ∂volume, (∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x) i j =
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x i j := by
        filter_upwards [hsupp] with x hx
        obtain ⟨s, hs, hfar⟩ := updRes_finite_selected (Pm := Pm) (ω := ω) hG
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
      change jjNu p kit dat n σ Pm st ω ν x i j +
        (∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x) i j = _
      rw [hx]
    refine ⟨fun K hK hKu => (h.1 K hK hKu).ae_eq (ae_restrict_of_ae hentry.symm), h.2.1, ?_⟩
    refine SobolevAdapt.hasWeakGradientOn_congr_ae h.weak ?_ EventuallyEq.rfl
    rw [volumeOn, Measure.restrict_univ]
    exact hentry.symm

/-- **`p.update`, Step 1, the substep identity** (Section 11), for the product-rule gradients:
`a_nᵗ∇Δχ_ν - ∇·Δh_ν` equals `f_{ν+1} - f_ν` off the mask and the holes and vanishes on the
selected holes. -/
theorem updRes_substep_formula (hd : 3 ≤ d) (hΦ : MollifierSpec kit.mollifier)
    (hG : UpdResGeom p n st) (hA : UpdResAE p kit dat n σ Pm st ω ν)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d)
    {Dj : Fin d → Fin d → Vec d → Vec d}
    (hj : ∀ i j, UpdResH1 (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (Dj i j))
    {Dw : Hole d → Vec d → Vec d} {DP : Hole d → Fin d → Fin d → Vec d → Vec d}
    (hpatch : ∀ D ∈ selectedHoles p n Pm st ω,
      MemLp (dat.lin ν D).w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) univ (Dw D) ∧
      HasWeakGradientOn univ (dat.lin ν D).w (Dw D) ∧
      IsW1pMat (2 * d : ℕ) univ (dat.lin ν D).P (DP D) ∧
      (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) →
        (dat.lin ν D).w x = 0) ∧
      (∀ᵐ x ∂volume, matTVec (st.coeff ω x) (Dw D x) - colDiv (DP D) x =
        -(vecIndicator D.carrier (gNu p kit dat n σ Pm st ω ν) x) -
          xiLin p kit dat n σ Pm st ω ν D x + (dat.lin ν D).E x) ∧
      ∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
          ⋃ D' ∈ holes p st.labels, D'.carrier) ∨ (dat.lin ν D).E x = 0) :
    (∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
      matTVec (st.coeff ω x) (updResGradPsi p dat n σ Pm st ω ν x +
            ∑ᶠ D ∈ selectedHoles p n Pm st ω, Dw D x) -
          colDiv (fun i j x => Dj i j x +
            ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x) x =
        dat.f (ν + 1) x - dat.f ν x) ∧
    ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume.restrict D.carrier,
      matTVec (st.coeff ω x) (updResGradPsi p dat n σ Pm st ω ν x +
            ∑ᶠ D ∈ selectedHoles p n Pm st ω, Dw D x) -
          colDiv (fun i j x => Dj i j x +
            ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x) x = 0 := by
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    hG.countable_holes.mono updRes_selected_subset
  have hsupp : ∀ᵐ x ∂volume, ∀ D ∈ selectedHoles p n Pm st ω,
      x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
        (dat.lin ν D).w x = 0 ∧ Dw D x = 0 ∧ (dat.lin ν D).P x = 0 ∧
          ∀ i j, DP D i j x = 0 :=
    (ae_ball_iff hcount).mpr fun D hD =>
      updRes_correction_support hdat hν hG hD (hpatch D hD).2.1 (hpatch D hD).2.2.1
        (hpatch D hD).2.2.2.1 (by omega) (hpatch D hD).2.2.2.2.1
  have hid := (ae_ball_iff hcount).mpr fun D hD => (hpatch D hD).2.2.2.2.2.1
  have hE := (ae_ball_iff hcount).mpr fun D hD => (hpatch D hD).2.2.2.2.2.2
  have hxi : ∀ᵐ x ∂volume, ∀ D ∈ selectedHoles p n Pm st ω, x ∉ D.carrier →
      xiLin p kit dat n σ Pm st ω ν D x = 0 := by
    refine (ae_ball_iff hcount).mpr fun D hD => ?_
    obtain ⟨S, _, hS, h0⟩ := ((hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD).1.2.2.2.2.2.1
    exact h0.mono fun x hx hxD => (hx fun h => hxD (hS h)).2.2
  have hj1 : ∀ i j, LocallyIntegrable (fun x => Dj i j x i) volume :=
    fun i j => (hj i j).locallyIntegrable_grad i
  -- the pointwise decomposition into the trial pair and the finitely many corrections
  have hdecomp : ∀ᵐ x ∂volume, ∃ s : Finset (Hole d), ↑s ⊆ selectedHoles p n Pm st ω ∧
      (∀ D ∈ selectedHoles p n Pm st ω,
        x ∈ closedEBall D.rootCenter (1.65 * D.rootRadius) → D ∈ s) ∧
      (∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x) =
        ∑ D ∈ s, (dat.lin ν D).E x ∧
      matTVec (st.coeff ω x) (updResGradPsi p dat n σ Pm st ω ν x +
            ∑ᶠ D ∈ selectedHoles p n Pm st ω, Dw D x) -
          colDiv (fun i j x => Dj i j x +
            ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x) x =
        (matTVec (st.coeff ω x) (updResGradPsi p dat n σ Pm st ω ν x) - colDiv Dj x) +
          ∑ D ∈ s, (-(vecIndicator D.carrier (gNu p kit dat n σ Pm st ω ν) x) -
            xiLin p kit dat n σ Pm st ω ν D x + (dat.lin ν D).E x) := by
    filter_upwards [hsupp, hid, hE] with x hx hidx hEx
    obtain ⟨s, hs, hfar⟩ := updRes_finite_selected (Pm := Pm) (ω := ω) hG
      (isCompact_singleton (x := x))
    have h0 (D : Hole d) (hD : D ∈ selectedHoles p n Pm st ω) (hDs : D ∉ s) :=
      hx D hD (hfar x (mem_singleton x) D hD hDs)
    have hsum {M : Type} [AddCommMonoid M] (g : Hole d → M)
        (hg : ∀ D ∈ selectedHoles p n Pm st ω, D ∉ s → g D = 0) :
        (∑ᶠ D ∈ selectedHoles p n Pm st ω, g D) = ∑ D ∈ s, g D :=
      finsum_mem_eq_sum_of_subset g (fun D hD => by
        by_contra hn
        exact hD.2 (hg D hD.1 hn)) hs
    refine ⟨s, hs, fun D hD hxD => ?_, hsum _ fun D hD hDs => ?_, ?_⟩
    · by_contra hn
      exact hfar x (mem_singleton x) D hD hn hxD
    · refine (hEx D hD).resolve_left fun h => ?_
      have hR := (hG.hole D (updRes_selected_subset hD)).2.2.1
      exact hfar x (mem_singleton x) D hD hDs
        (show vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius from h.1).le
    · have hDw : (∑ᶠ D ∈ selectedHoles p n Pm st ω, Dw D x) = ∑ D ∈ s, Dw D x :=
        hsum _ fun D hD hDs => (h0 D hD hDs).2.1
      have hcol : colDiv (fun i j x => Dj i j x +
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x) x =
          colDiv Dj x + ∑ D ∈ s, colDiv (DP D) x := by
        funext j
        have h (i : Fin d) : (∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x) =
            ∑ D ∈ s, DP D i j x :=
          hsum _ fun D hD hDs => (h0 D hD hDs).2.2.2 i j
        simp only [colDiv, h, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
      rw [hDw, hcol, updRes_matTVec_add, updRes_matTVec_sum,
        ← Finset.sum_congr rfl fun D hD => hidx D (hs hD), Finset.sum_sub_distrib]
      abel
  refine ⟨?_, fun D0 hD0 => ?_⟩
  · filter_upwards [hdecomp, updRes_offHoles hd hΦ hG hA hdat hν
      (fun i j => (hj i j).weak) hj1, hxi, (hdat.2.2.2.2.1 ν hν).2.2.2.2] with
      x ⟨s, hs, _, hEs, he⟩ htrial hxix hf hx
    have hnot (D : Hole d) (hD : D ∈ selectedHoles p n Pm st ω) : x ∉ D.carrier :=
      fun h => hx (Or.inr (mem_iUnion₂.mpr ⟨D, updRes_selected_subset hD, h⟩))
    have hterm : ∀ D ∈ s, -(vecIndicator D.carrier (gNu p kit dat n σ Pm st ω ν) x) -
        xiLin p kit dat n σ Pm st ω ν D x + (dat.lin ν D).E x = (dat.lin ν D).E x := by
      intro D hD
      have h : vecIndicator D.carrier (gNu p kit dat n σ Pm st ω ν) x = 0 := by
        unfold vecIndicator
        simp only [hnot D (hs hD), ↓reduceIte]
      rw [h, hxix D (hs hD) (hnot D (hs hD)), neg_zero, sub_zero, zero_add]
    have hfx : dat.f (ν + 1) x =
        (1 - ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
            capTheta p dat n σ Pm st ω ν z) • dat.f ν x + gNu p kit dat n σ Pm st ω ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x := by
      rw [hf]
      unfold vecIndicator
      simp only [mem_compl_iff, hx, not_false_eq_true, ↓reduceIte]
    rw [he, htrial hx, Finset.sum_congr rfl hterm, hfx, hEs, sub_smul, one_smul]
    abel
  · have hD0m := updRes_selected_subset hD0
    refine (ae_restrict_iff' (hG.hole D0 hD0m).1.measurableSet).mpr ?_
    have h₁ := (ae_restrict_iff' (hG.hole D0 hD0m).1.measurableSet).mp
      (updRes_onHole hd hΦ hG hA hdat hν (fun i j => (hj i j).weak) hj1 hD0m hD0.2.1)
    filter_upwards [hdecomp, h₁, hxi, hE] with x ⟨s, hs, hmem, _, he⟩ htrial hxix hEx hxD
    have hx0 : D0 ∈ s := by
      obtain ⟨_, _, hR, _, hsub, _⟩ := hG.hole D0 hD0m
      exact hmem D0 hD0 ((show vecEuclideanNorm (x - D0.rootCenter) <
        1.01 * D0.rootRadius from hsub hxD).le.trans (by linarith only [hR]))
    have hE0 (D : Hole d) (hD : D ∈ selectedHoles p n Pm st ω) : (dat.lin ν D).E x = 0 :=
      (hEx D hD).resolve_left fun h => h.2 (mem_iUnion₂.mpr ⟨D0, hD0m, hxD⟩)
    have hterm : (∑ D ∈ s, (-(vecIndicator D.carrier (gNu p kit dat n σ Pm st ω ν) x) -
        xiLin p kit dat n σ Pm st ω ν D x + (dat.lin ν D).E x)) =
        -(gNu p kit dat n σ Pm st ω ν x) - xiLin p kit dat n σ Pm st ω ν D0 x := by
      rw [Finset.sum_eq_single_of_mem D0 hx0]
      · have h : vecIndicator D0.carrier (gNu p kit dat n σ Pm st ω ν) x =
            gNu p kit dat n σ Pm st ω ν x := by
          unfold vecIndicator
          simp only [hxD, ↓reduceIte]
        rw [h, hE0 D0 hD0, add_zero]
      · intro D hD hne
        have hn : x ∉ D.carrier := fun h => Set.disjoint_left.mp
          (hG.disjoint D (updRes_selected_subset (hs hD)) D0 hD0m hne) h hxD
        have h : vecIndicator D.carrier (gNu p kit dat n σ Pm st ω ν) x = 0 := by
          unfold vecIndicator
          simp only [hn, ↓reduceIte]
        rw [h, hxix D (hs hD) hn, hE0 D (hs hD), neg_zero, sub_zero, add_zero]
    rw [he, htrial hxD, hterm]
    abel

end IsotropicDrift.Construction

end
