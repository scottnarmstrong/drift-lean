/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.GenStep

/-!
# The nonlinear corrections of `IsUpdateData` as a family

`p.update`, Step 1 (Section 11). For the generation `n - g` of `IsUpdateData`'s nonlinear step,
`nlPG` is the set of its passing holes and `NlPatchClauses` collects what `l.patch`(a), (b)
(Section 11) say about the correction at one of them. `nlFamily_of_clauses` assembles them into an
`NlFamily`, choosing for each hole the Dirichlet solution `u` of `IsUpdateData`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The passing holes of the generation `n - g` (Section 11). -/
def nlPG (p : ConstructionParams d) (n : ℕ) (Pm : Set (Vec d)) (st : State d)
    (ω : Realization d) (g : ℕ) : Set (Hole d) :=
  {D | IsPassingHole p n Pm st ω D ∧ holeGen p st.labels D = n - g}

/-- The conclusions of `l.patch`(a) (Section 11) and (b) (Section 11) for the nonlinear correction
`(w, P, 𝓔)` at the passing hole `D` of generation step `g`: for every Dirichlet solution `u` of
the nonlinear problem, if `dat.nl g D` is the compact correction of `u v`, `v = ρ_g Δb_n`, then
`w ∈ W^{1,2d}`, `P ∈ W^{1,2d}`, `w = 0` off `B_{1.45 r_D}`, the equation
`𝐜ᵗ∇w - ∇·P = -1_D u v + 𝓔`, `𝓔 = 0` on every hole and off `B_{1.65 r_D}`, and `1 + w = u` on `D`. -/
def NlPatchClauses (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (st : State d) (ω : Realization d) (g : ℕ) (D : Hole d) : Prop :=
  ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d),
    IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x).transpose)
      (vecIndicator D.carrier (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)))
      (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du →
    IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g))
      (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (dat.nl g D) →
    ∃ (Dw : Vec d → Vec d) (DP : Fin d → Fin d → Vec d → Vec d),
      MemLp (dat.nl g D).w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) univ Dw ∧
      HasWeakGradientOn univ (dat.nl g D).w Dw ∧
      IsW1pMat (2 * d : ℕ) univ (dat.nl g D).P DP ∧
      (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.nl g D).w x = 0) ∧
      (∀ᵐ x ∂volume,
        matTVec (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x) (Dw x) - colDiv DP x =
          -(vecIndicator D.carrier (fun y => u y • (dat.rhoSeq g y • deltaB p n ω y)) x) +
            (dat.nl g D).E x) ∧
      (∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
          ⋃ D' ∈ holes p st.labels, D'.carrier) ∨ (dat.nl g D).E x = 0) ∧
      ∀ᵐ x ∂volume.restrict D.carrier, 1 + (dat.nl g D).w x = u x

variable {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {g : ℕ}

theorem nlPG_subset : nlPG p n Pm st ω g ⊆ holes p st.labels := fun _ hD => hD.1.1.1

/-- The correction `(w, P)` of a hole vanishes with its gradients away from the `1.65`-ball. -/
private theorem nl_correction_support (hd : 0 < d) (hG : UpdResGeom p n st) {D : Hole d}
    (hD : D ∈ holes p st.labels) {out : PatchOut d} {Dw : Vec d → Vec d}
    {DP : Fin d → Fin d → Vec d → Vec d}
    (hDw : VecMemLp (2 * d : ℕ) univ Dw) (hw : HasWeakGradientOn univ out.w Dw)
    (hP : IsW1pMat (2 * d : ℕ) univ out.P DP)
    (hw0 : ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → out.w x = 0)
    (hPz : ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → out.P x = 0) :
    ∀ᵐ x ∂volume, x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
      out.w x = 0 ∧ Dw x = 0 ∧ out.P x = 0 ∧ ∀ i j, DP i j x = 0 := by
  have hR := (hG.hole D hD).2.2.1
  have h2 : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  let C := closedEBall D.rootCenter (1.65 * D.rootRadius)
  have hC : IsClosed C :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hout {x : Vec d} (hx : x ∉ C) {r : ℝ} (hr : r ≤ 1.65) :
      x ∉ eBall D.rootCenter (r * D.rootRadius) := fun h =>
    hx ((show vecEuclideanNorm (x - D.rootCenter) < r * D.rootRadius from h).le.trans
      (mul_le_mul_of_nonneg_right hr hR.le))
  have hwC : ∀ᵐ x ∂volume, x ∈ Cᶜ → out.w x = 0 :=
    hw0.mono fun x hx hxC => hx (hout hxC (by norm_num))
  have hDwL (k : Fin d) : LocallyIntegrable (fun x => Dw x k) volume := by
    have h := hDw k
    rw [Measure.restrict_univ] at h
    exact h.locallyIntegrable h2
  have hDwC := updRes_grad_ae_zero_on hC.isOpen_compl hw hDwL hwC
  have hPC : ∀ᵐ x ∂volume, x ∈ Cᶜ → out.P x = 0 :=
    hPz.mono fun x hx hxC => hx (hout hxC le_rfl)
  have hDPC (i j : Fin d) : ∀ᵐ x ∂volume, x ∈ Cᶜ → DP i j x = 0 := by
    refine updRes_grad_ae_zero_on hC.isOpen_compl (hP.2.1 i j) (fun k => ?_)
      (hPC.mono fun x hx hxC => by rw [hx hxC]; rfl)
    have h := hP.2.2 i j k
    rw [Measure.restrict_univ] at h
    exact h.locallyIntegrable h2
  filter_upwards [hwC, hDwC, hPC, ae_all_iff.mpr fun i => ae_all_iff.mpr (hDPC i)]
    with x h₁ h₂ h₃ h₄ hx
  exact ⟨h₁ hx, h₂ hx, h₃ hx, fun i j => h₄ i j hx⟩

/-- **The nonlinear corrections of one generation form an `NlFamily`.** For the generation step
`g < n - 8`, the Dirichlet solutions `u_D` of `IsUpdateData` and the clauses of `l.patch` for the
passing holes give `NlFamily` for the data `F_D = u_D ρ_g Δb_n`, together with `1 + w_D = u_D`
on `D`. -/
theorem nlFamily_of_clauses (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hdisj : ∀ D ∈ nlPG p n Pm st ω g, ∀ D' ∈ nlPG p n Pm st ω g, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)))
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hg : g < n - 8)
    (hcl : ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D) :
    ∃ (u : Hole d → Vec d → ℝ) (Dw : Hole d → Vec d → Vec d)
      (DP : Hole d → Fin d → Fin d → Vec d → Vec d),
      NlFamily p st (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g)) (nlPG p n Pm st ω g)
        (dat.nl g) (fun D x => u D x • (dat.rhoSeq g x • deltaB p n ω x)) Dw DP ∧
      ∀ D ∈ nlPG p n Pm st ω g, ∀ᵐ x ∂volume.restrict D.carrier, 1 + (dat.nl g D).w x = u D x := by
  classical
  obtain ⟨hex, -, -⟩ := hdat.2.2.2.2.2.2.2 g hg
  choose! u Du hdir hpo using hex
  choose! Dw DP hc using fun D (hD : D ∈ nlPG p n Pm st ω g) =>
    hcl D hD (u D) (Du D) (hdir D hD) (hpo D hD)
  refine ⟨u, Dw, DP, ⟨nlPG_subset, hdisj, fun D hD => ?_, fun D hD i j => ?_,
    fun D hD => (hc D hD).2.2.2.2.1, fun D hD => ?_, fun D hD => (hc D hD).2.2.2.2.2.1,
    fun D hD => (hc D hD).2.2.2.2.2.2.1⟩, fun D hD => (hc D hD).2.2.2.2.2.2.2⟩
  · exact updResBdd_of_w1p hd (hc D hD).1 (hc D hD).2.1 (hc D hD).2.2.1
  · have hP := (hc D hD).2.2.2.1
    exact updResBdd_of_w1p hd (by simpa only [Measure.restrict_univ] using hP.1 i j)
      (hP.2.2 i j) (hP.2.1 i j)
  · have hPz : ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) →
        (dat.nl g D).P x = 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hPe, _⟩ := hpo D hD
      filter_upwards [hPe] with x hx hxn
      rw [hx, indicator_of_notMem hxn]
    exact nl_correction_support (by omega) hG (nlPG_subset hD) (hc D hD).2.1 (hc D hD).2.2.1
      (hc D hD).2.2.2.1 (hc D hD).2.2.2.2.1 hPz

end IsotropicDrift.Construction

end
