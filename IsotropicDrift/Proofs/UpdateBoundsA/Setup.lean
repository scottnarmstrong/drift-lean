/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Induction
public import IsotropicDrift.Proofs.UpdateBoundsA.Arith
import IsotropicDrift.Proofs.UpdateSolve.CloseOffMask
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateBoundsA.PatchOutSupport

/-!
# The set-up of Step 2 from the induction hypothesis, the update data and the inputs

Builds `NlSetup` from (H3), the ellipticity of `a`, the closeness of the linear pair
(e.upd.linbd), the recursion of `IsUpdateData` and the geometry of the holes.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem a_close_ae {p : ConstructionParams d} {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0) :
    ∀ᵐ y ∂(volume : Measure (PDE.Vec d)), OpNormLe (ω.a y - 1) (p.K.cEff / 8) := by
  filter_upwards [hω.ae_isEllipticMatrix hΛ1] with y hy
  refine opNormLe_sub_one_of_isEllipticMatrix hy hΛ (p.K.c0_le.trans (by norm_num))
    (by have := p.K.cEff_pos; positivity) ?_
  have := p.K.c0_le_cEff
  nlinarith [p.K.cEff_pos]

/-- (H3) in the two scalar forms `|ρ_n - 1| ≤ c_eff/2` and `|h_n| ≤ c_eff/2` off `𝒰_n`. -/
theorem h3_ae {p : ConstructionParams d} {n : ℕ} {st : State d} (hd : 0 < d)
    (hH3 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ removedSet p n st.labels →
      ∀ ξ : PDE.Vec d, PDE.vecEuclideanNorm (PDE.matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          PDE.vecEuclideanNorm ξ) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ removedSet p n st.labels →
      |st.fields.rho x - 1| ≤ p.K.cEff / 2 ∧ OpNormLe (st.fields.h x) (p.K.cEff / 2) := by
  filter_upwards [hH3] with x hx hxr
  have hh := hx hxr
  set C := p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1| with hC
  have hC0 : 0 ≤ C := by
    have H := (PDE.vecEuclideanNorm_nonneg _).trans (hh (PDE.basisVec (⟨0, hd⟩ : Fin d)))
    rwa [PDE.vecEuclideanNorm_basisVec, mul_one] at H
  have hpos : 0 < (2 : ℝ) ^ (-((n : ℝ) + 1)) := by positivity
  have hsize : p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) ≤ p.K.cEff / 2 := by
    have := p.K.cEff_pos
    nlinarith only [hpos, this]
  have hCe : |st.fields.rho x - 1| + C = p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) := by
    rw [hC]; ring
  exact ⟨by linarith only [hsize, hC0, hCe], OpNormLe.mono hh (by linarith only [hsize, hCe, abs_nonneg (st.fields.rho x - 1)])⟩

/-- The recursion of the nonlinear step, almost everywhere, from `IsUpdateData`. -/
theorem recur_of_data {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
    {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d}
    (hdat : IsUpdateData p kit dat n σ Pm st ω) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ g < n - 8,
      dat.rhoSeq (g + 1) x = multG p dat n Pm st ω g x * dat.rhoSeq g x ∧
        dat.hSeq (g + 1) x = multG p dat n Pm st ω g x • dat.hSeq g x +
          skewG p dat n Pm st ω g x := by
  obtain ⟨-, -, -, -, -, -, -, hgen⟩ := hdat
  rw [ae_all_iff]
  intro g
  by_cases hg : g < n - 8
  · obtain ⟨-, h1, h2⟩ := hgen g hg
    filter_upwards [h1, h2] with x hx1 hx2 _
    exact ⟨hx1, hx2⟩
  · exact Filter.Eventually.of_forall fun x hh => absurd hh hg

/-- The members of `PG g` carry an `IsPatchOut`. -/
theorem patchOut_of_data {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ}
    {σ : ℝ} {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d}
    (hdat : IsUpdateData p kit dat n σ Pm st ω) {g : ℕ} (hg : g < n - 8) {D : Hole d}
    (hD : D ∈ passSet p n Pm st ω g) :
    ∃ u : PDE.Vec d → ℝ,
      IsPatchOut p kit n st.labels 2 D
        (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g))
        (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (dat.nl g D) := by
  obtain ⟨-, -, -, -, -, -, -, hgen⟩ := hdat
  obtain ⟨hnl, -, -⟩ := hgen g hg
  obtain ⟨u, -, -, hout⟩ := hnl D hD
  exact ⟨u, hout⟩

theorem two_rpow_le {n : ℕ} (k : ℕ) :
    (2 : ℝ) ^ (-((n : ℝ) + (k : ℝ))) ≤ 1 / 2 ^ k := by
  calc (2 : ℝ) ^ (-((n : ℝ) + (k : ℝ))) ≤ (2 : ℝ) ^ (-((k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith only [this])
    _ = 1 / 2 ^ k := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

/-- The numerical inputs of `NlSetup` from the absorption inequalities. -/
theorem numeric_B_e {p : ConstructionParams d} {n : ℕ}
    (hnum : 1 ≤ p.S.bigL n ∧ p.E.cDepth ^ (n + 1) ≤ p.S.r n ^ (p.K.delta1 p.α / 10) ∧
      p.E.cDepth ^ (n + 1) * Mraw p.S n ≤ (p.K.cEff / 2) * (2 : ℝ) ^ (-((n : ℝ) + 5)) ∧
      16 * (n : ℝ) * p.S.r n ^ (-p.K.tau p.α) ≤ 1) (hd : 3 ≤ d) :
    0 ≤ p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n ∧
    16 * (n : ℝ) * (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) ≤ p.E.cDepth ^ (n + 1) * Mraw p.S n ∧
    p.E.cDepth ^ (n + 1) * Mraw p.S n ≤ p.K.cEff / 16 ∧
    2 * (p.E.cDepth ^ (n + 1) * Mraw p.S n) ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) := by
  obtain ⟨hL, -, hB, hn⟩ := hnum
  have hM := ScaleParameters.Mraw_bounds p.K hd p.S n hL
  have hr : 0 < p.S.r n ^ (-p.K.tau p.α) := Real.rpow_pos_of_pos (by
    unfold ScaleParameters.r; positivity) _
  have hΛ : 1 ≤ p.E.cDepth ^ (n + 1) := one_le_pow₀ p.E.one_le_cDepth
  have hc := p.K.cEff_pos
  have h5 : (2 : ℝ) ^ (-((n : ℝ) + 5)) ≤ 1 / 32 := by
    have h := two_rpow_le (n := n) 5
    have e : ((5 : ℕ) : ℝ) = 5 := by norm_num
    rw [e] at h
    calc _ ≤ 1 / 2 ^ 5 := h
      _ = 1 / 32 := by norm_num
  have h54 : (2 : ℝ) ^ (-((n : ℝ) + 5)) ≤ (2 : ℝ) ^ (-((n : ℝ) + 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only)
  refine ⟨(mul_pos hr hM.1).le, ?_, ?_, ?_⟩
  · calc 16 * (n : ℝ) * (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n)
        = (16 * (n : ℝ) * p.S.r n ^ (-p.K.tau p.α)) * Mraw p.S n := by ring
      _ ≤ 1 * Mraw p.S n := mul_le_mul_of_nonneg_right hn hM.1.le
      _ ≤ p.E.cDepth ^ (n + 1) * Mraw p.S n := mul_le_mul_of_nonneg_right (by linarith only [hΛ]) hM.1.le
      _ = _ := rfl
  · calc _ ≤ (p.K.cEff / 2) * (2 : ℝ) ^ (-((n : ℝ) + 5)) := hB
      _ ≤ (p.K.cEff / 2) * (1 / 32) := by gcongr
      _ ≤ p.K.cEff / 16 := by linarith only [hc]
  · calc 2 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)
        ≤ 2 * ((p.K.cEff / 2) * (2 : ℝ) ^ (-((n : ℝ) + 5))) := by gcongr
      _ = p.K.cEff * (2 : ℝ) ^ (-((n : ℝ) + 5)) := by ring
      _ ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) := by gcongr

/-- `NlSetup` from the inputs of Step 2. -/
theorem nlSetup_of_context (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d}
    (hnum : 1 ≤ p.S.bigL n ∧ p.E.cDepth ^ (n + 1) ≤ p.S.r n ^ (p.K.delta1 p.α / 10) ∧
      p.E.cDepth ^ (n + 1) * Mraw p.S n ≤ (p.K.cEff / 2) * (2 : ℝ) ^ (-((n : ℝ) + 5)) ∧
      16 * (n : ℝ) * p.S.r n ^ (-p.K.tau p.α) ≤ 1)
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hρ : ∀ x, 0 < st.fields.rho x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ removedSet p n st.labels →
      ∀ ξ : PDE.Vec d, PDE.vecEuclideanNorm (PDE.matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          PDE.vecEuclideanNorm ξ)
    (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hlin : (∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
        |chiLin p dat n σ Pm st ω x - 1| ≤ 1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)) ∧
      ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
        x ∉ holeUnion p st ∩ dilatedSet p n st.labels 2 →
          OpNormLe (hLin p kit dat n σ Pm st ω x - chiLin p dat n σ Pm st ω x • st.fields.h x)
            (1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)))
    (hcount : (holes p st.labels).Countable)
    (hdisj : ∀ D ∈ holes p st.labels, ∀ D' ∈ holes p st.labels, D ≠ D' →
      holeGen p st.labels D = holeGen p st.labels D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius)) (eBall D'.rootCenter (1.8 * D'.rootRadius)))
    (hearl : ∀ D ∈ holes p st.labels, ∀ D' ∈ holes p st.labels, D' ≠ D →
      holeGen p st.labels D ≤ holeGen p st.labels D' →
      Disjoint D'.carrier (eBall D.rootCenter (2.2 * D.rootRadius)))
    (hrem : removedSet p n st.labels = dilatedSet p n st.labels 0)
    (hw02 : dilatedSet p n st.labels 0 ⊆ dilatedSet p n st.labels 2)
    (hw24 : dilatedSet p n st.labels 2 ⊆ dilatedSet p n st.labels 4)
    (hscal : ∀ (tr : ℕ) (D : Hole d), D ∈ holes p st.labels →
      ∀ (c : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ)
        (Dv ξ : PDE.Vec d → PDE.Vec d) (out : PatchOut d),
        IsPatchOut p kit n st.labels tr D c F v Dv ξ out →
        ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → out.w x = 0) :
    NlSetup p dat n Pm st ω (p.E.cDepth ^ (n + 1) * Mraw p.S n)
      (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) := by
  obtain ⟨he, hne, hB, hB2⟩ := numeric_B_e hnum hd
  have hd0 : 0 < d := by omega
  obtain ⟨-, -, -, -, -, hr0, hh0, -⟩ := id hdat
  have hr0' : chiG dat st 0 =ᵐ[volume] chiLin p dat n σ Pm st ω := by
    filter_upwards [hr0] with x hx
    unfold chiG rhoLin at *
    rw [hx]
    have := (hρ x).ne'
    field_simp
  refine ⟨he, hne, hB, hB2, hρ, ?_, a_close_ae hω hΛ1 hΛ, ?_, ?_, ?_, hcount, hdisj, hearl,
    hw02, hw24, ?_, ?_⟩
  · filter_upwards [h3_ae hd0 hH3] with x hx hx0
    exact hx (by rwa [hrem])
  · filter_upwards [hlin.1, hr0'] with x hx hx'
    rw [hx']
    linarith only [hx]
  · filter_upwards [hlin.2, hr0', hh0] with x hx hx' hx'' hxn
    have := hx hxn
    unfold jjG
    rw [hx', hx'']
    exact this.mono (by linarith only)
  · exact recur_of_data hdat
  · intro g hg D hD
    obtain ⟨u, hout⟩ := patchOut_of_data hdat hg hD
    exact hscal 2 D (passSet_subset_holes g hD) _ _ _ _ _ _ hout
  · intro g hg D hD
    obtain ⟨u, hout⟩ := patchOut_of_data hdat hg hD
    exact hout.P_support

end IsotropicDrift.Construction

end
