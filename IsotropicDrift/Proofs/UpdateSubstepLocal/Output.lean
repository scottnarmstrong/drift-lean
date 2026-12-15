/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Reach
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Enlargement
import IsotropicDrift.Proofs.UpdateBounds.HoleCount
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.UpdateRecords.Witness

/-!
# The linear pair and the output of the update (Section 11)

`linPair_local`: the linear pair on `W` is determined by the inputs on the
`(8.1 Σ_ν s_ν + 2 r_n)`-neighbourhood of `W` (and the balls of `𝒲_1`, `𝒲_2` near the holes).
`output_local`: the pair of the last generation on `U` is determined by the inputs, `a` and
`Δb_n` on the `(8.1 Σ_ν s_ν + 170 r_n)`-neighbourhood of `U`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {σ : ℝ} {Pm Pm' : Set (Vec d)} {st st' : State d}
  {ω ω' : Realization d} {dat dat' : UpdateData d}

include F

omit F in
/-- The matrix field `P_{ν,D}` of a linear correction vanishes off `B_{1.65 r_D}(x_D)`. -/
theorem linP_support (_ : SubLocScales κ p kit) (hs : SubLocSide p kit n σ Pm st ω dat)
    {ν : ℕ} (hν : ν < nSub d) {D : Hole d} (hD : D ∈ selectedHoles p n Pm st ω) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.lin ν D).P x = 0 := by
  have hout := (hs.data.2.2.2.2.1 ν hν).2.2.2.1 D hD
  obtain ⟨-, _, _, _, _, -, -, hP, -⟩ := (Foundations.PatchA.isPatchOut_iff ..).mp hout
  filter_upwards [hP] with x hx hxB
  rw [hx, indicator_of_notMem hxB]

/-- The scalar `w_{ν,D}` of a linear correction vanishes off `B_{1.45 r_D}(x_D)`. -/
theorem linW_support (hs : SubLocSide p kit n σ Pm st ω dat) {ν : ℕ} (hν : ν < nSub d)
    {D : Hole d} (hD : D ∈ selectedHoles p n Pm st ω) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.lin ν D).w x = 0 := by
  obtain ⟨C, hC, hA⟩ := F.patchA
  have hDH : D ∈ holes p st.labels := hD.1
  have hR := F.hole_radius_pos hs.adm hDH
  obtain ⟨hDo, -, -, -⟩ := (F.geom n st hs.adm).hole D hDH
  have hp := patchHyp_of_state F.dim (p := p) hC hs.real hs.lam hs.lam_le hs.rep hs.pos hs.skew
    hs.off hDo hR (fun x hx => (hD.2.2.2 x hx).1)
  have hout := (hs.data.2.2.2.2.1 ν hν).2.2.2.1 D hD
  have hdata := ((Foundations.PatchA.isPatchOut_iff ..).mp hout).1
  obtain ⟨-, -, -, -, -, -, h, -⟩ :=
    hA n st.labels hs.adm D 0 hDH (Or.inl rfl) _ _ _ _ _ hp _ _ _ _ hdata _ hout
  exact h

/-- **One substep of the linear pair**: `ψ_ν + Σ_D w_{ν,D}` and `𝕛_ν + Σ_D P_{ν,D}` on `W` are
determined by the inputs on the `(8.1 Σ_ν s_ν + 2 r_n)`-neighbourhood of `W`. -/
theorem linTerms_local (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') {W : Set (Vec d)}
    (ha : SubLocData p n Pm Pm' st st' ω ω'
      (thicken (subLocReach p n (nSub d) + 2 * p.S.r n) W))
    (hW12 : ∀ D ∈ holes p st.labels, D.rootCenter ∈ thicken (2 * p.S.r n) W →
      ∀ j : Fin 8, (j.val = 1 ∨ j.val = 2) →
        labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st.labels j) =
          labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st'.labels j))
    {ν : ℕ} (hν : ν < nSub d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W →
      psiNu p dat n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).w x =
        psiNu p dat' n σ Pm' st' ω' ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm' st' ω', (dat'.lin ν D).w x ∧
      jjNu p kit dat n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x =
        jjNu p kit dat' n σ Pm' st' ω' ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm' st' ω', (dat'.lin ν D).P x := by
  have hr := F.r_pos n
  have hS := (F.substep_scale hs.adm ν).1
  set s := substepScale p n (ν + 1) with hsdef
  set W₁ := thicken (2 * p.S.r n) W with hW₁
  have hWW₁ : W ⊆ W₁ := subLoc_subset_thicken _ _
  have h81 : 0 ≤ 8.1 * s := mul_nonneg (by norm_num) hS.le
  have h2r : (0 : ℝ) ≤ 2 * p.S.r n := mul_nonneg (by norm_num) hr.le
  have hreach : subLocReach p n ν + 8.1 * s ≤ subLocReach p n (nSub d) := by
    rw [hsdef, ← subLocReach_succ]
    exact subLocReach_mono p n (Nat.succ_le_of_lt hν)
  have hR0 := subLocReach_nonneg p n ν
  have haV : SubLocData p n Pm Pm' st st' ω ω' (thicken (8.1 * s) W₁) := by
    refine ha.mono ((subLoc_thicken_thicken h81 h2r W).trans
      (subLoc_thicken_mono ?_ Subset.rfl))
    linarith only [hreach, hR0]
  have hfV : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ thicken (8.1 * s) W₁ →
      dat.f ν x = dat'.f ν x := by
    refine F.fNu_local hs hs' ν hν.le _ (ha.mono ?_)
    refine (subLoc_thicken_mono le_rfl (subLoc_thicken_thicken h81 h2r W)).trans
      ((subLoc_thicken_thicken hR0 (add_nonneg h81 h2r) W).trans
        (subLoc_thicken_mono ?_ Subset.rfl))
    linarith only [hreach]
  have hsub := F.substep_local hs hs' hν haV hfV
  obtain ⟨-, hjj, hae, hholes⟩ := hsub
  have rooted {s₀ : State d} (hsa : IsAdmissibleHierarchy p.S n s₀.labels) {D : Hole d}
      (hD : D ∈ holes p s₀.labels) (hN : D.rootCenter ∈ W₁) :
      (eBall D.rootCenter (1.65 * D.rootRadius) ∩ W₁).Nonempty :=
    ⟨D.rootCenter, subLoc_mem_eBall_self _
      (mul_pos (by norm_num) (F.hole_radius_pos hsa hD)), hN⟩
  have hsub' := F.substep_local hs' hs hν haV.symm
    (hfV.mono fun _ h hv => (h hv).symm)
  obtain ⟨-, -, -, hholes'⟩ := hsub'
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable (F.geom n st hs.adm)).mono fun D hD => hD.1
  have hcount' : (selectedHoles p n Pm' st' ω').Countable :=
    (holes_countable (F.geom n st' hs'.adm)).mono fun D hD => hD.1
  have hcorr : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ selectedHoles p n Pm st ω,
      D.rootCenter ∈ W₁ →
        (dat.lin ν D).w x = (dat'.lin ν D).w x ∧ (dat.lin ν D).P x = (dat'.lin ν D).P x := by
    refine (ae_ball_iff hcount).mpr fun D hD => ?_
    by_cases hN : D.rootCenter ∈ W₁
    swap
    · exact Filter.Eventually.of_forall fun _ h => absurd h hN
    obtain ⟨-, e1, -, e3⟩ := hholes D hD (rooted hs.adm hD.1 hN)
    filter_upwards [e1, e3 (hW12 D hD.1 hN)] with x h1 h2 _
    exact ⟨h1, h2⟩
  have hcorr' : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ selectedHoles p n Pm' st' ω',
      D.rootCenter ∈ W₁ →
        (dat.lin ν D).w x = (dat'.lin ν D).w x ∧ (dat.lin ν D).P x = (dat'.lin ν D).P x := by
    refine (ae_ball_iff hcount').mpr fun D hD => ?_
    by_cases hN : D.rootCenter ∈ W₁
    swap
    · exact Filter.Eventually.of_forall fun _ h => absurd h hN
    have h := (hholes' D hD (rooted hs'.adm hD.1 hN)).1
    filter_upwards [hcorr] with x hx _
    exact hx D h hN
  have hsupp : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ selectedHoles p n Pm st ω,
      (x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.lin ν D).w x = 0) ∧
      (x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.lin ν D).P x = 0) := by
    refine (ae_ball_iff hcount).mpr fun D hD => ?_
    filter_upwards [F.linW_support hs hν hD, F.linP_support hs hν hD] with x h1 h2
    exact ⟨h1, h2⟩
  have hsupp' : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ selectedHoles p n Pm' st' ω',
      (x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat'.lin ν D).w x = 0) ∧
      (x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat'.lin ν D).P x = 0) := by
    refine (ae_ball_iff hcount').mpr fun D hD => ?_
    filter_upwards [F.linW_support hs' hν hD, F.linP_support hs' hν hD] with x h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hae, hcorr, hcorr', hsupp, hsupp'] with x h1 hc hc' hsu hsu' hxW
  have near {s₀ : State d} (hsa : IsAdmissibleHierarchy p.S n s₀.labels) {D : Hole d}
      (hD : D ∈ holes p s₀.labels) (c : ℝ) (hc : c ≤ 1.65)
      (hx : x ∈ eBall D.rootCenter (c * D.rootRadius)) : D.rootCenter ∈ W₁ := by
    have h0 : vecEuclideanNorm (x - D.rootCenter) < c * D.rootRadius := hx
    have h1 := F.hole_radius_pos hsa hD
    have h2 := F.hole_radius_le hsa hD
    have h3 := mul_le_mul_of_nonneg_right hc h1.le
    refine subLoc_mem_thicken_of_euclid hxW ?_
    rw [vecEuclideanNorm_sub_comm]
    linarith only [h0, h2, h3, hr]
  have hw : (∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).w x) =
      ∑ᶠ D ∈ selectedHoles p n Pm' st' ω', (dat'.lin ν D).w x := by
    refine subLoc_finsum_mem_congr (fun D hD hne => ?_) (fun D hD hne => ?_)
    · have hxD : x ∈ eBall D.rootCenter (1.45 * D.rootRadius) := by
        by_contra h
        exact hne ((hsu D hD).1 h)
      have hN := near hs.adm hD.1 1.45 (by norm_num) hxD
      exact ⟨(hholes D hD (rooted hs.adm hD.1 hN)).1, (hc D hD hN).1.symm⟩
    · have hxD : x ∈ eBall D.rootCenter (1.45 * D.rootRadius) := by
        by_contra h
        exact hne ((hsu' D hD).1 h)
      have hN := near hs'.adm hD.1 1.45 (by norm_num) hxD
      exact ⟨(hholes' D hD (rooted hs'.adm hD.1 hN)).1, (hc' D hD hN).1⟩
  have hP : (∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x) =
      ∑ᶠ D ∈ selectedHoles p n Pm' st' ω', (dat'.lin ν D).P x := by
    refine subLoc_finsum_mem_congr (fun D hD hne => ?_) (fun D hD hne => ?_)
    · have hxD : x ∈ eBall D.rootCenter (1.65 * D.rootRadius) := by
        by_contra h
        exact hne ((hsu D hD).2 h)
      have hN := near hs.adm hD.1 1.65 le_rfl hxD
      exact ⟨(hholes D hD (rooted hs.adm hD.1 hN)).1, (hc D hD hN).2.symm⟩
    · have hxD : x ∈ eBall D.rootCenter (1.65 * D.rootRadius) := by
        by_contra h
        exact hne ((hsu' D hD).2 h)
      have hN := near hs'.adm hD.1 1.65 le_rfl hxD
      exact ⟨(hholes' D hD (rooted hs'.adm hD.1 hN)).1, (hc' D hD hN).2⟩
  rw [hw, hP, (h1 (hWW₁ hxW)).2.2.1, hjj x (hWW₁ hxW)]
  exact ⟨rfl, rfl⟩

/-- **The linear pair is local** (Section 11). -/
theorem linPair_local (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') {W : Set (Vec d)}
    (ha : SubLocData p n Pm Pm' st st' ω ω'
      (thicken (subLocReach p n (nSub d) + 2 * p.S.r n) W))
    (hh : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W → st.fields.h x = st'.fields.h x)
    (hW12 : ∀ D ∈ holes p st.labels, D.rootCenter ∈ thicken (2 * p.S.r n) W →
      ∀ j : Fin 8, (j.val = 1 ∨ j.val = 2) →
        labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st.labels j) =
          labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st'.labels j)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W →
      chiLin p dat n σ Pm st ω x = chiLin p dat' n σ Pm' st' ω' x ∧
      rhoLin p dat n σ Pm st ω x = rhoLin p dat' n σ Pm' st' ω' x ∧
      hLin p kit dat n σ Pm st ω x = hLin p kit dat' n σ Pm' st' ω' x := by
  have hterms : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ν ∈ Finset.range (nSub d), x ∈ W →
      psiNu p dat n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).w x =
        psiNu p dat' n σ Pm' st' ω' ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm' st' ω', (dat'.lin ν D).w x ∧
      jjNu p kit dat n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x =
        jjNu p kit dat' n σ Pm' st' ω' ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm' st' ω', (dat'.lin ν D).P x :=
    (ae_ball_iff (Finset.range (nSub d)).countable_toSet).mpr fun ν hν =>
      F.linTerms_local hs hs' ha hW12 (Finset.mem_range.mp hν)
  filter_upwards [hterms, hh] with x hx hhx hxW
  have hrho : st.fields.rho x = st'.fields.rho x :=
    ha.rho x (subLoc_subset_thicken _ _ hxW)
  have hchi : chiLin p dat n σ Pm st ω x = chiLin p dat' n σ Pm' st' ω' x := by
    unfold chiLin
    exact congrArg _ (Finset.sum_congr rfl fun ν hν => (hx ν hν hxW).1)
  refine ⟨hchi, ?_, ?_⟩
  · unfold rhoLin
    rw [hchi, hrho]
  · unfold hLin
    rw [hchi, hhx hxW]
    exact congrArg _ (Finset.sum_congr rfl fun ν hν => (hx ν hν hxW).2)

/-- **The output of the update is local** (Section 11): the pair of the last generation on `U`
is determined by the inputs, `a` and `Δb_n` on the
`(8.1 Σ_ν s_ν + 170 r_n)`-neighbourhood of `U`. -/
theorem output_local (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') {U : Set (Vec d)}
    (ha : SubLocData p n Pm Pm' st st' ω ω'
      (thicken (subLocReach p n (nSub d) + 170 * p.S.r n) U))
    (hh : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ thicken (subLocReach p n (nSub d) + 170 * p.S.r n) U →
        st.fields.h x = st'.fields.h x)
    (haa : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ thicken (subLocReach p n (nSub d) + 170 * p.S.r n) U → ω.a x = ω'.a x)
    (hb : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ thicken (subLocReach p n (nSub d) + 170 * p.S.r n) U →
        deltaB p n ω x = deltaB p n ω' x)
    (hpass : ∀ g < n - 8, ∀ D : Hole d, IsPassingHole p n Pm st ω D →
      holeGen p st.labels D = n - g →
      (∀ C : ℝ, 1 ≤ C → ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n st.labels 2 D ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh) ∧
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier
          (fun x => dat.rhoSeq g x • deltaB p n ω x)).toReal < 1 / 2)
    (hpass' : ∀ g < n - 8, ∀ D : Hole d, IsPassingHole p n Pm' st' ω' D →
      holeGen p st'.labels D = n - g →
      (∀ C : ℝ, 1 ≤ C → ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n st'.labels 2 D ω'.a (dat'.rhoSeq g) Dρ (dat'.hSeq g) Dh) ∧
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier
          (fun x => dat'.rhoSeq g x • deltaB p n ω' x)).toReal < 1 / 2) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U →
      dat.rhoSeq (n - 8) x = dat'.rhoSeq (n - 8) x ∧
        dat.hSeq (n - 8) x = dat'.hSeq (n - 8) x := by
  have hr := F.r_pos n
  have hT := F.r_pos (n + 1)
  have hRN := F.le_reach_substeps n
  have hκ := F.nlReach_le n
  have hκ0 := subLocNlReach_nonneg p n (n - 8)
  set R := subLocReach p n (nSub d) + 170 * p.S.r n with hR
  set Vnl := thicken (subLocNlReach p n (n - 8) + 150 * p.S.r n) U with hVnl
  have hnl0 : 0 ≤ subLocNlReach p n (n - 8) + 150 * p.S.r n :=
    add_nonneg hκ0 (mul_nonneg (by norm_num) hr.le)
  have hRN0 := subLocReach_nonneg p n (nSub d)
  have hVsub : Vnl ⊆ thicken R U := subLoc_thicken_mono
    (by linarith only [hR, hκ, hRN0, hr]) Subset.rfl
  have h2r : (0 : ℝ) ≤ 2 * p.S.r n := mul_nonneg (by norm_num) hr.le
  have haL : SubLocData p n Pm Pm' st st' ω ω'
      (thicken (subLocReach p n (nSub d) + 2 * p.S.r n) Vnl) :=
    ha.mono ((subLoc_thicken_thicken (add_nonneg hRN0 h2r) hnl0 U).trans
      (subLoc_thicken_mono (by linarith only [hR, hκ, hr]) Subset.rfl))
  -- the labels on the big neighbourhood
  have hlab : ∀ β : Label d, β.center ∈ thicken R U → (β ∈ st.labels ↔ β ∈ st'.labels) :=
    ha.labels
  have hlin := F.linPair_local hs hs' haL
    (hh.mono fun x hx hv => hx (hVsub hv)) (fun D hD hDW j _ => by
      refine F.enlargements_local_hole hs.adm hs'.adm
        (a := 2 * p.S.r n + (subLocNlReach p n (n - 8) + 150 * p.S.r n)) (R := R) (U := U)
        (add_nonneg h2r hnl0) ?_ hlab hD (subLoc_thicken_thicken h2r hnl0 U hDW) j
      linarith only [hR, hκ, hRN, hr, hT])
  have h0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Vnl →
      dat.rhoSeq 0 x = dat'.rhoSeq 0 x ∧ dat.hSeq 0 x = dat'.hSeq 0 x := by
    filter_upwards [hlin, hs.data.2.2.2.2.2.1, hs'.data.2.2.2.2.2.1, hs.data.2.2.2.2.2.2.1,
      hs'.data.2.2.2.2.2.2.1] with x h1 e1 e2 e3 e4 hx
    rw [e1, e2, e3, e4]
    exact ⟨(h1 hx).2.1, (h1 hx).2.2⟩
  refine F.nlPair_local hs hs' (ha.mono hVsub) (hb.mono fun x hx hv => hx (hVsub hv))
    (haa.mono fun x hx hv => hx (hVsub hv)) (fun D hD hDV j _ => ?_)
    (h0.mono fun x hx hv => (hx hv).1) (h0.mono fun x hx hv => (hx hv).2) hpass hpass'
    (n - 8) le_rfl U Subset.rfl
  have hDV' : D.rootCenter ∈ Vnl := hDV D.rootCenter (by
    rw [subLoc_norm_self]
    exact mul_nonneg (by norm_num) hr.le)
  refine F.enlargements_local_hole hs.adm hs'.adm
    (a := subLocNlReach p n (n - 8) + 150 * p.S.r n) (R := R) (U := U) hnl0 ?_ hlab hD hDV' j
  linarith only [hR, hκ, hRN, hr, hT]

end SubLocScales

end IsotropicDrift.Construction

end
