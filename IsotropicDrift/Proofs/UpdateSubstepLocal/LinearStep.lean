/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Currents
public import IsotropicDrift.Proofs.UpdateSubstepLocal.PatchLocal
import IsotropicDrift.Proofs.UpdateSubstepLocal.Weak
import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateBounds.HoleCount
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient

/-!
# Substep `ν`: the linear corrections and `f_{ν+1}` (Section 11)

At two realizations whose inputs and `f_ν` agree within `8.1 S` of a point `w`, `S = s_{ν+1}`:
at a selected hole `D` rooted within `.01 S` of `w` the data `(v, ∇v, ξ)` and the corrections
`w_{ν,D}`, `𝓔_{ν,D}` agree (and `P_{ν,D}` if the balls of `𝒲_1`, `𝒲_2` near `D` agree), and
`f_{ν+1}` agrees on `B_{.005 S}(w)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- Two finite sums over sets agree if the nonzero terms are the same. -/
theorem subLoc_finsum_mem_congr {ι M : Type*} [AddCommMonoid M] {A A' : Set ι} {f g : ι → M}
    (h1 : ∀ j ∈ A, f j ≠ 0 → j ∈ A' ∧ g j = f j)
    (h2 : ∀ j ∈ A', g j ≠ 0 → j ∈ A ∧ f j = g j) :
    ∑ᶠ j ∈ A, f j = ∑ᶠ j ∈ A', g j := by
  classical
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun j => ?_
  by_cases hf : j ∈ A ∧ f j ≠ 0
  · obtain ⟨hj, hg⟩ := h1 j hf.1 hf.2
    rw [indicator_of_mem hf.1, indicator_of_mem hj, hg]
  by_cases hg : j ∈ A' ∧ g j ≠ 0
  · obtain ⟨hj, hfg⟩ := h2 j hg.1 hg.2
    rw [indicator_of_mem hj, indicator_of_mem hg.1, hfg]
  have e1 : A.indicator f j = 0 := by
    by_cases hj : j ∈ A
    · rw [indicator_of_mem hj]
      exact not_not.mp fun h => hf ⟨hj, h⟩
    · exact indicator_of_notMem hj f
  have e2 : A'.indicator g j = 0 := by
    by_cases hj : j ∈ A'
    · rw [indicator_of_mem hj]
      exact not_not.mp fun h => hg ⟨hj, h⟩
    · exact indicator_of_notMem hj g
  rw [e1, e2]

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {σ : ℝ} {Pm Pm' : Set (Vec d)} {st st' : State d}
  {ω ω' : Realization d} {dat dat' : UpdateData d} {V : Set (Vec d)} {ν : ℕ} {w : Vec d}

include F

/-- Off the closed ball of radius `1.39 b_i` the cutoff `λ_i` and its weak gradient vanish. -/
theorem lamAnn_vanishes {s : State d} (hs : IsAdmissibleHierarchy p.S n s.labels)
    {i : Label d} (hi : i ∈ oldRoots p s) {de : Vec d → Vec d}
    (hL : VecMemLp ⊤ univ de) (hde : HasWeakGradientOn univ (lamAnn p s i) de) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      1.39 * i.radius < vecEuclideanNorm (x - i.center) → lamAnn p s i x = 0 ∧ de x = 0 := by
  have hsupp := ((F.geom n s hs).root i hi).2.2
  have hzero (x : Vec d) (hx : 1.39 * i.radius < vecEuclideanNorm (x - i.center)) :
      lamAnn p s i x = 0 := by
    have h0 : annularRamp p s i x = 0 := by
      by_contra h
      have h1 : vecEuclideanNorm (x - i.center) < 1.39 * i.radius :=
        hsupp (subset_tsupport _ h)
      linarith only [h1, hx]
    unfold lamAnn
    rw [h0, zero_mul]
  have hO : IsOpen {x : Vec d | 1.39 * i.radius < vecEuclideanNorm (x - i.center)} :=
    isOpen_lt continuous_const
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
  have hloc (j : Fin d) : LocallyIntegrable (fun x => de x j) volume := by
    have h1 : MemLp (fun x => de x j) ⊤ volume := by
      have := hL j
      rwa [Measure.restrict_univ] at this
    exact h1.locallyIntegrable le_top
  have h := updRes_grad_ae_zero_on hO hde hloc
    (Filter.Eventually.of_forall fun x hx => hzero x hx)
  filter_upwards [h] with x hx hxi
  exact ⟨hzero x hxi, hx hxi⟩

/-- **The data `(v, ∇v, ξ)` of the linear correction** at a hole rooted within `.01 S` of `w`
agree (Section 11). -/
theorem linData_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {D : Hole d}
    (hD : vecEuclideanNorm (D.rootCenter - w) ≤ 0.01 * substepScale p n (ν + 1)) :
    vLin p dat n σ Pm st ω ν D =ᵐ[volume] vLin p dat' n σ Pm' st' ω' ν D ∧
      dvLin p dat n σ Pm st ω ν D =ᵐ[volume] dvLin p dat' n σ Pm' st' ω' ν D ∧
      xiLin p kit dat n σ Pm st ω ν D =ᵐ[volume] xiLin p kit dat' n σ Pm' st' ω' ν D := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  set S := substepScale p n (ν + 1) with hSdef
  have heta (z : Fin d → ℤ) : etaPart st S z D.rootCenter = etaPart st' S z D.rootCenter :=
    F.etaPart_eq_near h (hD.trans_lt (by linarith only [hS])) z
  -- the lattice points which contribute
  have hnear (z : Fin d → ℤ) (h0 : etaPart st S z D.rootCenter ≠ 0) :
      vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * S := by
    have h1 : vecEuclideanNorm (D.rootCenter - latticePoint z) < 1.02 * S :=
      F.latticePoint_near_of_etaPart_ne h.side.adm (ν := ν) h0
    have h2 := subLoc_euclid_tri (latticePoint z) D.rootCenter w
    rw [vecEuclideanNorm_sub_comm (latticePoint z) D.rootCenter] at h2
    linarith only [h1, h2, hD, hS]
  have hInd (z : Fin d → ℤ) (hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * S) :
      annInHole p st S z D = annInHole p st' S z D := by
    have hI : annIndex p st S z = annIndex p st' S z :=
      F.annIndex_eq h.side.adm h.side'.adm (M := 4.5 * S)
        (h.labelsAt hz (by linarith only [hS, hSdef])) (by linarith only [hSr, hr, hS])
    unfold annInHole
    rw [hI]
  -- the pointwise agreement of the terms
  have key (z : Fin d → ℤ) : ∀ᵐ x ∂(volume : Measure (Vec d)),
      vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * S → ∀ i ∈ annInHole p st S z D,
        lamAnn p st i x * (trialPhi p dat n σ Pm st ω ν z x -
              meanPhiAnn p dat n σ Pm st ω ν z i) =
            lamAnn p st' i x * (trialPhi p dat' n σ Pm' st' ω' ν z x -
              meanPhiAnn p dat' n σ Pm' st' ω' ν z i) ∧
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
                dat.dlam i x + lamAnn p st i x • trialDPhi p dat n σ Pm st ω ν z x =
            (trialPhi p dat' n σ Pm' st' ω' ν z x -
                meanPhiAnn p dat' n σ Pm' st' ω' ν z i) • dat'.dlam i x +
              lamAnn p st' i x • trialDPhi p dat' n σ Pm' st' ω' ν z x ∧
          liftZI p kit dat n σ Pm st ω ν z i x -
              (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
                matTVec (st.coeff ω x) (dat.dlam i x) =
            liftZI p kit dat' n σ Pm' st' ω' ν z i x -
              (trialPhi p dat' n σ Pm' st' ω' ν z x -
                meanPhiAnn p dat' n σ Pm' st' ω' ν z i) •
                  matTVec (st'.coeff ω' x) (dat'.dlam i x) := by
    by_cases hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * S
    swap
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' hz
    have hfin : (annInHole p st S z D).Finite :=
      ((F.geom n st h.side.adm).index_finite S z).subset fun _ h => h.1
    have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ annInHole p st S z D,
        liftZI p kit dat n σ Pm st ω ν z i x = liftZI p kit dat' n σ Pm' st' ω' ν z i x ∧
        (x ∈ eBall (latticePoint z) (4.5 * S) → dat.dlam i x = dat'.dlam i x) ∧
        (1.39 * i.radius < vecEuclideanNorm (x - i.center) →
          lamAnn p st i x = 0 ∧ dat.dlam i x = 0) ∧
        (1.39 * i.radius < vecEuclideanNorm (x - i.center) →
          lamAnn p st' i x = 0 ∧ dat'.dlam i x = 0) := by
      refine (ae_ball_iff hfin.countable).mpr fun i hi => ?_
      have hi' : i ∈ annInHole p st' S z D := hInd z hz ▸ hi
      have hr1 := hi.1.1
      have hr2 := hi'.1.1
      filter_upwards [F.liftZI_ae h hz hi.1, F.dlam_ae h hz hr1 hr2,
        F.lamAnn_vanishes h.side.adm hr1 (h.side.data.2.2.1 i hr1).1
          (h.side.data.2.2.1 i hr1).2,
        F.lamAnn_vanishes h.side'.adm hr2 (h.side'.data.2.2.1 i hr2).1
          (h.side'.data.2.2.1 i hr2).2] with x e1 e2 e3 e4
      exact ⟨e1, e2, e3, e4⟩
    filter_upwards [hall, F.trialFields_ae h hz, h.agree.coeff] with x hx hq hc _ i hi
    obtain ⟨e1, e2, e3, e4⟩ := hx i hi
    have hipos := (F.rootRadius n st h.side.adm i hi.1.1).1
    have hir := (F.rootRadius n st h.side.adm i hi.1.1).2.2
    have hic := (subLoc_annIndex_geometry hi.1 hipos).1
    have hmean := F.meanPhiAnn_eq h hz hi.1
    by_cases hx4 : vecEuclideanNorm (x - latticePoint z) < 4.5 * S
    · have h6 : vecEuclideanNorm (x - latticePoint z) < 6 * S := by linarith only [hx4, hS]
      have hxw := subLoc_euclid_tri x (latticePoint z) w
      have hlab : SubLocLabels st.labels st'.labels x (40 * p.S.r n) :=
        h.labelsAt (R := 6.58 * S) (by linarith only [hx4, hxw, hz])
          (by linarith only [hSr, hr, hS, hSdef])
      have hlam := F.lamAnn_eq h.side.adm h.side'.adm hlab hipos hir
      have hxV : x ∈ V :=
        h.mem (R := 8.1 * S) (by linarith only [h6, hxw, hz, hS]) (by rw [hSdef])
      obtain ⟨q1, q2, -⟩ := hq h6
      refine ⟨?_, ?_, ?_⟩
      · rw [hlam, q1, hmean]
      · rw [hlam, q1, q2, hmean, e2 hx4]
      · rw [e1, q1, hmean, hc hxV, e2 hx4]
    · have hfar : 1.39 * i.radius < vecEuclideanNorm (x - i.center) := by
        have h1 := subLoc_euclid_tri x i.center (latticePoint z)
        linarith only [h1, hic, not_lt.mp hx4, hir, hSr, hr, hS]
      obtain ⟨z1, d1⟩ := e3 hfar
      obtain ⟨z2, d2⟩ := e4 hfar
      have m0 (A : Mat d) : matTVec A 0 = 0 := Matrix.mulVec_zero _
      refine ⟨?_, ?_, ?_⟩
      · rw [z1, z2, zero_mul, zero_mul]
      · rw [z1, z2, d1, d2, smul_zero, zero_smul, smul_zero, zero_smul]
      · rw [e1, d1, d2, m0, m0, smul_zero, smul_zero]
  have hkey := ae_all_iff.mpr key
  refine ⟨?_, ?_, ?_⟩
  all_goals
    filter_upwards [hkey] with x hx
    first
      | unfold vLin
      | unfold dvLin
      | unfold xiLin
    rw [← hSdef]
    refine finsum_congr fun z => ?_
    rw [← heta z]
    by_cases h0 : etaPart st S z D.rootCenter = 0
    · rw [h0]
      simp only [zero_mul, zero_smul]
    have hz := hnear z h0
    rw [← hInd z hz]
  · exact congrArg _ (finsum_mem_congr rfl fun i hi => (hx z hz i hi).1)
  · exact congrArg _ (finsum_mem_congr rfl fun i hi => (hx z hz i hi).2.1)
  · exact congrArg _ (finsum_mem_congr rfl fun i hi => (hx z hz i hi).2.2)

/-- **The linear corrections** (Section 11): at a selected hole rooted within `.01 S` of `w`
the two runs select the hole and have the same `w_{ν,D}` and `𝓔_{ν,D}`; they have the same
`P_{ν,D}` if the balls of `𝒲_1`, `𝒲_2` meeting `B_{1.65 r_D}(x_D)` agree. -/
theorem linCorr_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {D : Hole d} (hDs : D ∈ selectedHoles p n Pm st ω)
    (hD : vecEuclideanNorm (D.rootCenter - w) ≤ 0.01 * substepScale p n (ν + 1)) :
    D ∈ selectedHoles p n Pm' st' ω' ∧
      (dat.lin ν D).w =ᵐ[volume] (dat'.lin ν D).w ∧
      (dat.lin ν D).E =ᵐ[volume] (dat'.lin ν D).E ∧
      ((∀ j : Fin 8, (j.val = 1 ∨ j.val = 2) →
        labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st.labels j) =
          labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st'.labels j)) →
        (dat.lin ν D).P =ᵐ[volume] (dat'.lin ν D).P) := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  have hDH : D ∈ holes p st.labels := hDs.1
  have hR := F.hole_radius_pos h.side.adm hDH
  have hRr := F.hole_radius_le h.side.adm hDH
  have hDs' : D ∈ selectedHoles p n Pm' st' ω' :=
    F.selectedHoles_transfer h.side h.side' h.agree hDs fun y hy => by
      have h1 := subLoc_euclid_tri y D.rootCenter w
      exact h.ball y (by linarith only [h1, hy, hD, hSr, hr, hS])
  obtain ⟨hDo, -, -, -⟩ := (F.geom n st h.side.adm).hole D hDH
  have hp := patchHyp_of_state F.dim (p := p) (C := 1) le_rfl h.side.real h.side.lam
    h.side.lam_le h.side.rep h.side.pos h.side.skew h.side.off hDo hR
    (fun x hx => (hDs.2.2.2 x hx).1)
  have X := F.patchCtx 1 le_rfl n _ h.side.adm D hDH 0 (Or.inl rfl) _ _ _ _ _ hp
  have hlab : SubLocLabels st.labels st'.labels D.rootCenter (130 * p.S.r n) :=
    h.labelsAt hD (by linarith only [hSr, hr, hS])
  obtain ⟨hv, hdv, hxi⟩ := F.linData_ae h hD
  have hc : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall D.rootCenter (1.8 * D.rootRadius) → st.coeff ω x = st'.coeff ω' x := by
    filter_upwards [h.agree.coeff] with x hx hxB
    have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.8 * D.rootRadius := hxB
    have h2 := subLoc_euclid_tri x D.rootCenter w
    exact hx (h.mem (R := 8.1 * substepScale p n (ν + 1))
      (by linarith only [h1, h2, hD, hRr, hSr, hr, hS]) le_rfl)
  have hg : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ D.carrier →
      gNu p kit dat n σ Pm st ω ν x = gNu p kit dat' n σ Pm' st' ω' ν x := by
    filter_upwards [F.gNu_ae h] with x hx hxD
    have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius :=
      F.hole_subset_ball h.side.adm hDH hxD
    have h2 := subLoc_euclid_tri x D.rootCenter w
    exact hx (show vecEuclideanNorm (x - w) < 0.02 * substepScale p n (ν + 1) by
      linarith only [h1, h2, hD, hRr, hSr, hr, hS])
  have hout := (h.side.data.2.2.2.2.1 ν h.lt).2.2.2.1 D hDs
  have hout' := (h.side'.data.2.2.2.2.1 ν h.lt).2.2.2.1 D hDs'
  obtain ⟨e1, e2, e3⟩ := F.patchOut_local X h.side.adm h.side'.adm (Or.inl rfl) hlab hc hg hv
    hdv hxi hout hout'
  exact ⟨hDs', e1, e2, fun hW => e3 fun j hj => hW j hj⟩

/-- The errors `𝓔_{ν,D}` of the linear corrections vanish off `B_{1.65 r_D}(x_D)`. -/
theorem linError_support (hs : SubLocSide p kit n σ Pm st ω dat) {ν : ℕ} (hν : ν < nSub d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ selectedHoles p n Pm st ω,
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.lin ν D).E x = 0 := by
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable (F.geom n st hs.adm)).mono fun D hD => hD.1
  refine (ae_ball_iff hcount).mpr fun D hD => ?_
  obtain ⟨C, hC, hA⟩ := F.patchA
  have hDH : D ∈ holes p st.labels := hD.1
  have hR := F.hole_radius_pos hs.adm hDH
  obtain ⟨hDo, -, -, -⟩ := (F.geom n st hs.adm).hole D hDH
  have hp := patchHyp_of_state F.dim (p := p) hC hs.real hs.lam hs.lam_le hs.rep hs.pos hs.skew
    hs.off hDo hR (fun x hx => (hD.2.2.2 x hx).1)
  have hout := (hs.data.2.2.2.2.1 ν hν).2.2.2.1 D hD
  have hdata := ((Foundations.PatchA.isPatchOut_iff ..).mp hout).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hE⟩ :=
    hA n st.labels hs.adm D 0 hDH (Or.inl rfl) _ _ _ _ _ hp _ _ _ _ hdata _ hout
  filter_upwards [hE] with x hx hxB
  rcases hx with hx | hx
  · exact absurd hx.1 hxB
  · exact hx

/-- **`f_{ν+1}`** agrees a.e. on `B_{.005 S}(w)` (Section 11: substep `ν` adds the reach
`8.1 s_{ν+1}`). -/
theorem fNext_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall w (0.005 * substepScale p n (ν + 1)) → dat.f (ν + 1) x = dat'.f (ν + 1) x := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  set S := substepScale p n (ν + 1) with hSdef
  have hcap : ∀ z : Fin d → ℤ, vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * S →
      capTheta p dat n σ Pm st ω ν z = capTheta p dat' n σ Pm' st' ω' ν z :=
    fun z hz => F.capTheta_eq h hz
  have hcount : (holes p st.labels ∪ holes p st'.labels).Countable :=
    (holes_countable (F.geom n st h.side.adm)).union
      (holes_countable (F.geom n st' h.side'.adm))
  have hE : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ holes p st.labels ∪ holes p st'.labels,
      vecEuclideanNorm (D.rootCenter - w) ≤ 0.01 * S →
        (D ∈ selectedHoles p n Pm st ω ↔ D ∈ selectedHoles p n Pm' st' ω') ∧
        (D ∈ selectedHoles p n Pm st ω → (dat.lin ν D).E x = (dat'.lin ν D).E x) := by
    refine (ae_ball_iff hcount).mpr fun D _ => ?_
    by_cases hD : vecEuclideanNorm (D.rootCenter - w) ≤ 0.01 * S
    swap
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' hD
    have hiff : D ∈ selectedHoles p n Pm st ω ↔ D ∈ selectedHoles p n Pm' st' ω' :=
      ⟨fun hs => (F.linCorr_ae h hs hD).1, fun hs => (F.linCorr_ae h.symm hs hD).1⟩
    by_cases hs : D ∈ selectedHoles p n Pm st ω
    · filter_upwards [(F.linCorr_ae h hs hD).2.2.1] with x hx _
      exact ⟨hiff, fun _ => hx⟩
    · exact Filter.Eventually.of_forall fun _ _ => ⟨hiff, fun h' => absurd h' hs⟩
  have hf0 := (h.side.data.2.2.2.2.1 ν h.lt).2.2.2.2
  have hf1 := (h.side'.data.2.2.2.2.1 ν h.lt).2.2.2.2
  filter_upwards [hf0, hf1, F.gNu_ae h, h.f, hE, F.linError_support h.side h.lt,
    F.linError_support h.side' h.lt] with x h0 h1 hg hf hEx hs hs' hxB
  have hxw : vecEuclideanNorm (x - w) < 0.005 * S := hxB
  have hxV : x ∈ V :=
    h.mem (R := 8.1 * S) (by linarith only [hxw, hS]) (by rw [hSdef])
  have hsum : (∑ᶠ z : Fin d → ℤ, etaPart st S z x * capTheta p dat n σ Pm st ω ν z) =
      ∑ᶠ z : Fin d → ℤ, etaPart st' S z x * capTheta p dat' n σ Pm' st' ω' ν z := by
    refine finsum_congr fun z => ?_
    rw [← F.etaPart_eq_near h (hxw.trans_le (by linarith only [hS, hSdef])) z, ← hSdef]
    by_cases hz0 : etaPart st S z x = 0
    · rw [hz0, zero_mul, zero_mul]
    have hxz : vecEuclideanNorm (x - latticePoint z) < 1.02 * S :=
      F.latticePoint_near_of_etaPart_ne h.side.adm (ν := ν) hz0
    have h1 := subLoc_euclid_tri (latticePoint z) x w
    rw [vecEuclideanNorm_sub_comm (latticePoint z) x] at h1
    rw [hcap z (by linarith only [h1, hxz, hxw, hS])]
  have hcorr : (∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x) =
      ∑ᶠ D ∈ selectedHoles p n Pm' st' ω', (dat'.lin ν D).E x := by
    -- a hole carrying `x` is rooted near `w`
    have near {s : State d} (hsa : IsAdmissibleHierarchy p.S n s.labels) {D : Hole d}
        (hD : D ∈ holes p s.labels) (hx : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)) :
        vecEuclideanNorm (D.rootCenter - w) ≤ 0.01 * S := by
      have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius := hx
      have h2 := F.hole_radius_le hsa hD
      have h3 := subLoc_euclid_tri D.rootCenter x w
      rw [vecEuclideanNorm_sub_comm D.rootCenter x] at h3
      linarith only [h1, h2, h3, hxw, hSr, hr, hS]
    refine subLoc_finsum_mem_congr (fun D hD hne => ?_) (fun D hD hne => ?_)
    · have hxD : x ∈ eBall D.rootCenter (1.65 * D.rootRadius) := by
        by_contra hc
        exact hne (hs D hD hc)
      have h1 := hEx D (Or.inl hD.1) (near h.side.adm hD.1 hxD)
      exact ⟨h1.1.mp hD, (h1.2 hD).symm⟩
    · have hxD : x ∈ eBall D.rootCenter (1.65 * D.rootRadius) := by
        by_contra hc
        exact hne (hs' D hD hc)
      have h1 := hEx D (Or.inr hD.1) (near h.side'.adm hD.1 hxD)
      have hD0 := h1.1.mpr hD
      exact ⟨hD0, h1.2 hD0⟩
  have hmem : x ∈ (Pm ∪ holeUnion p st)ᶜ ↔ x ∈ (Pm' ∪ holeUnion p st')ᶜ :=
    not_congr (or_congr (h.agree.mask x hxV) (h.agree.holeU x hxV))
  have hgx := hg (show vecEuclideanNorm (x - w) < 0.02 * S by linarith only [hxw, hS])
  rw [h0, h1]
  unfold vecIndicator
  by_cases hm : x ∈ (Pm ∪ holeUnion p st)ᶜ
  · rw [ite_eq_left hm, ite_eq_left (hmem.mp hm)]
    dsimp only
    rw [← hSdef, hsum, hf hxV, hgx, hcorr]
  · rw [ite_eq_right hm, ite_eq_right (fun h' => hm (hmem.mpr h'))]

end SubLocScales

end IsotropicDrift.Construction

end
