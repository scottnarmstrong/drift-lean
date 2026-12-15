/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Data
public import IsotropicDrift.Proofs.UpdateSubstepLocal.PatchLocal
import IsotropicDrift.Proofs.UpdateLocality.DirichletCongr
import IsotropicDrift.Proofs.UpdateSubstepLocal.Weak
import IsotropicDrift.Proofs.UpdateSubstepLocal.Trials
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The nonlinear correction at a passing hole (Section 11)

The nonlinear correction at a passing hole `D` is determined by `Δb_n`, `a` and the current
pair `(ρ_g, h_g)` on `B_{1.8 r_D}(x_D)`.

The premises of `l.patch`(b) at the passing holes ("Passing holes", Section 11) enter as
explicit hypotheses, for both realizations.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations.PatchA

variable {d : ℕ}

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {σ : ℝ} {Pm Pm' : Set (Vec d)} {st st' : State d}
  {ω ω' : Realization d} {dat dat' : UpdateData d} {V : Set (Vec d)}

include F

/-- A passing hole of one run, near which the inputs and `Δb_n` agree, is a passing hole of
the other run, of the same generation. -/
theorem passingHole_transfer (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') (ha : SubLocData p n Pm Pm' st st' ω ω' V)
    (hb : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → deltaB p n ω x = deltaB p n ω' x)
    {D : Hole d} (hD : IsPassingHole p n Pm st ω D)
    (hV : ∀ y, vecEuclideanNorm (y - D.rootCenter) ≤ 6 * p.S.r n → y ∈ V) :
    IsPassingHole p n Pm' st' ω' D ∧ holeGen p st.labels D = holeGen p st'.labels D := by
  have hr := F.r_pos n
  have hDH : D ∈ holes p st.labels := hD.1.1
  have hsub : D.carrier ⊆ V := fun y hy => by
    have h1 : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius :=
      F.hole_subset_ball hs.adm hDH hy
    have h2 := F.hole_radius_le hs.adm hDH
    exact hV y (by linarith only [h1, h2, hr])
  have hDm : MeasurableSet D.carrier := (((F.geom n st hs.adm).hole D hDH).1).measurableSet
  refine ⟨⟨F.selectedHoles_transfer hs hs' ha (D := D) hD.1 hV, ?_⟩,
    F.holeGen_transfer hs.adm hs'.adm hDH (ha.labelsAt hV) le_rfl⟩
  have h : vecAvgLpNorm (2 * d : ℕ) D.carrier (fun x => st.fields.rho x • deltaB p n ω x) =
      vecAvgLpNorm (2 * d : ℕ) D.carrier (fun x => st'.fields.rho x • deltaB p n ω' x) := by
    refine subLoc_vecAvgLpNorm_congr ((ae_restrict_iff' hDm).mpr ?_)
    filter_upwards [hb] with x hx hxD
    rw [ha.rho x (hsub hxD), hx (hsub hxD)]
  rw [← h]
  exact hD.2

/-- `ρ_g Δb_n ∈ L^{2d}(D)` for a continuous `ρ_g`. -/
theorem subLoc_nlFlux_memLp (hs : SubLocSide p kit n σ Pm st ω dat) {D : Hole d}
    (hDH : D ∈ holes p st.labels) {ρ : Vec d → ℝ} (hρ : Continuous ρ) :
    VecMemLp (2 * d : ℕ) D.carrier (fun x => ρ x • deltaB p n ω x) := by
  have hr := F.r_pos n
  have hR := F.hole_radius_pos hs.adm hDH
  have h2 : 0 < 1.01 * D.rootRadius := by positivity
  have hK := Foundations.HarnackCore.eBall_closure_compact D.rootCenter h2
  have hsub : D.carrier ⊆ closure (eBall D.rootCenter (1.01 * D.rootRadius)) :=
    (F.hole_subset_ball hs.adm hDH).trans subset_closure
  intro i
  have hb : MemLp (fun x => deltaB p n ω x i) (2 * d : ℕ)
      (volume.restrict (closure (eBall D.rootCenter (1.01 * D.rootRadius)))) :=
    (hs.real.2.2 (p.S.m (n + 1)) _ hK i).sub (hs.real.2.2 (p.S.m n) _ hK i)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  have hprod : MemLp (fun x => ρ x * deltaB p n ω x i) (2 * d : ℕ)
      (volume.restrict (closure (eBall D.rootCenter (1.01 * D.rootRadius)))) := by
    refine hb.of_le_mul (c := C) (hρ.aestronglyMeasurable.mul hb.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  exact hprod.mono_measure (Measure.restrict_mono hsub le_rfl)

/-- **The nonlinear correction at a passing hole** (Section 11) is determined by `Δb_n`, `a`
and the current pair on `B_{1.8 r_D}(x_D)`. -/
theorem nlHole_local (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') (ha : SubLocData p n Pm Pm' st st' ω ω' V)
    (hb : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → deltaB p n ω x = deltaB p n ω' x)
    (haa : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → ω.a x = ω'.a x)
    {g : ℕ} (hg : g < n - 8) {D : Hole d} (hD : IsPassingHole p n Pm st ω D)
    (hgen : holeGen p st.labels D = n - g)
    (hV : ∀ y, vecEuclideanNorm (y - D.rootCenter) ≤ 130 * p.S.r n → y ∈ V)
    (hρ : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall D.rootCenter (1.8 * D.rootRadius) → dat.rhoSeq g x = dat'.rhoSeq g x)
    (hh : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall D.rootCenter (1.8 * D.rootRadius) → dat.hSeq g x = dat'.hSeq g x)
    (hpatch : ∀ C : ℝ, 1 ≤ C → ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
      PatchHyp p C n st.labels 2 D ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh)
    (hsmall : p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
      (vecLpNorm (2 * d : ℕ) D.carrier
        (fun x => dat.rhoSeq g x • deltaB p n ω x)).toReal < 1 / 2) :
    IsPassingHole p n Pm' st' ω' D ∧ holeGen p st'.labels D = n - g ∧
      (dat.nl g D).w =ᵐ[volume] (dat'.nl g D).w ∧
      ((∀ j : Fin 8, (j.val = 3 ∨ j.val = 4) →
        labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st.labels j) =
          labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st'.labels j)) →
        (dat.nl g D).P =ᵐ[volume] (dat'.nl g D).P) := by
  have hr := F.r_pos n
  have hDH : D ∈ holes p st.labels := hD.1.1
  have hR := F.hole_radius_pos hs.adm hDH
  have hRr := F.hole_radius_le hs.adm hDH
  obtain ⟨hD', hgen'⟩ := F.passingHole_transfer hs hs' ha hb hD
    fun y hy => hV y (hy.trans (by linarith only [hr]))
  have hgen'' : holeGen p st'.labels D = n - g := hgen' ▸ hgen
  have hBV : ∀ x ∈ eBall D.rootCenter (1.8 * D.rootRadius), x ∈ V := fun x hx => by
    have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.8 * D.rootRadius := hx
    exact hV x (by linarith only [h1, hRr, hr])
  have hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) := fun x hx => by
    have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius :=
      F.hole_subset_ball hs.adm hDH hx
    change vecEuclideanNorm (x - D.rootCenter) < 1.8 * D.rootRadius
    linarith only [h1, hR]
  have hDm : MeasurableSet D.carrier := (((F.geom n st hs.adm).hole D hDH).1).measurableSet
  have hBm : MeasurableSet (eBall D.rootCenter (1.8 * D.rootRadius)) :=
    (eBall_isOpen _ _).measurableSet
  obtain ⟨u, Du, hdir, hout⟩ := (hs.data.2.2.2.2.2.2.2 g hg).1 D ⟨hD, hgen⟩
  obtain ⟨u', Du', hdir', hout'⟩ := (hs'.data.2.2.2.2.2.2.2 g hg).1 D ⟨hD', hgen''⟩
  have hc : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ eBall D.rootCenter (1.8 * D.rootRadius) →
      gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x =
        gaugedCoeff ω'.a (dat'.rhoSeq g) (dat'.hSeq g) x := by
    filter_upwards [haa, hρ, hh] with x h1 h2 h3 hx
    unfold gaugedCoeff
    rw [h1 (hBV x hx), h2 hx, h3 hx]
  have hv : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ D.carrier →
      dat.rhoSeq g x • deltaB p n ω x = dat'.rhoSeq g x • deltaB p n ω' x := by
    filter_upwards [hb, hρ] with x h1 h2 hx
    rw [h1 (hBV x (hDB hx)), h2 (hDB hx)]
  -- the second solution solves the first problem
  have htr : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x).transpose)
      (vecIndicator D.carrier (fun x => u' x • (dat.rhoSeq g x • deltaB p n ω x)))
      (fun _ => 0) (fun _ => 1) (fun _ => 0) u' Du' := by
    refine (isDirichletSolution_congr
      (A' := fun x => (gaugedCoeff ω'.a (dat'.rhoSeq g) (dat'.hSeq g) x).transpose)
      (F' := vecIndicator D.carrier (fun x => u' x • (dat'.rhoSeq g x • deltaB p n ω' x)))
      ?_ ?_ (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl)).2 hdir'
    · filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hBm] with x hx hxB
      rw [hx hxB]
    · filter_upwards [ae_restrict_of_ae hv] with x hx
      unfold vecIndicator
      by_cases hxD : x ∈ D.carrier
      · rw [ite_eq_left hxD, ite_eq_left hxD]
        dsimp only
        rw [hx hxD]
      · rw [ite_eq_right hxD, ite_eq_right hxD]
  obtain ⟨C, hC, huniq⟩ := F.nlUnique
  obtain ⟨Dρ, Dh, hp⟩ := hpatch C hC
  have hρc : Continuous (dat.rhoSeq g) := hp.2.2.2.1
  have huu := (huniq n st.labels hs.adm D 2 hDH (Or.inr rfl) _ _ _ _ _ hp
    (fun x => dat.rhoSeq g x • deltaB p n ω x) (F.subLoc_nlFlux_memLp hs hDH hρc) hsmall
    u u' Du Du' hdir htr).1
  have X := F.patchCtx C hC n _ hs.adm D hDH 2 (Or.inr rfl) _ _ _ _ _ hp
  have hF : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ D.carrier →
      u x • (dat.rhoSeq g x • deltaB p n ω x) =
        u' x • (dat'.rhoSeq g x • deltaB p n ω' x) := by
    filter_upwards [hv, (ae_restrict_iff' hBm).mp huu] with x h1 h2 hx
    rw [h1 hx, h2 (hDB hx)]
  have hlab : SubLocLabels st.labels st'.labels D.rootCenter (130 * p.S.r n) := ha.labelsAt hV
  obtain ⟨e1, -, e3⟩ := F.patchOut_local X hs.adm hs'.adm (Or.inr rfl) hlab hc hF
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hout hout'
  exact ⟨hD', hgen'', e1, fun hW => e3 fun j hj => hW j hj⟩

/-- The scalar correction at a passing hole vanishes off `B_{1.45 r_D}(x_D)`. -/
theorem nl_w_support (hs : SubLocSide p kit n σ Pm st ω dat) {g : ℕ} (hg : g < n - 8)
    {D : Hole d} (hD : IsPassingHole p n Pm st ω D) (hgen : holeGen p st.labels D = n - g)
    (hpatch : ∀ C : ℝ, 1 ≤ C → ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
      PatchHyp p C n st.labels 2 D ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.nl g D).w x = 0 := by
  obtain ⟨C, hC, hA⟩ := F.patchA
  obtain ⟨Dρ, Dh, hp⟩ := hpatch C hC
  obtain ⟨u, Du, -, hout⟩ := (hs.data.2.2.2.2.2.2.2 g hg).1 D ⟨hD, hgen⟩
  have hdata := ((isPatchOut_iff ..).mp hout).1
  obtain ⟨-, -, -, -, -, -, h, -⟩ :=
    hA n st.labels hs.adm D 2 hD.1.1 (Or.inr rfl) _ _ _ _ _ hp _ _ _ _ hdata _ hout
  exact h

omit F in
/-- The matrix correction at a passing hole vanishes off `B_{1.65 r_D}(x_D)`. -/
theorem nl_P_support (_ : SubLocScales κ p kit) (hs : SubLocSide p kit n σ Pm st ω dat)
    {g : ℕ} (hg : g < n - 8)
    {D : Hole d} (hD : IsPassingHole p n Pm st ω D) (hgen : holeGen p st.labels D = n - g) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).P x = 0 := by
  obtain ⟨u, Du, -, hout⟩ := (hs.data.2.2.2.2.2.2.2 g hg).1 D ⟨hD, hgen⟩
  obtain ⟨-, _, _, _, _, -, -, hP, -⟩ := (isPatchOut_iff ..).mp hout
  filter_upwards [hP] with x hx hxB
  rw [hx, indicator_of_notMem hxB]

end SubLocScales

end IsotropicDrift.Construction

end
