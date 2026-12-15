/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
public import IsotropicDrift.Proofs.UpdateMeasPatch.ActiveUnion
import IsotropicDrift.Foundations.MeasFields.DirichletDomains
import IsotropicDrift.Proofs.UpdateMeasGeometry.Families
import IsotropicDrift.Proofs.UpdateMeasGeometry.OpenSets
import IsotropicDrift.Proofs.UpdateMeasGeometry.Averages
import IsotropicDrift.Proofs.UpdateMeasPatch.LiftField
import IsotropicDrift.Proofs.UpdateMeasPatch.SweepField

/-!
# The sweep potential for the prescribed union of `l.patch` is a measurable random field

In `l.patch` the sweep `Θ[J]` is taken for the family of the components of `U'` in the hole `D`
(Section 11).  The Borel clause of `p.sweep` concerns the canonical union of the active
components of the data.  With the activator `Z` of `ActiveUnion.lean`, which is a measurable random
field when the balls are listed measurably, the canonical union of `Z` and, on the events of a
countable cover of the parameter space, of `J + m Z` is the prescribed union, and by linearity
`Θ[J] = Θ[J + m Z] - m Θ[Z]` a.e. on `B`.  Hence `1_B Θ[J]` is a measurable random matrix field
(Section 11).
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasGeometry

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A listed configuration of balls is measurable for the σ-algebra of ball configurations. -/
theorem measurable_ballsSigma_of_listing {Bs : Ω → Set (Label d)} (h : HasMeasListing Bs) :
    Measurable[mΩ, ballsSigma] Bs := by
  have hle : (ballsSigma : MeasurableSpace (Set (Label d))) ≤ configSigma (Label d) :=
    iSup_le fun S => le_iSup₂ (f := fun (E : Set (Label d)) (_ : MeasurableSet E) =>
      MeasurableSpace.comap (fun C : Set (Label d) => (C ∩ E).encard) inferInstance) S.1 S.2
  exact h.measurable_configSigma.mono le_rfl hle

/-- **The activator is a measurable random field.** -/
theorem measVecField_activator {i0 i1 : Fin d} {Us : Ω → Set (Label d)}
    {D : Ω → Set (PDE.Vec d)} (hUs : HasMeasListing Us)
    (hD : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ D q.1})
    (hcont : ∀ ω, Continuous (activator i0 i1 (Us ω) (D ω))) :
    HasMeasListing (fun ω => activatorBalls (Us ω) (D ω)) ∧
      MeasVecField (fun ω x => activator i0 i1 (Us ω) (D ω) x) := by
  have hF : HasMeasListing (fun ω => activatorBalls (Us ω) (D ω)) := by
    refine hUs.filter (P := fun ω γ => γ.center ∈ D ω ∧ 0 < γ.radius) ?_
    have h1 : Measurable fun r : Ω × Label d => (r.1, r.2.center) :=
      measurable_fst.prodMk (measurable_labelCenter.comp measurable_snd)
    exact (h1 hD).inter (measurableSet_lt measurable_const
      (measurable_labelRadius.comp measurable_snd))
  refine ⟨hF, ?_⟩
  have hm : Measurable fun q : Ω × PDE.Vec d => activator i0 i1 (Us q.1) (D q.1) q.2 := by
    refine hF.measurable_finsum (φ := fun q : Ω × PDE.Vec d => q.1) measurable_fst
      (g := fun q γ => actCurl i0 i1 (actBump γ.center γ.radius) q.2) ?_
    exact measurable_actCurl_actBump (measurable_labelCenter.comp measurable_snd)
      (measurable_labelRadius.comp measurable_snd)
      (measurable_snd.comp measurable_fst) i0 i1
  refine MeasVecField.of_hasMeasVersion (HasMeasVersion.of_measurable hm) fun ω i => ?_
  exact ((continuous_apply i).comp (hcont ω)).locallyIntegrable

/-- A measurable random vector field restricted to a subfamily of parameters. -/
theorem MeasVecField.restrictParam {g : Ω → PDE.Vec d → PDE.Vec d} (hg : MeasVecField g)
    (P : Set Ω) : MeasVecField (fun ω : P => g ω) :=
  fun i => MeasField.restrictParam (hg i) P

/-- **The cut-off sweep potential of `l.patch` is a measurable random matrix field.** -/
theorem measMatField_sweepPrescribed (hd : 3 ≤ d) {κ : KitConstants d}
    {p : ConstructionParams d} {kit : Kit d}
    (hSweep : SweepSpec κ p kit.sweepQ kit.sweepTheta) (hstand : κ.Standing p) {n : ℕ}
    {Us Vs : Ω → Set (Label d)} (hUs : HasMeasListing Us) (hVs : HasMeasListing Vs)
    {x₀ : Ω → PDE.Vec d} (hx₀ : Measurable x₀) {ρ : Ω → ℝ} (hρ : Measurable ρ)
    (hρpos : ∀ ω, 0 < ρ ω) {J : Ω → PDE.Vec d → PDE.Vec d} (hJ : MeasVecField J)
    {D : Ω → Set (PDE.Vec d)} (hD : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ D q.1})
    (hpair : ∀ ω, IsIncreasingPairBalls p n (Us ω) (Vs ω))
    (hUV : ∀ ω, ballsSet (Us ω) ⊆ ballsSet (Vs ω))
    (hsplit : ∀ ω, ∀ x ∈ ballsSet (Vs ω), connectedComponentIn (ballsSet (Vs ω)) x ⊆ D ω ∨
      Disjoint (connectedComponentIn (ballsSet (Vs ω)) x) (D ω))
    (hDB : ∀ ω, closure (D ω) ⊆ eBall (x₀ ω) (ρ ω))
    (hnest : ∀ ω, ∀ β ∈ Vs ω, ∃ γ ∈ Us ω, 0 < γ.radius ∧
      eBall γ.center γ.radius ⊆ eBall β.center β.radius)
    (hfin : ∀ ω, (activatorBalls (Us ω) (D ω)).Finite)
    (hin : ∀ ω, SweepInput (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward
      (holeUnionA (Vs ω) (D ω)) (J ω)) :
    MeasMatField (fun ω x => (eBall (x₀ ω) (ρ ω)).indicator
      (kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward
        (holeUnionA (Vs ω) (D ω)) (J ω)) x) := by
  classical
  have hd0 : 0 < d := by omega
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have hi : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
  set Z : Ω → PDE.Vec d → PDE.Vec d := fun ω => activator i0 i1 (Us ω) (D ω) with hZdef
  have hact := fun ω => activator_facts (x₀ := x₀ ω) (ρ := ρ ω) hi (hρpos ω) (hUV ω)
    (hsplit ω) (hDB ω) (hnest ω) (hfin ω)
  obtain ⟨hF, hZm⟩ := measVecField_activator (i0 := i0) (i1 := i1) hUs hD
    (fun ω => (hact ω).2.1)
  -- the activator vanishes off `D`
  have hZ0 : ∀ ω, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      x ∈ ballsSet (Us ω) → x ∉ D ω → Z ω x = 0 := fun ω =>
    Filter.Eventually.of_forall fun x _ hx => (hact ω).2.2.2.1 x hx
  have hZin : ∀ ω, SweepInput (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward
      (holeUnionA (Vs ω) (D ω)) (Z ω) := fun ω =>
    sweepInput_of_setting (hsplit ω) (hDB ω) (hact ω).1 (hZ0 ω)
  have hJ0 := fun ω => ae_eq_zero_of_sweepInput (hUV ω) (hin ω)
  have haem : ∀ ω (W : PDE.Vec d → PDE.Vec d),
      SweepSetting (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward W → AEMeasurable W volume := by
    intro ω W hW
    refine AEMeasurable.of_eval fun i => ?_
    have h := (hW.2.1 i).aestronglyMeasurable
    change AEStronglyMeasurable (fun x => W x i) (volume.restrict univ) at h
    rw [Measure.restrict_univ] at h
    exact h.aemeasurable
  have hZAU : ∀ ω, activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward (Z ω) =
      holeUnionA (Vs ω) (D ω) := by
    intro ω
    refine activeUnion_eq_holeUnionA hd0 (hsplit ω) (hDB ω) (haem ω _ (hact ω).1) (hZ0 ω)
      fun x hx hxD hae => ?_
    obtain ⟨γ, hγ, hce⟩ := (hact ω).2.2.2.2.2 x hx hxD
    obtain ⟨N, hN, hNpos, hNZ⟩ := (hact ω).2.2.2.2.1 γ hγ
    refine hNpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hae] with z hz hzN
    exact hNZ z hzN (hz (hce ▸ hN hzN))
  -- the events on which `J + m Z` activates every component
  set W : ℕ → Ω → PDE.Vec d → PDE.Vec d := fun m ω x => J ω x + (m : ℝ) • Z ω x with hWdef
  have hWm : ∀ m : ℕ, MeasVecField (W m) := fun m =>
    hJ.add (hZm.param_smul measurable_const)
  set A : Ω × Label d → Set (PDE.Vec d) := fun s => ballsSet (Us s.1) ∩
    connectedComponentIn (ballsSet (Vs s.1)) s.2.center with hAdef
  have hA : MeasurableSet {q : (Ω × Label d) × PDE.Vec d | q.2 ∈ A q.1} := by
    have h1 := ((hasBallListing_ballsSet hUs).comp (φ := Prod.fst (β := Label d))
      measurable_fst).measurableSet_graph
    have h2 := (((hasBallListing_ballsSet hVs).comp (φ := Prod.fst (β := Label d))
      measurable_fst).component (y := fun s : Ω × Label d => s.2.center)
      (measurable_labelCenter.comp measurable_snd)).measurableSet_graph
    exact h1.inter h2
  set E : ℕ → Set Ω := fun m => {ω | ∀ γ ∈ activatorBalls (Us ω) (D ω),
    ¬ ∀ᵐ z ∂(volume : Measure (PDE.Vec d)), z ∈ A (ω, γ) → W m ω z = 0} with hEdef
  have hE : ∀ m, MeasurableSet (E m) := by
    intro m
    have hS : HasMeasVersion volume (fun (s : Ω × Label d) x => ∑ i, (W m s.1 x i) ^ 2) := by
      obtain ⟨G, hG, hGW⟩ := (hWm m).hasMeasVersion
      refine ⟨fun q => ∑ i, (G (q.1.1, q.2) i) ^ 2, ?_, fun s => ?_⟩
      · refine Finset.measurable_sum _ fun i _ => ?_
        exact ((measurable_pi_apply i).comp (hG.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).pow_const 2
      · filter_upwards [hGW s.1] with x hx
        rw [hx]
    have h0 := measurableSet_ae_eq_zero_random hS hA
    have hiff : ∀ s : Ω × Label d,
        (∀ᵐ x ∂volume.restrict (A s), ∑ i, (W m s.1 x i) ^ 2 = 0) ↔
          ∀ᵐ z ∂(volume : Measure (PDE.Vec d)), z ∈ A s → W m s.1 z = 0 := by
      intro s
      have hAm : MeasurableSet (A s) := hA.preimage (measurable_prodMk_left (x := s))
      rw [ae_restrict_iff' hAm]
      refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
      refine imp_congr_right fun _ => ?_
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
      simp only [Finset.mem_univ, true_imp_iff, pow_eq_zero_iff two_ne_zero, funext_iff,
        Pi.zero_apply]
    have hP : MeasurableSet {r : Ω × Label d |
        ¬ ∀ᵐ z ∂(volume : Measure (PDE.Vec d)), z ∈ A (r.1, r.2) → W m r.1 z = 0} := by
      have h : {r : Ω × Label d |
          ¬ ∀ᵐ z ∂(volume : Measure (PDE.Vec d)), z ∈ A (r.1, r.2) → W m r.1 z = 0} =
          {s | ∀ᵐ x ∂volume.restrict (A s), ∑ i, (W m s.1 x i) ^ 2 = 0}ᶜ := by
        ext s
        exact not_congr (hiff s).symm
      rw [h]
      exact h0.compl
    exact hF.measurableSet_forall (φ := fun ω => ω) measurable_id
      (P := fun ω γ => ¬ ∀ᵐ z ∂(volume : Measure (PDE.Vec d)),
        z ∈ A (ω, γ) → W m ω z = 0) hP
  have hcover : ∀ ω, ∃ m, ω ∈ E m := by
    intro ω
    obtain ⟨m, hm⟩ := exists_nat_not_ae_eq_zero (hfin ω)
      (A := fun γ => A (ω, γ)) (J := J ω) (Z := Z ω) (hact ω).2.2.2.2.1
    exact ⟨m, hm⟩
  -- the properties of `J + m Z` on the event `E m`
  have hWin : ∀ (m : ℕ) ω, SweepInput (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward
      (holeUnionA (Vs ω) (D ω)) (W m ω) := by
    intro m ω
    have hJs := (hin ω).1
    have hZs := (hact ω).1
    refine sweepInput_of_setting (hsplit ω) (hDB ω) ⟨hρpos ω, fun i => ?_, ?_, ?_⟩ ?_
    · exact (hJs.2.1 i).add ((hZs.2.1 i).const_smul (m : ℝ))
    · refine ⟨?_, fun φ hφ hφc hφs => ?_⟩
      · exact hJs.2.2.1.1.add (hZs.2.2.1.1.smul (m : ℝ))
      · have h1 : ∫ x in (univ : Set (PDE.Vec d)),
            PDE.vecDot (J ω x) (fun i => fderiv ℝ φ x (PDE.basisVec i)) = 0 :=
          hJs.2.2.1.2 φ hφ hφc hφs
        have h2 : ∫ x in (univ : Set (PDE.Vec d)),
            PDE.vecDot (Z ω x) (fun i => fderiv ℝ φ x (PDE.basisVec i)) = 0 :=
          hZs.2.2.1.2 φ hφ hφc hφs
        have hint : ∀ V : PDE.Vec d → PDE.Vec d,
            LocallyIntegrableOn V univ volume →
            Integrable (fun x => PDE.vecDot (V x) (fun i => fderiv ℝ φ x (PDE.basisVec i)))
              (volume.restrict univ) := by
          intro V hV
          rw [Measure.restrict_univ]
          unfold PDE.vecDot
          refine integrable_finsetSum _ fun i _ => ?_
          have hVi : LocallyIntegrable (fun x => V x i) volume := fun x => by
            have h := hV x (mem_univ x)
            rw [nhdsWithin_univ] at h
            obtain ⟨s, hs, hi⟩ := h
            exact ⟨s, hs, (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin d => ℝ) i).integrable_comp hi⟩
          have hc : Continuous fun x => fderiv ℝ φ x (PDE.basisVec i) :=
            (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
          have hcs : HasCompactSupport fun x => fderiv ℝ φ x (PDE.basisVec i) :=
            hφc.fderiv_apply ℝ _
          simpa only [smul_eq_mul, mul_comm] using
            hVi.integrable_smul_left_of_hasCompactSupport hc hcs
        have he : (fun x => PDE.vecDot (W m ω x)
            (fun i => fderiv ℝ φ x (PDE.basisVec i))) = fun x =>
            PDE.vecDot (J ω x) (fun i => fderiv ℝ φ x (PDE.basisVec i)) +
              (m : ℝ) * PDE.vecDot (Z ω x) (fun i => fderiv ℝ φ x (PDE.basisVec i)) := by
          funext x
          simp only [hWdef, PDE.vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        change ∫ x in (univ : Set (PDE.Vec d)),
          PDE.vecDot (W m ω x) (fun i => fderiv ℝ φ x (PDE.basisVec i)) = 0
        rw [he, integral_add (hint _ hJs.2.2.1.1) ((hint _ hZs.2.2.1.1).const_mul _),
          integral_const_mul, h1, h2, mul_zero, add_zero]
    · filter_upwards [hJs.2.2.2, hZs.2.2.2] with x h1 h2 hx
      change J ω x + (m : ℝ) • Z ω x = 0
      rw [h1 hx, show Z ω x = 0 from h2 hx, smul_zero, add_zero]
    · filter_upwards [hJ0 ω, hZ0 ω] with x h1 h2 hU hx
      change J ω x + (m : ℝ) • Z ω x = 0
      rw [h1 hU hx, h2 hU hx, smul_zero, add_zero]
  have hWAU : ∀ (m : ℕ) ω, ω ∈ E m →
      activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward (W m ω) =
        holeUnionA (Vs ω) (D ω) := by
    intro m ω hω
    refine activeUnion_eq_holeUnionA hd0 (hsplit ω) (hDB ω)
      (haem ω _ (hWin m ω).1) ?_ fun x hx hxD hae => ?_
    · filter_upwards [hJ0 ω, hZ0 ω] with x h1 h2 hU hx
      change J ω x + (m : ℝ) • Z ω x = 0
      rw [h1 hU hx, h2 hU hx, smul_zero, add_zero]
    · obtain ⟨γ, hγ, hce⟩ := (hact ω).2.2.2.2.2 x hx hxD
      refine hω γ hγ ?_
      filter_upwards [hae] with z hz hzA
      exact hz (by simpa only [hAdef, hce] using hzA)
  -- `Θ[Z]`
  have hUm := measurable_ballsSigma_of_listing hUs
  have hVm := measurable_ballsSigma_of_listing hVs
  have hPZ : MeasMatField (fun ω x => (eBall (x₀ ω) (ρ ω)).indicator
      (kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward
        (holeUnionA (Vs ω) (D ω)) (Z ω)) x) := by
    have h := measMatField_sweepActive hSweep hstand (n := n) hUm hVm hx₀ hρ (J := Z) hZm
      hpair (fun ω => (hZAU ω).symm ▸ hZin ω)
    simpa only [hZAU] using h
  have hPW : ∀ m : ℕ, MeasMatField (fun (ω : E m) x => (eBall (x₀ ω) (ρ ω)).indicator
      (kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward
        (holeUnionA (Vs ω) (D ω)) (W m ω)) x) := by
    intro m
    have h := measMatField_sweepActive (Ω := E m) hSweep hstand (n := n)
      (Us := fun ω => Us ω.1) (Vs := fun ω => Vs ω.1)
      (hUm.comp measurable_subtype_coe) (hVm.comp measurable_subtype_coe)
      (x₀ := fun ω => x₀ ω.1) (hx₀.comp measurable_subtype_coe) (ρ := fun ω => ρ ω.1)
      (hρ.comp measurable_subtype_coe) (J := fun ω => W m ω.1)
      (MeasVecField.restrictParam (hWm m) (E m)) (fun ω => hpair ω.1)
      (fun ω => (hWAU m ω.1 ω.2).symm ▸ hWin m ω.1)
    refine MeasMatField.congr h fun ω => Filter.Eventually.of_forall fun x => ?_
    simp only [hWAU m ω.1 ω.2]
  -- glue, entry by entry
  intro i j
  have hentry : ∀ (M : Ω → PDE.Vec d → PDE.Mat d), MeasMatField M →
      HasMeasVersion volume (fun ω x => M ω x i j) := fun M hM => (hM i j).hasMeasVersion
  have hmain : HasMeasVersion volume (fun ω x => (eBall (x₀ ω) (ρ ω)).indicator
      (kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward
        (holeUnionA (Vs ω) (D ω)) (J ω)) x i j) := by
    refine HasMeasVersion.of_param_cover hE hcover fun m => ?_
    have h := (hPW m i j).hasMeasVersion.sub
      ((HasMeasVersion.of_param (α := PDE.Vec d) (μ := volume)
        (c := fun _ : E m => (m : ℝ)) measurable_const).mul ((hentry _ hPZ).subtype (E m)))
    refine h.congr fun ω => ?_
    have hlin := (((hSweep hstand n).1 (Us ω.1) (Vs ω.1) (hpair ω.1) (x₀ ω.1) (ρ ω.1)
      SweepDomain.outward (holeUnionA (Vs ω.1) (D ω.1))).2.1 (J ω.1) (Z ω.1) (m : ℝ)
        (hin ω.1) (hZin ω.1)).2
    have hB : MeasurableSet (eBall (x₀ ω.1) (ρ ω.1)) :=
      (actEBall_isOpen _ _).measurableSet
    filter_upwards [(ae_restrict_iff' hB).1 hlin] with x hx
    change (eBall (x₀ ω.1) (ρ ω.1)).indicator
          (kit.sweepTheta n (Us ω.1) (Vs ω.1) (x₀ ω.1) (ρ ω.1) SweepDomain.outward
            (holeUnionA (Vs ω.1) (D ω.1)) (W m ω.1)) x i j -
        (m : ℝ) * (eBall (x₀ ω.1) (ρ ω.1)).indicator
          (kit.sweepTheta n (Us ω.1) (Vs ω.1) (x₀ ω.1) (ρ ω.1) SweepDomain.outward
            (holeUnionA (Vs ω.1) (D ω.1)) (Z ω.1)) x i j =
        (eBall (x₀ ω.1) (ρ ω.1)).indicator
          (kit.sweepTheta n (Us ω.1) (Vs ω.1) (x₀ ω.1) (ρ ω.1) SweepDomain.outward
            (holeUnionA (Vs ω.1) (D ω.1)) (J ω.1)) x i j
    by_cases hxB : x ∈ eBall (x₀ ω.1) (ρ ω.1)
    · simp only [indicator_of_mem hxB]
      have h1 : kit.sweepTheta n (Us ω.1) (Vs ω.1) (x₀ ω.1) (ρ ω.1) SweepDomain.outward
          (holeUnionA (Vs ω.1) (D ω.1)) (W m ω.1) x =
          kit.sweepTheta n (Us ω.1) (Vs ω.1) (x₀ ω.1) (ρ ω.1) SweepDomain.outward
            (holeUnionA (Vs ω.1) (D ω.1)) (J ω.1) x +
          (m : ℝ) • kit.sweepTheta n (Us ω.1) (Vs ω.1) (x₀ ω.1) (ρ ω.1) SweepDomain.outward
            (holeUnionA (Vs ω.1) (D ω.1)) (Z ω.1) x := hx hxB
      rw [h1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_right]
    · simp only [indicator_of_notMem hxB, Matrix.zero_apply, mul_zero, sub_zero]
  refine MeasField.of_hasMeasVersion hmain fun ω => ?_
  have hB : MeasurableSet (eBall (x₀ ω) (ρ ω)) := (actEBall_isOpen _ _).measurableSet
  have h := ((integrableOn_sweepTheta hSweep hstand (hpair ω) (hin ω) i j).integrable_indicator
    hB).locallyIntegrable
  convert h using 1
  funext x
  beta_reduce
  by_cases hx : x ∈ eBall (x₀ ω) (ρ ω)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rfl

end IsotropicDrift.Proofs.UpdateMeasPatch

end
