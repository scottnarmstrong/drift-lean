/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateResidual.Geometry
public import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import IsotropicDrift.Foundations.UpdateKernel.Skew
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.PartitionLipschitz
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Sobolev.Ch4.Lipschitz
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Supports of the update data and the weak gradient of `ψ_ν`

The vanishing of `∇η_z`, `∇λ_i` and `𝐰_{zi}` away from their supports (Section 11), and the
product-rule weak gradient of `ψ_ν = Σ_z η_z 𝒲φ_z` used in Step 1 of `p.update`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- Almost-everywhere support facts for the data of substep `ν`. -/
structure UpdResAE (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) : Prop where
  eta_continuous : ∀ z : Fin d → ℤ, Continuous (etaPart st (substepScale p n (ν + 1)) z)
  deta_far : ∀ᵐ x ∂volume, ∀ z : Fin d → ℤ,
    x ∉ closedEBall (latticePoint z) (1.02 * substepScale p n (ν + 1)) → dat.deta ν z x = 0
  deta_hole : ∀ D ∈ holes p st.labels, ∀ᵐ x ∂volume, x ∈ D.carrier →
    ∀ z : Fin d → ℤ, dat.deta ν z x = 0
  far : ∀ᵐ x ∂volume, ∀ z : Fin d → ℤ,
    ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      x ∉ closedEBall i.center (1.7 * i.radius) →
        dat.dlam i x = 0 ∧ liftZI p kit dat n σ Pm st ω ν z i x = 0

private theorem updRes_isClosed_closedEBall (x : Vec d) (r : ℝ) : IsClosed (closedEBall x r) :=
  isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem updRes_isCompact_closedEBall (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (closedEBall x r) := by
  have : closedEBall x r = euclideanClosedBall x r :=
    Set.ext fun _ => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm
  rw [this]
  exact isCompact_euclideanClosedBall x hr

private theorem updRes_finite_volume_eBall (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    IsFiniteMeasure (volume.restrict (eBall x r)) :=
  isFiniteMeasure_restrict.mpr
    (((measure_mono fun y (hy : vecEuclideanNorm (y - x) < r) =>
      (show y ∈ closedEBall x r from hy.le)).trans_lt
      (updRes_isCompact_closedEBall x hr).measure_lt_top).ne)

/-- Only finitely many lattice balls of one radius meet a compact set. -/
theorem updRes_finite_lattice {K : Set (Vec d)} (hK : IsCompact K) (r : ℝ) :
    ∃ t : Finset (Fin d → ℤ), ∀ z : Fin d → ℤ, ∀ x ∈ K,
      vecEuclideanNorm (x - latticePoint z) ≤ r → z ∈ t := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈C + r⌉) ⌈C + r⌉,
    fun z x hx hz => Fintype.mem_piFinset.mpr fun j => ?_⟩
  have h₁ : |x j - (z j : ℝ)| ≤ r :=
    ((norm_le_pi_norm (x - latticePoint z) j).trans
      (norm_le_vecEuclideanNorm (x - latticePoint z))).trans hz
  have h₂ : |x j| ≤ C := (norm_le_pi_norm x j).trans (hC x hx)
  have h₃ : |(z j : ℝ)| ≤ (⌈C + r⌉ : ℝ) := by
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (Int.le_ceil (C + r))
    · linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
    · linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2]
  have h₄ : |z j| ≤ ⌈C + r⌉ := by exact_mod_cast h₃
  exact Finset.mem_Icc.mpr (abs_le.mp h₄)

/-- The geometry and the support facts follow from the hypotheses of the update. -/
theorem updRes_setup (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      UpdResGeom p n st ∧ ∀ ν < nSub d, UpdResAE p kit dat n σ Pm st ω ν := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (updRes_geometry hd)
    (ForHierarchyScales.and (etaPart_eucLip hd)
    (ForHierarchyScales.and (update_lift_clearDomain hd) (oldRoots_clearHyp hd))))
  intro K α T ⟨hgeo, hlip, hdom, hclear⟩ κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hKit hstand hH hdat hq
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hG : UpdResGeom p n st := hgeo E η Λ n st hH
  refine ⟨hG, fun ν hν => ?_⟩
  let S := substepScale p n (ν + 1)
  obtain ⟨hS1, hSr, hcap⟩ := hG.scale ν
  have hS : 0 < S := hG.scale_pos ν
  have hdeta := hdat.2.2.2.1 ν hν
  have hdlam := hdat.2.2.1
  obtain ⟨L, hL, hLip⟩ := hlip n st S hH hS1 hSr hcap
  have hdetaLoc (z : Fin d → ℤ) (j : Fin d) :
      LocallyIntegrable (fun x => dat.deta ν z x j) volume := by
    have h := (hdeta z).1 j
    rw [Measure.restrict_univ] at h
    exact h.locallyIntegrable le_top
  refine ⟨fun z => (hLip z).continuous hL, ?_, fun D hD => ?_, ?_⟩
  · refine ae_all_iff.mpr fun z => ?_
    exact updRes_grad_ae_zero_on (updRes_isClosed_closedEBall _ _).isOpen_compl (hdeta z).2
      (hdetaLoc z) (Eventually.of_forall fun x hx => hG.eta_eq_zero ν z fun h =>
        hx (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).le)
  · have h (z : Fin d → ℤ) : ∀ᵐ x ∂volume, x ∈ D.carrier → dat.deta ν z x = 0 :=
      updRes_grad_ae_zero_of_const_on (hG.hole D hD).1 (hdeta z).2 (hdetaLoc z)
        (fun x hx => hG.eta_const hD S z hx)
    filter_upwards [ae_all_iff.mpr h] with x hx hxD z
    exact hx z hxD
  · refine ae_all_iff.mpr fun z => ?_
    refine (eventually_all_finite (hG.index_finite S z)).mpr fun i hi => ?_
    have hir := (hG.root i hi.1).1
    have hlamLoc (j : Fin d) : LocallyIntegrable (fun x => dat.dlam i x j) volume := by
      have h := (hdlam i hi.1).1 j
      rw [Measure.restrict_univ] at h
      exact h.locallyIntegrable le_top
    have h₁ : ∀ᵐ x ∂volume, x ∈ (closedEBall i.center (1.7 * i.radius))ᶜ →
        dat.dlam i x = 0 :=
      updRes_grad_ae_zero_on (updRes_isClosed_closedEBall _ _).isOpen_compl (hdlam i hi.1).2
        hlamLoc (Eventually.of_forall fun x hx => hG.lamAnn_eq_zero hi.1 hx)
    have htrial := ((hdat.2.2.2.2.1 ν hν).1 z).1
    have hg := hdom n st hH p dat σ Pm ω ν z i hi hir (hdlam i hi.1).1 (hdlam i hi.1).2
      (hq ν hν z) htrial
    have hCl := hclear E η Λ n st hH i hi.1
    obtain ⟨_, _, ⟨C, _, hC, hwS⟩, _⟩ :=
      (hKit hstand n _ (oldBalls_isFixedObstacleBalls p n st hH) _ _ _ hCl).1 _ hg
    filter_upwards [h₁, hwS] with x hx hxS hxo
    refine ⟨hx hxo, hxS fun hc => hxo ?_⟩
    have h := (hC hc).2
    exact (show vecEuclideanNorm (x - i.center) < 1.62 * i.radius from h).le.trans
      (by linarith only [hir])

/-- The product-rule gradient of `η_z 𝒲φ_z`. -/
noncomputable def updResGradTerm (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ)
    (x : Vec d) : Vec d :=
  (trialPhi p dat n σ Pm st ω ν z x -
      ∑ᶠ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
        lamAnn p st i x * (trialPhi p dat n σ Pm st ω ν z x -
          meanPhiAnn p dat n σ Pm st ω ν z i)) • dat.deta ν z x +
    etaPart st (substepScale p n (ν + 1)) z x •
      (trialDPhi p dat n σ Pm st ω ν z x -
        ∑ᶠ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
          (lamAnn p st i x • trialDPhi p dat n σ Pm st ω ν z x +
            (trialPhi p dat n σ Pm st ω ν z x -
              meanPhiAnn p dat n σ Pm st ω ν z i) • dat.dlam i x))

/-- The weak gradient of `ψ_ν` given by the product rule. -/
noncomputable def updResGradPsi (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (x : Vec d) :
    Vec d :=
  ∑ᶠ z : Fin d → ℤ, updResGradTerm p dat n σ Pm st ω ν z x

variable {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

private theorem updRes_etaTerm (hG : UpdResGeom p n st)
    (hA : UpdResAE p kit dat n σ Pm st ω ν) (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hν : ν < nSub d) (z : Fin d → ℤ) :
    UpdResH1
      (fun x => etaPart st (substepScale p n (ν + 1)) z x *
        (trialPhi p dat n σ Pm st ω ν z x -
          ∑ᶠ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
            lamAnn p st i x * (trialPhi p dat n σ Pm st ω ν z x -
              meanPhiAnn p dat n σ Pm st ω ν z i)))
      (updResGradTerm p dat n σ Pm st ω ν z) := by
  let S := substepScale p n (ν + 1)
  have hS : 0 < S := hG.scale_pos ν
  let C := closedEBall (latticePoint z) (1.02 * S)
  let U := eBall (latticePoint z) (6 * S)
  have hC : IsClosed C := updRes_isClosed_closedEBall _ _
  have hU : IsOpen U := isOpen_lt (continuous_vecEuclideanNorm.comp
    (continuous_id.sub continuous_const)) continuous_const
  have hCU : C ⊆ U := fun x (hx : vecEuclideanNorm (x - latticePoint z) ≤ 1.02 * S) =>
    show vecEuclideanNorm (x - latticePoint z) < 6 * S from hx.trans_lt (by linarith only [hS])
  have : IsFiniteMeasure (volume.restrict U) :=
    updRes_finite_volume_eBall _ (by positivity)
  let e := etaPart st S z
  let De := dat.deta ν z
  have he0 : ∀ x ∉ C, e x = 0 := fun x hx => hG.eta_eq_zero ν z fun h =>
    hx (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).le
  have hecompact : HasCompactSupport e := HasCompactSupport.intro
    (updRes_isCompact_closedEBall (latticePoint z) (by positivity : 0 ≤ 1.02 * S)) he0
  have he : MemLp e ⊤ volume :=
    (hA.eta_continuous z).memLp_of_hasCompactSupport hecompact
  have hDe (j : Fin d) : MemLp (fun x => De x j) ⊤ volume := by
    have h := ((hdat.2.2.2.1 ν hν z).1) j
    rwa [Measure.restrict_univ] at h
  have hwe : HasWeakGradientOn univ e De := (hdat.2.2.2.1 ν hν z).2
  have htr := ((hdat.2.2.2.2.1 ν hν).1 z).1
  obtain ⟨_, _, _, hu, hDu, hwu, _⟩ := htr
  let θ := capTheta p dat n σ Pm st ω ν z
  let f := trialPhi p dat n σ Pm st ω ν z
  let Df := trialDPhi p dat n σ Pm st ω ν z
  have hf : MemLp f 2 (volume.restrict U) := hu.const_mul θ
  have hDf (j : Fin d) : MemLp (fun x => Df x j) 2 (volume.restrict U) := (hDu j).const_mul θ
  have hwf : HasWeakGradientOn U f Df := fun j => (hwu j).smul θ
  have h₁ := (updRes_cutoff_mul hC hU hCU he hDe hwe he0 hf hDf hwf).2
  have hI := hG.index_finite S z
  have h₂ : ∀ i ∈ hI.toFinset, UpdResH1
      (fun x => (e x * lamAnn p st i x) * (f x - meanPhiAnn p dat n σ Pm st ω ν z i))
      (fun x => (e x * lamAnn p st i x) • Df x +
        (f x - meanPhiAnn p dat n σ Pm st ω ν z i) •
          (e x • dat.dlam i x + lamAnn p st i x • De x)) := by
    intro i hi
    have hir := (hI.mem_toFinset.mp hi).1
    obtain ⟨hr, _, hsupp⟩ := hG.root i hir
    obtain ⟨hLip, hs, _⟩ := lamAnn_eucLip_of_ramp_support p st hir hr hsupp
    have hlcont := hLip.continuous (show 0 ≤ 5 / i.radius by positivity)
    have hlcompact : HasCompactSupport (lamAnn p st i) := by
      refine HasCompactSupport.intro
        (updRes_isCompact_closedEBall i.center (by positivity : 0 ≤ 1.39 * i.radius))
        fun x hx => image_eq_zero_of_notMem_tsupport fun hm => hx ?_
      exact (show vecEuclideanNorm (x - i.center) < 1.39 * i.radius from hs hm).le
    have hl : MemLp (lamAnn p st i) ⊤ volume := hlcont.memLp_of_hasCompactSupport hlcompact
    have hDl (j : Fin d) : MemLp (fun x => dat.dlam i x j) ⊤ volume := by
      have h := (hdat.2.2.1 i hir).1 j
      rwa [Measure.restrict_univ] at h
    have hwl := (hdat.2.2.1 i hir).2
    have hel := updRes_cutoff_mul hC hU hCU he hDe hwe he0
      ((hl.restrict U).mono_exponent le_top)
      (fun j => ((hDl j).restrict U).mono_exponent le_top)
      (hwl.restrict hU (subset_univ _))
    have haTop : MemLp (fun x => e x * lamAnn p st i x) ⊤ volume := he.fun_mul hl
    have hDaTop (j : Fin d) :
        MemLp (fun x => (e x • dat.dlam i x + lamAnn p st i x • De x) j) ⊤ volume := by
      have ha : MemLp (fun x => e x * dat.dlam i x j) ⊤ volume := he.fun_mul (hDl j)
      have hb : MemLp (fun x => lamAnn p st i x * De x j) ⊤ volume := hl.fun_mul (hDe j)
      exact ha.add hb
    have hc : MemLp (fun _ : Vec d => meanPhiAnn p dat n σ Pm st ω ν z i) 2
        (volume.restrict U) := memLp_const _
    have hsub : HasWeakGradientOn U
        (fun x => f x - meanPhiAnn p dat n σ Pm st ω ν z i) Df := by
      intro j
      have hk : HasWeakPartialDerivOn U j
          (fun _ : Vec d => meanPhiAnn p dat n σ Pm st ω ν z i) (fun _ => 0) := by
        have h := HasWeakPartialDerivOn.of_contDiff (U := U) (i := j)
          (f := fun _ : Vec d => meanPhiAnn p dat n σ Pm st ω ν z i) contDiff_const
        simpa only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply] using h
      have h := HasWeakPartialDerivOn.sub (hwf j) hk (hf.locallyIntegrable one_le_two)
        (hc.locallyIntegrable one_le_two) ((hDf j).locallyIntegrable one_le_two)
        (locallyIntegrable_const (0 : ℝ))
      convert h using 1
      funext x
      simp only [Pi.sub_apply, sub_zero]
    exact (updRes_cutoff_mul hC hU hCU haTop hDaTop hel.2.weak
      (fun x hx => by rw [he0 x hx, zero_mul]) (hf.sub hc) hDf hsub).2
  have h := h₁.sub (UpdResH1.finset_sum _ h₂)
  have hval : (fun x => e x * f x - ∑ i ∈ hI.toFinset,
      (e x * lamAnn p st i x) * (f x - meanPhiAnn p dat n σ Pm st ω ν z i)) =
      fun x => e x * (f x - ∑ᶠ i ∈ annIndex p st S z,
        lamAnn p st i x * (f x - meanPhiAnn p dat n σ Pm st ω ν z i)) := by
    funext x
    rw [finsum_mem_eq_finite_toFinset_sum _ hI, mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
  have hgrad : (fun x => (e x • Df x + f x • De x) - ∑ i ∈ hI.toFinset,
      ((e x * lamAnn p st i x) • Df x + (f x - meanPhiAnn p dat n σ Pm st ω ν z i) •
        (e x • dat.dlam i x + lamAnn p st i x • De x))) =
      updResGradTerm p dat n σ Pm st ω ν z := by
    funext x j
    unfold updResGradTerm
    rw [finsum_mem_eq_finite_toFinset_sum _ hI, finsum_mem_eq_finite_toFinset_sum _ hI]
    change _ = (f x - ∑ i ∈ hI.toFinset, lamAnn p st i x *
        (f x - meanPhiAnn p dat n σ Pm st ω ν z i)) * De x j +
      e x * (Df x j - (∑ i ∈ hI.toFinset, (lamAnn p st i x • Df x +
        (f x - meanPhiAnn p dat n σ Pm st ω ν z i) • dat.dlam i x)) j)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hsum : (∑ i ∈ hI.toFinset,
        (e x * lamAnn p st i x * Df x j + (f x - meanPhiAnn p dat n σ Pm st ω ν z i) *
          (e x * dat.dlam i x j + lamAnn p st i x * De x j))) =
        (∑ i ∈ hI.toFinset, lamAnn p st i x *
          (f x - meanPhiAnn p dat n σ Pm st ω ν z i)) * De x j +
        e x * ∑ i ∈ hI.toFinset, (lamAnn p st i x * Df x j +
          (f x - meanPhiAnn p dat n σ Pm st ω ν z i) * dat.dlam i x j) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring
  rw [hval, hgrad] at h
  exact h

/-- `ψ_ν` is locally `H¹` and its weak gradient is given by the product rule (Section 11). -/
theorem updRes_psi_h1 (hG : UpdResGeom p n st) (hA : UpdResAE p kit dat n σ Pm st ω ν)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d) :
    UpdResH1 (psiNu p dat n σ Pm st ω ν) (updResGradPsi p dat n σ Pm st ω ν) := by
  let S := substepScale p n (ν + 1)
  have hS : 0 < S := hG.scale_pos ν
  let f (z : Fin d → ℤ) (x : Vec d) := etaPart st S z x *
    (trialPhi p dat n σ Pm st ω ν z x -
      ∑ᶠ i ∈ annIndex p st S z,
        lamAnn p st i x * (trialPhi p dat n σ Pm st ω ν z x -
          meanPhiAnn p dat n σ Pm st ω ν z i))
  have h := UpdResH1.finsum_mem (I := (univ : Set (Fin d → ℤ))) (f := f)
    (Df := updResGradTerm p dat n σ Pm st ω ν)
    (fun z _ => updRes_etaTerm hG hA hdat hν z) (fun K hK => by
      obtain ⟨t, ht⟩ := updRes_finite_lattice hK (1.02 * S)
      refine ⟨t, subset_univ _, ?_⟩
      filter_upwards [hA.deta_far] with x hx hxK z _ hz
      have hfar : x ∉ closedEBall (latticePoint z) (1.02 * S) :=
        fun h => hz (ht z x hxK h)
      have he : etaPart st S z x = 0 := hG.eta_eq_zero ν z fun h =>
        hfar (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).le
      refine ⟨by simp only [f, he, zero_mul], ?_⟩
      unfold updResGradTerm
      rw [hx z hfar, he, smul_zero, zero_smul, add_zero])
  simp only [finsum_mem_univ] at h
  have hval : psiNu p dat n σ Pm st ω ν = fun x => ∑ᶠ z : Fin d → ℤ, f z x := by
    funext x
    refine finsum_congr fun z => ?_
    by_cases hx : x ∈ eBall (latticePoint z) (1.1 * S)
    · rw [hG.wPhi_eq dat σ Pm ω ν z hx]
    · have he : etaPart st S z x = 0 := hG.eta_eq_zero ν z fun h =>
        hx ((show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).trans
          (by linarith only [hS]))
      change etaPart st S z x * _ = etaPart st S z x * _
      rw [he, zero_mul, zero_mul]
  rw [hval]
  exact h

/-- The update potential `𝕛_ν` has locally square-integrable weak gradients (Section 11). -/
theorem updRes_exists_grad_jj (hd : 3 ≤ d) (hΦ : MollifierSpec kit.mollifier)
    (hG : UpdResGeom p n st) (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d) :
    ∃ Dj : Fin d → Fin d → Vec d → Vec d, ∀ i j,
      UpdResH1 (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (Dj i j) := by
  have hJ (k : Fin d) : MemLpLocOn univ (2 * d : ℕ)
      (fun x => jNu p kit dat n σ Pm st ω ν x k) :=
    fun K hK _ => ((hdat.2.2.2.2.1 ν hν).2.2.1 K hK).1 k
  have h (i j : Fin d) : ∃ Dj : Vec d → Vec d,
      UpdResH1 (fun x => jjNu p kit dat n σ Pm st ω ν x i j) Dj :=
    updRes_exists_h1_of_balls (p := (2 * d : ℕ)) (by exact_mod_cast (show 2 ≤ 2 * d by omega))
      fun k => Foundations.UpdateKernel.memW1p_updateSkew_on_ball hd kit hΦ (hG.scale_pos ν) hJ 0
        (show (0 : ℝ) < k + 1 by positivity) i j
  choose Dj hDj using h
  exact ⟨Dj, hDj⟩

end IsotropicDrift.Construction

end
