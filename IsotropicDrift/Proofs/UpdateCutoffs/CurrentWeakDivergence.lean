/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.LatticeCurrent
import IsotropicDrift.Foundations.UpdatePartition.PartitionLipschitz
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Foundations.UpdatePartition.TrialDivergence
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateCutoffs.JQMembership
import IsotropicDrift.Proofs.UpdateCutoffs.TrialQMembership
import PDEFoundation.PDE.DGNM.Bridge
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.Ch4.LipschitzH1

/-!
# `𝐉_ν ∈ L^{2d}_loc` and its weak divergence

Section 11. For the data of one substep with the cutoff gradients, the trials of
`IsUpdateData` (i), `f_ν ∈ L^{2d}_loc` and a locally bounded measurable `a_n^Z`, the current
`𝐉_ν = Σ_z η_z 𝒥𝐪_z` is in `L^{2d}_loc` and has the weak divergence
`Σ_z ∇η_z · 𝒥𝐪_z ∈ L^{2d}_loc`.

The divergence identity adapts the argument of
`Foundations/UpdatePartition/CurrentDivergence.lean` (there the weak divergence is assumed).
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra PDE.DGNM Foundations

variable {d : ℕ}

private theorem isOpen_cwd_ball (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

private theorem cwd_lattice_window (K : Set (Vec d)) (hK : IsCompact K)
    {s : ℝ} (hs : 1 ≤ s) :
    ∃ t : Finset (Fin d → ℤ), ∀ x ∈ K, ∀ z,
      x ∈ eBall (latticePoint z) (1.02 * s) → z ∈ t := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_vecEuclideanNorm (d := d)).continuousOn
  let r := max s (R + 1)
  have hr : 1 ≤ r := hs.trans (le_max_left _ _)
  refine ⟨latticeBall (fun i => ⌊(0 : Vec d) i⌋) ⌈4 * r⌉₊, ?_⟩
  intro x hx z hz
  have hx' : x ∈ eBall (0 : Vec d) r := by
    change vecEuclideanNorm (x - 0) < r
    rw [sub_zero]
    have h := hR x hx
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)] at h
    exact (h.trans_lt (by linarith)).trans_le (le_max_right _ _)
  exact lattice_mem_box_of_overlap hr hx'
    ((show vecEuclideanNorm (x - latticePoint z) < 1.02 * s from hz).trans_le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))

private theorem cwd_integrable_dot_supported {p : ℝ≥0∞} (hp : 1 ≤ p)
    {x : Vec d} {r : ℝ} {D Q : Vec d → Vec d}
    (hD : VecMemLp ⊤ univ D) (hQ : VecMemLp p (eBall x r) Q)
    (hs : ∀ᵐ y ∂volume, y ∉ eBall x r → D y = 0) :
    Integrable (fun y => vecDot (D y) (Q y)) volume := by
  let B := eBall x r
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top _ _).lt_top⟩
  have hD' (i : Fin d) : MemLp (fun y => D y i) ⊤ (volume.restrict B) :=
    (hD i).mono_measure (Measure.restrict_mono (subset_univ B) le_rfl)
  have h : MemLp (fun y => vecDot (D y) (Q y)) p (volume.restrict B) := by
    unfold vecDot
    refine memLp_finsetSum (f := fun i y => D y i * Q y i) Finset.univ ?_
    intro i _
    exact (hD' i).mul (r := p) (hQ i)
  have hloc : IntegrableOn (fun y => vecDot (D y) (Q y)) B :=
    memLp_one_iff_integrable.mp (h.mono_exponent hp)
  have hzero : ∀ᵐ y ∂volume, y ∈ univ \ B → vecDot (D y) (Q y) = 0 := by
    filter_upwards [hs] with y hy hyB
    rw [hy hyB.2, vecDot_zero_left]
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hloc.of_ae_sdiff_eq_zero nullMeasurableSet_univ hzero

private theorem cwd_vecDot_finsetSum {ι : Type*} (t : Finset ι) (q : ι → Vec d) (v : Vec d) :
    vecDot (∑ i ∈ t, q i) v = ∑ i ∈ t, vecDot (q i) v := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, vecDot_zero_left]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vecDot_add_left, ih]

/-- A function in `L^p(U)` vanishing a.e. off a measurable `U` is in `L^p`. -/
private theorem cwd_memLp_of_restrict {f : Vec d → ℝ} {U : Set (Vec d)} {p : ℝ≥0∞}
    (hU : MeasurableSet U) (hf : MemLp f p (volume.restrict U))
    (hz : ∀ᵐ x ∂volume, x ∉ U → f x = 0) : MemLp f p volume := by
  classical
  have h : MemLp (U.indicator f) p volume := (memLp_indicator_iff_restrict hU).mpr hf
  refine h.ae_eq ?_
  filter_upwards [hz] with x hx
  by_cases hxU : x ∈ U
  · simp only [indicator_of_mem hxU]
  · simp only [indicator_of_notMem hxU, hx hxU]

/-- **`𝐉_ν ∈ L^{2d}_loc` and its weak divergence** (Section 11). For the data of substep `ν`
(cutoff gradients, trials as in `IsUpdateData` (i), `f_ν ∈ L^{2d}_loc`, `a_n^Z` measurable and
locally bounded), `𝐉_ν` is in `L^{2d}_loc`, and `Σ_z ∇η_z · 𝒥𝐪_z ∈ L^{2d}_loc` is its weak
divergence. -/
theorem jNu_memLp_and_weakDiv (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat.f ν)) →
      AEStronglyMeasurable (trialCoeff σ Pm st ω) volume →
      (∀ Kc : Set (Vec d), IsCompact Kc →
        ∃ M : ℝ, ∀ᵐ x ∂volume.restrict Kc, OpNormLe (trialCoeff σ Pm st ω x) M) →
      (∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (6 * S)
        IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) ∧
        ∀ Kc : Set (Vec d), IsCompact Kc → Kc ⊆ B → VecMemLp (2 * d : ℕ) Kc (dat.dphi ν z)) →
      (∀ Kc : Set (Vec d), IsCompact Kc →
        VecMemLp (2 * d : ℕ) Kc (jNu p kit dat n σ Pm st ω ν)) ∧
      ∃ divJ : Vec d → ℝ,
        (∀ Kc : Set (Vec d), IsCompact Kc → MemLp divJ (2 * d : ℕ) (volume.restrict Kc)) ∧
        IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) divJ ∧
        divJ =ᵐ[volume] fun x => ∑ᶠ z : Fin d → ℤ,
          vecDot (dat.deta ν z x) (jQ p kit dat n σ Pm st ω ν z x) := by
  classical
  obtain ⟨Cw, hCw, hweightb⟩ := etaPart_weight_bounds hd
  obtain ⟨_, _, hweights⟩ := etaPart_weak_gradient_bounds hd
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and hweightb
    (ForHierarchyScales.and (etaPart_eucLip hd)
    (ForHierarchyScales.and (etaPart_tsupport_subset hd)
    (ForHierarchyScales.and hweights
    (ForHierarchyScales.and (integral_jQ_dot_grad_eq_zero hd κ) (jQ_vecMemLp hd κ)))))))
  intro K α T ⟨hscale, hwb, hLipAll, hSupport, hweights, hFlat, hJQ⟩ E η Λ kit dat n σ Pm st ω ν
  dsimp only
  intro hKit hstand hH hDlam hDeta hfL hmeas hbdd htrial
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  let J := jNu p kit dat n σ Pm st ω ν
  let Q := jQ p kit dat n σ Pm st ω ν
  let Eη := etaPart st S
  let D := dat.deta ν
  let f (z : Fin d → ℤ) (x : Vec d) := vecDot (D z x) (Q z x)
  let F (x : Vec d) := ∑ᶠ z : Fin d → ℤ, f z x
  let B (z : Fin d → ℤ) := eBall (latticePoint z) (1.02 * S)
  let U (z : Fin d → ℤ) := eBall (latticePoint z) (2 * S)
  obtain ⟨hs, hr, hcapR, _⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  obtain ⟨L, hL, hLip⟩ := hLipAll n st S hH hs hr hcapR
  have hηSup (z : Fin d → ℤ) : tsupport (Eη z) ⊆ B z := hSupport n st S hH hr hcapR z
  have hDs : ∀ᵐ x ∂volume, ∀ z, x ∉ B z → D z x = 0 :=
    (hweights n st S hH hr hcapR D hDeta).mono fun _ h => h.2.2.1
  have hB (z : Fin d → ℤ) : B z ⊆ U z := fun x hx =>
    (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from hx).trans
      (by linarith only [hS])
  have he : (1 : ℝ≥0∞) ≤ (↑(2 * d) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  -- the trial currents are in `L^{2d}` of the ball `B_{4S}`
  have hq (z : Fin d → ℤ) : VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
      (trialQ p dat n σ Pm st ω ν z) := by
    have hS4 : (0 : ℝ) ≤ 4 * S := by positivity
    have hKc := isCompact_euclideanClosedBall (latticePoint z) hS4
    have hsub : eBall (latticePoint z) (4 * S) ⊆ euclideanClosedBall (latticePoint z) (4 * S) :=
      fun x hx => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS4).mpr
        (show vecEuclideanNorm (x - latticePoint z) < 4 * S from hx).le
    have hKB : euclideanClosedBall (latticePoint z) (4 * S) ⊆ eBall (latticePoint z) (6 * S) :=
      fun x hx => lt_of_le_of_lt ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS4).mp hx)
        (by linarith only [hS])
    obtain ⟨M, hM⟩ := hbdd _ hKc
    have hmono := Measure.restrict_mono hsub (le_refl (volume : Measure (Vec d)))
    exact trialQ_vecMemLp p dat n σ Pm st ω ν z
      (fun i => (hfL _ hKc i).mono_measure hmono)
      (fun i => ((htrial z).2 _ hKc hKB i).mono_measure hmono)
      (hmeas.mono_measure Measure.restrict_le_self) (ae_mono hmono hM)
  have hQmem (z : Fin d → ℤ) : VecMemLp (2 * d : ℕ) (U z) (Q z) :=
    hJQ E η Λ kit dat n σ Pm st ω ν z hKit hstand hH hDlam (hq z) (htrial z).1
  have hUmeas (z : Fin d → ℤ) : MeasurableSet (U z) := (isOpen_cwd_ball _ _).measurableSet
  have hDtop (z : Fin d → ℤ) (j : Fin d) : MemLp (fun x => D z x j) ⊤ (volume.restrict (U z)) :=
    ((hDeta z).1 j).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
  -- `f z` is in `L^{2d}`
  have hfmem (z : Fin d → ℤ) : MemLp (f z) (2 * d : ℕ) volume := by
    refine cwd_memLp_of_restrict (hUmeas z) ?_ ?_
    · unfold f vecDot
      exact memLp_finsetSum (f := fun j x => D z x j * Q z x j) Finset.univ
        fun j _ => (hDtop z j).mul (r := (2 * d : ℕ)) (hQmem z j)
    · filter_upwards [hDs] with x hx hxU
      change vecDot (D z x) (Q z x) = 0
      rw [hx z (fun h => hxU (hB z h)), vecDot_zero_left]
  -- `Eη z • Q z` is in `L^{2d}`
  have hEtaTop (z : Fin d → ℤ) : MemLp (Eη z) ⊤ (volume.restrict (U z)) := by
    refine memLp_top_of_bound ((hLip z).continuous hL).aestronglyMeasurable (Cw / S ^ d)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((hwb n st S hH hr hcapR x).1 z).1]
    exact ((hwb n st S hH hr hcapR x).1 z).2
  have hJterm (z : Fin d → ℤ) (j : Fin d) :
      MemLp (fun x => Eη z x * Q z x j) (2 * d : ℕ) volume := by
    refine cwd_memLp_of_restrict (hUmeas z) ((hEtaTop z).mul (r := (2 * d : ℕ)) (hQmem z j))
      (.of_forall fun x hx => ?_)
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hB z (hηSup z hm))), zero_mul]
  have hsupp (x : Vec d) (t : Finset (Fin d → ℤ)) (ht : ∀ z, x ∈ B z → z ∈ t) :
      Function.support (fun z => Eη z x • Q z x) ⊆ ↑t := by
    intro z hz
    by_contra hn
    have hB' : x ∉ B z := fun hy => hn (ht z hy)
    exact hz (by
      change Eη z x • Q z x = 0
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hB' (hηSup z hm)), zero_smul])
  have hJmem : ∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc J := by
    intro Kc hKc j
    obtain ⟨t, ht⟩ := cwd_lattice_window Kc hKc hs
    have hEq : (fun x => J x j) =ᵐ[volume.restrict Kc] fun x => ∑ z ∈ t, Eη z x * Q z x j := by
      filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
      change (∑ᶠ z, Eη z x • Q z x) j = _
      rw [finsum_eq_sum_of_support_subset _ (hsupp x t (fun z hz => ht x hx z hz)),
        Finset.sum_apply]
      rfl
    exact ((memLp_finsetSum _ fun z _ => hJterm z j).mono_measure
      Measure.restrict_le_self).ae_eq hEq.symm
  have hFmem : ∀ Kc : Set (Vec d), IsCompact Kc →
      MemLp F (2 * d : ℕ) (volume.restrict Kc) := by
    intro Kc hKc
    obtain ⟨t, ht⟩ := cwd_lattice_window Kc hKc hs
    have hEq : F =ᵐ[volume.restrict Kc] fun x => ∑ z ∈ t, f z x := by
      filter_upwards [hDs.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem hKc.measurableSet] with x hx hxK
      change ∑ᶠ z, f z x = _
      apply finsum_eq_sum_of_support_subset
      intro z hz
      by_contra hn
      have h := hx z (fun hy => hn (ht x hxK z hy))
      exact hz (by change vecDot (D z x) (Q z x) = 0; rw [h, vecDot_zero_left])
    exact ((memLp_finsetSum _ fun z _ => hfmem z).mono_measure
      Measure.restrict_le_self).ae_eq hEq.symm
  have hfInt (z : Fin d → ℤ) : Integrable (f z) volume :=
    cwd_integrable_dot_supported he (hDeta z).1 (hQmem z)
      (hDs.mono (fun _ h hx => h z (fun h' => hx (hB z h'))))
  refine ⟨hJmem, F, hFmem, ⟨?_, ?_, ?_⟩, Filter.EventuallyEq.rfl⟩
  · refine locallyIntegrable_iff.mpr fun Kc hKc => ?_
    have : IsFiniteMeasure (volume.restrict Kc) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    exact integrable_pi_iff.mpr fun j => ((hJmem Kc hKc j).integrable he)
  · refine locallyIntegrable_iff.mpr fun Kc hKc => ?_
    have : IsFiniteMeasure (volume.restrict Kc) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    exact (hFmem Kc hKc).integrable he
  · intro χ hχ hχc
    let K := tsupport χ
    have hK : IsCompact K := hχc.isCompact
    obtain ⟨t, ht⟩ := cwd_lattice_window K hK hs
    let A (z : Fin d → ℤ) (x : Vec d) := vecDot (Eη z x • Q z x) (classicalGradient χ x)
    let G (z : Fin d → ℤ) (x : Vec d) := χ x * f z x
    obtain ⟨k, hk⟩ := hχ.lipschitzWith_of_hasCompactSupport hχc (by simp)
    have hχLip : EucLip (k : ℝ) χ := EucLip.of_norm k.coe_nonneg (fun x y => by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hk.dist_le_mul x y)
    obtain ⟨Cχ, hCχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
    have hχD (j : Fin d) : MemLp (fun x => classicalGradient χ x j) ⊤ volume :=
      memLp_top_of_bound (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable k
        (.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact hχLip.abs_partialDeriv_le k.coe_nonneg (hχ.differentiable (by simp) x) j)
    have hGi (z : Fin d → ℤ) : Integrable (G z) volume :=
      ((hfInt z).mul_bdd hχ.continuous.aestronglyMeasurable (.of_forall hCχ)).congr
        (.of_forall fun _ => mul_comm _ _)
    have hηc (z : Fin d → ℤ) : HasCompactSupport (Eη z) :=
      (PDE.isCompact_euclideanClosedBall (latticePoint z)
        (by positivity : 0 ≤ 1.02 * S)).of_isClosed_subset
        (isClosed_tsupport _) (fun x hx =>
          (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le
            (by positivity : 0 ≤ 1.02 * S)).mpr (hηSup z hx).le)
    have hAi (z : Fin d → ℤ) : Integrable (A z) volume := by
      obtain ⟨m, hm⟩ := ((hLip z).continuous hL).bounded_above_of_compact_support (hηc z)
      have hEtaTop : MemLp (Eη z) ⊤ volume :=
        memLp_top_of_bound ((hLip z).continuous hL).aestronglyMeasurable m (.of_forall hm)
      have hηd : VecMemLp ⊤ univ (fun x => Eη z x • classicalGradient χ x) := by
        intro j
        rw [Measure.restrict_univ]
        exact hEtaTop.mul (r := ⊤) (hχD j)
      have hZ : ∀ᵐ x ∂volume, x ∉ U z → Eη z x • classicalGradient χ x = 0 :=
        .of_forall fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hB z (hηSup z hm))), zero_smul]
      refine (cwd_integrable_dot_supported he hηd (hQmem z) hZ).congr (.of_forall fun x => ?_)
      change vecDot (Eη z x • classicalGradient χ x) (Q z x) = _
      rw [vecDot_smul_left, vecDot_comm (classicalGradient χ x), show A z x =
        vecDot (Eη z x • Q z x) (classicalGradient χ x) from rfl, vecDot_smul_left]
    have hPair (z : Fin d → ℤ) : ∫ x, A z x + G z x = 0 := by
      let B6 := eBall (latticePoint z) (6 * S)
      let B4 := eBall (latticePoint z) (4 * S)
      have hNear₁ : B z ⊆ eBall (latticePoint z) (1.1 * S) := fun x hx =>
        (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from hx).trans
          (by linarith only [hS])
      have hNear₂ : B z ⊆ B6 := fun x hx =>
        (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from hx).trans
          (by linarith only [hS])
      have hO := isOpen_cwd_ball (latticePoint z) (6 * S)
      let ψ₀ := lipH10 hO (hLip z) hL (hηc z) ((hηSup z).trans hNear₂)
      let ψ := mulLipOfH10 hO ψ₀ hχLip k.coe_nonneg
        (fun x => by simpa only [Real.norm_eq_abs] using hCχ x)
      have hDE := weak_gradient_ae_eq_fderiv_of_eucLip hL (hLip z) (hDeta z).1 (hDeta z).2
      have hGrad : ∀ᵐ x ∂volume, ψ.grad x = χ x • D z x + Eη z x • classicalGradient χ x := by
        filter_upwards [hDE] with x hx
        change χ x • classicalGradient (Eη z) x + Eη z x • classicalGradient χ x = _
        exact congrArg (fun v => χ x • v + Eη z x • classicalGradient χ x) hx.symm
      have hψS : ∀ᵐ x ∂volume, x ∉ eBall (latticePoint z) (1.1 * S) → ψ.grad x = 0 := by
        filter_upwards [hGrad, hDs] with x hx hDX hxn
        have hxB : x ∉ B z := fun h => hxn (hNear₁ h)
        rw [hx, hDX z hxB,
          image_eq_zero_of_notMem_tsupport (fun h => hxB (hηSup z h)), smul_zero, zero_smul,
          add_zero]
      have hTest := hFlat E η Λ kit dat n σ Pm st ω ν z hKit hstand hH hDlam
        (hq z) (htrial z).1 ψ hψS
      have hEq : (fun x => vecDot (Q z x) (ψ.grad x)) =ᵐ[volume] fun x => A z x + G z x := by
        filter_upwards [hGrad] with x hx
        rw [hx, vecDot_add_right, vecDot_smul_right, vecDot_smul_right]
        change _ = vecDot (Eη z x • Q z x) (classicalGradient χ x) +
          χ x * vecDot (D z x) (Q z x)
        rw [vecDot_smul_left, vecDot_comm (Q z x) (D z x), add_comm]
      have hZero : ∀ᵐ x ∂volume, x ∉ B4 → vecDot (Q z x) (ψ.grad x) = 0 := by
        filter_upwards [hψS] with x hx hxnot
        have hnear : x ∉ eBall (latticePoint z) (1.1 * S) := fun hy =>
          hxnot ((show vecEuclideanNorm (x - latticePoint z) < 1.1 * S from hy).trans
            (by linarith only [hS]))
        rw [hx hnear, vecDot_zero_right]
      rw [← integral_congr_ae hEq, ← setIntegral_eq_integral_of_ae_compl_eq_zero hZero]
      exact hTest
    have hAssem : (fun x => vecDot (J x) (classicalGradient χ x)) =
        fun x => ∑ z ∈ t, A z x := by
      funext x
      by_cases hx : x ∈ K
      · change vecDot (∑ᶠ z, Eη z x • Q z x) (classicalGradient χ x) = _
        rw [finsum_eq_sum_of_support_subset (fun z => Eη z x • Q z x)
          (hsupp x t (fun z hz => ht x hx z hz)), cwd_vecDot_finsetSum]
      · have hχ0 : classicalGradient χ x = 0 := by
          funext j
          change fderiv ℝ χ x (basisVec j) = 0
          rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]
        simp only [A, hχ0, vecDot_zero_right, Finset.sum_const_zero]
    have hGassem : (fun x => χ x * F x) =ᵐ[volume] fun x => ∑ z ∈ t, G z x := by
      filter_upwards [hDs] with x hx
      by_cases hxK : x ∈ K
      · have hsub : Function.support (fun z => f z x) ⊆ ↑t := by
          intro z hz
          by_contra hn
          have hB' : x ∉ B z := fun hy => hn (ht x hxK z hy)
          exact hz (by change vecDot (D z x) (Q z x) = 0; rw [hx z hB', vecDot_zero_left])
        change χ x * (∑ᶠ z, f z x) = _
        rw [finsum_eq_sum_of_support_subset (fun z => f z x) hsub, Finset.mul_sum]
      · have hχ0 := image_eq_zero_of_notMem_tsupport hxK
        simp only [G, hχ0, zero_mul, Finset.sum_const_zero]
    have hpairSum : (∫ x, vecDot (J x) (classicalGradient χ x)) + ∫ x, χ x * F x = 0 := by
      rw [hAssem, integral_congr_ae hGassem,
        integral_finsetSum t (fun z _ => hAi z), integral_finsetSum t (fun z _ => hGi z),
        ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro z _
      rw [← integral_add (hAi z) (hGi z), hPair z]
    change (∫ x, F x * χ x) = -(∫ x, vecDot (J x) (classicalGradient χ x))
    rw [show (fun x => F x * χ x) = fun x => χ x * F x from funext fun _ => mul_comm _ _]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hpairSum)

end IsotropicDrift.Construction

end
