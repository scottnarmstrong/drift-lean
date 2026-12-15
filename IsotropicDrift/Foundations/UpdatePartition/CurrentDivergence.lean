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
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDEFoundation.PDE.DGNM.Bridge
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.Ch4.LipschitzH1

/-!
# The weak divergence of the full current

The second identity of Section 11 holds almost everywhere for
the weak representatives in the update data.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra PDE.DGNM Foundations

variable {d : ℕ}

private theorem isOpen_current_ball (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

private theorem current_lattice_window (K : Set (Vec d)) (hK : IsCompact K)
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

private theorem integrable_dot_supported {p : ℝ≥0∞} (hp : 1 ≤ p)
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

private theorem vecDot_current_finsetSum {ι : Type*} (t : Finset ι) (q : ι → Vec d) (v : Vec d) :
    vecDot (∑ i ∈ t, q i) v = ∑ i ∈ t, vecDot (q i) v := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, vecDot_zero_left]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vecDot_add_left, ih]

/-- The weak-divergence representative of the full current agrees a.e.
with the differentiated partition sum (Section 11). -/
theorem divJ_ae_eq_partition_sum (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : Fin (nSub d)),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (6 * S)
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) ∧
        IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z)) →
      (∀ z : Fin d → ℤ, VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (2 * S))
        (jQ p kit dat n σ Pm st ω ν z)) →
      IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) →
      dat.divJ ν =ᵐ[volume] fun x =>
        ∑ᶠ z : Fin d → ℤ, vecDot (dat.deta ν z x) (jQ p kit dat n σ Pm st ω ν z x) := by
  classical
  obtain ⟨_, _, hweights⟩ := etaPart_weak_gradient_bounds hd
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (etaPart_eucLip hd)
    (ForHierarchyScales.and (etaPart_tsupport_subset hd)
    (ForHierarchyScales.and hweights (integral_jQ_dot_grad_eq_zero hd κ)))))
  intro K α T ⟨hscale, hLip, hSupport, hweights, hFlat⟩ E η Λ kit dat n σ Pm st ω ν
  dsimp only
  intro hKit hstand hH hDlam hDeta htrial hQ hWeak
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν.val + 1)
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
  obtain ⟨L, hL, hLip⟩ := hLip n st S hH hs hr hcapR
  have hηSup (z : Fin d → ℤ) : tsupport (Eη z) ⊆ B z :=
    hSupport n st S hH hr hcapR z
  have hDs : ∀ᵐ x ∂volume, ∀ z, x ∉ B z → D z x = 0 :=
    (hweights n st S hH hr hcapR D hDeta).mono fun _ h => h.2.2.1
  have hB (z : Fin d → ℤ) : B z ⊆ U z := fun x hx =>
    (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from hx).trans
      (by linarith only [hS])
  have he : (1 : ℝ≥0∞) ≤ (↑(2 * d) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hf (z : Fin d → ℤ) : Integrable (f z) volume :=
    integrable_dot_supported he (hDeta z).1 (hQ z)
      (hDs.mono (fun _ h hx => h z (fun h' => hx (hB z h'))))
  have hfLoc : LocallyIntegrable F volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    obtain ⟨t, ht⟩ := current_lattice_window K hK hs
    have hEq : F =ᵐ[volume.restrict K] fun x => ∑ z ∈ t, f z x := by
      filter_upwards [hDs.filter_mono (ae_mono Measure.restrict_le_self), ae_restrict_mem hK.measurableSet]
        with x hx hxK
      change ∑ᶠ z, f z x = _
      apply finsum_eq_sum_of_support_subset
      intro z hz
      by_contra hn
      have h := hx z (fun hy => hn (ht x hxK z hy))
      exact hz (by change vecDot (D z x) (Q z x) = 0; rw [h, vecDot_zero_left])
    exact ((integrable_finsetSum t fun z _ => hf z).restrict (s := K)).congr hEq.symm
  change dat.divJ ν =ᵐ[volume] F
  apply ae_eq_of_integral_contDiff_smul_eq hWeak.2.1 hfLoc
  intro χ hχ hχc
  let K := tsupport χ
  have hK : IsCompact K := hχc.isCompact
  obtain ⟨t, ht⟩ := current_lattice_window K hK hs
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
    ((hf z).mul_bdd hχ.continuous.aestronglyMeasurable (.of_forall hCχ)).congr
      (.of_forall fun _ => mul_comm _ _)
  have hAi (z : Fin d → ℤ) : Integrable (A z) volume := by
    have hηc : HasCompactSupport (Eη z) :=
      (PDE.isCompact_euclideanClosedBall (latticePoint z) (by positivity : 0 ≤ 1.02 * S)).of_isClosed_subset
        (isClosed_tsupport _) (fun x hx =>
          (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le
            (by positivity : 0 ≤ 1.02 * S)).mpr (hηSup z hx).le)
    obtain ⟨m, hm⟩ := ((hLip z).continuous hL).bounded_above_of_compact_support hηc
    have hEtaTop : MemLp (Eη z) ⊤ volume :=
      memLp_top_of_bound ((hLip z).continuous hL).aestronglyMeasurable m (.of_forall hm)
    have hηd : VecMemLp ⊤ univ (fun x => Eη z x • classicalGradient χ x) := by
      intro j
      rw [Measure.restrict_univ]
      exact hEtaTop.mul (r := ⊤) (hχD j)
    have hZ : ∀ᵐ x ∂volume, x ∉ U z → Eη z x • classicalGradient χ x = 0 :=
      .of_forall fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hB z (hηSup z hm))), zero_smul]
    refine (integrable_dot_supported he hηd (hQ z) hZ).congr (.of_forall fun x => ?_)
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
    have hηc : HasCompactSupport (Eη z) :=
      (PDE.isCompact_euclideanClosedBall (latticePoint z) (by positivity : 0 ≤ 1.02 * S)).of_isClosed_subset
        (isClosed_tsupport _) (fun x hx =>
          (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le
            (by positivity : 0 ≤ 1.02 * S)).mpr (hηSup z hx).le)
    have hO := isOpen_current_ball (latticePoint z) (6 * S)
    let ψ₀ := lipH10 hO (hLip z) hL hηc ((hηSup z).trans hNear₂)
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
        image_eq_zero_of_notMem_tsupport (fun h => hxB (hηSup z h)), smul_zero, zero_smul, add_zero]
    have hTest := hFlat E η Λ kit dat n σ Pm st ω ν z hKit hstand hH hDlam
      (htrial z).1 (htrial z).2 ψ hψS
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
      have hsub : Function.support (fun z => Eη z x • Q z x) ⊆ ↑t := by
        intro z hz
        by_contra hn
        have hB' : x ∉ B z := fun hy => hn (ht x hx z hy)
        exact hz (by
          change Eη z x • Q z x = 0
          rw [image_eq_zero_of_notMem_tsupport (fun hm => hB' (hηSup z hm)), zero_smul])
      rw [finsum_eq_sum_of_support_subset (fun z => Eη z x • Q z x) hsub, vecDot_current_finsetSum]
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
  have hweak := hWeak.2.2 χ hχ hχc
  change (∫ x, dat.divJ ν x * χ x) = -(∫ x, vecDot (J x) (classicalGradient χ x)) at hweak
  simp only [smul_eq_mul]
  rw [show (fun x => χ x * dat.divJ ν x) = fun x => dat.divJ ν x * χ x from
    funext fun _ => mul_comm _ _, hweak]
  exact neg_eq_of_add_eq_zero_left (by rw [add_comm]; exact hpairSum)

end IsotropicDrift.Construction

end
