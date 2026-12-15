/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateLinReg.Balls
public import IsotropicDrift.Proofs.UpdateResidual.Trials
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Proofs.UpdateBounds.TrialValue

/-!
# The gradient of `ψ_ν` is in `L^{2d}_loc` (Section 11)

The product-rule gradient `updResGradPsi` of `ψ_ν = Σ_z η_z 𝒲φ_z` has, for each `z`, a term which
vanishes off `B̄_{1.02 S}(z)` and on that ball is a bounded function times `L^∞` data plus a bounded
function times `∇φ_z ∈ L^{2d}`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

private theorem linreg_memLp_of_restrict {C : Set (Vec d)} (hC : MeasurableSet C) {f : Vec d → ℝ}
    {q : ℝ≥0∞} (hf : MemLp f q (volume.restrict C)) (h0 : ∀ᵐ x ∂volume, x ∉ C → f x = 0) :
    MemLp f q volume := by
  have hind : f =ᵐ[volume] C.indicator f := by
    filter_upwards [h0] with x hx
    by_cases hxC : x ∈ C
    · rw [indicator_of_mem hxC]
    · rw [indicator_of_notMem hxC, hx hxC]
  exact MemLp.ae_eq hind.symm ((memLp_indicator_iff_restrict hC).mpr hf)

private theorem linreg_closedEBall_compact (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (closedEBall x r) := by
  have : closedEBall x r = euclideanClosedBall x r :=
    Set.ext fun _ => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm
  rw [this]
  exact isCompact_euclideanClosedBall x hr

private theorem linreg_closedEBall_closed (x : Vec d) (r : ℝ) : IsClosed (closedEBall x r) :=
  isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- Each term of the product-rule gradient of `ψ_ν` is in `L^{2d}`. -/
theorem updRes_gradTerm_memLp (hG : UpdResGeom p n st) (hA : UpdResAE p kit dat n σ Pm st ω ν)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d) (z : Fin d → ℤ) (i : Fin d) :
    MemLp (fun x => updResGradTerm p dat n σ Pm st ω ν z x i) (2 * d : ℕ) volume := by
  let S := substepScale p n (ν + 1)
  have hS : 0 < S := hG.scale_pos ν
  let C := closedEBall (latticePoint z) (1.02 * S)
  let U := eBall (latticePoint z) (6 * S)
  have hCc : IsCompact C := linreg_closedEBall_compact _ (by positivity)
  have hCU : C ⊆ U := fun x (hx : vecEuclideanNorm (x - latticePoint z) ≤ 1.02 * S) =>
    show vecEuclideanNorm (x - latticePoint z) < 6 * S from hx.trans_lt (by linarith only [hS])
  have hC2 : C ⊆ eBall (latticePoint z) (2 * S) := fun x (hx : vecEuclideanNorm (x - latticePoint z) ≤ 1.02 * S) =>
    show vecEuclideanNorm (x - latticePoint z) < 2 * S from hx.trans_lt (by linarith only [hS])
  have hfin : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr hCc.measure_lt_top.ne
  set μ : Measure (Vec d) := volume.restrict C with hμ
  have hI := hG.index_finite S z
  let e := etaPart st S z
  let De := dat.deta ν z
  let θ := capTheta p dat n σ Pm st ω ν z
  let f := trialPhi p dat n σ Pm st ω ν z
  have he0 : ∀ x ∉ C, e x = 0 := fun x hx => hG.eta_eq_zero ν z fun h =>
    hx (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).le
  have he : MemLp e ⊤ volume :=
    (hA.eta_continuous z).memLp_of_hasCompactSupport (HasCompactSupport.intro hCc he0)
  have hDe : MemLp (fun x => De x i) ⊤ volume := by
    have h := ((hdat.2.2.2.1 ν hν z).1) i
    rwa [Measure.restrict_univ] at h
  have htr := ((hdat.2.2.2.2.1 ν hν).1 z)
  obtain ⟨_, _, _, hu, hDu, _, _⟩ := htr.1
  have hfm : AEStronglyMeasurable f μ :=
    ((hu.const_mul θ).aestronglyMeasurable).mono_measure (Measure.restrict_mono hCU le_rfl)
  have hf : MemLp f ⊤ μ := by
    refine MemLp.of_bound hfm (capThreshold p n) ?_
    have h := trialPhi_ae_le p dat n σ Pm st ω ν z
    exact ae_restrict_of_ae_restrict_of_subset hC2 (h.mono fun x hx => by
      rw [Real.norm_eq_abs]; exact hx)
  have hDf : MemLp (fun x => θ * dat.dphi ν z x i) (2 * d : ℕ) μ :=
    ((htr.2 C hCc hCU i).const_mul θ)
  have hl (l : Label d) (hl : l ∈ annIndex p st S z) : MemLp (lamAnn p st l) ⊤ volume := by
    have hir := hl.1
    obtain ⟨hr, _, hsupp⟩ := hG.root l hir
    obtain ⟨hLip, hs, _⟩ := lamAnn_eucLip_of_ramp_support p st hir hr hsupp
    have hlcont := hLip.continuous (show 0 ≤ 5 / l.radius by positivity)
    exact hlcont.memLp_of_hasCompactSupport (HasCompactSupport.intro
      (linreg_closedEBall_compact l.center (by positivity : 0 ≤ 1.39 * l.radius))
      fun x hx => image_eq_zero_of_notMem_tsupport fun hm => hx
        (show vecEuclideanNorm (x - l.center) < 1.39 * l.radius from hs hm).le)
  have hDl (l : Label d) (hl : l ∈ annIndex p st S z) : MemLp (fun x => dat.dlam l x i) ⊤ volume := by
    have h := (hdat.2.2.1 l hl.1).1 i
    rwa [Measure.restrict_univ] at h
  have hmeanC (l : Label d) : MemLp (fun _ : Vec d => meanPhiAnn p dat n σ Pm st ω ν z l) ⊤ μ :=
    memLp_const _
  -- the two brackets on `C`
  have hA1 : MemLp (fun x => f x - ∑ l ∈ hI.toFinset, lamAnn p st l x *
      (f x - meanPhiAnn p dat n σ Pm st ω ν z l)) ⊤ μ := by
    refine hf.sub (memLp_finsetSum _ fun l hlm => ?_)
    exact ((hl l (hI.mem_toFinset.mp hlm)).restrict C).fun_mul (hf.sub (hmeanC l))
  have hA2 : MemLp (fun x => θ * dat.dphi ν z x i - ∑ l ∈ hI.toFinset,
      (lamAnn p st l x * (θ * dat.dphi ν z x i) + (f x - meanPhiAnn p dat n σ Pm st ω ν z l) *
        dat.dlam l x i)) (2 * d : ℕ) μ := by
    refine hDf.sub (memLp_finsetSum _ fun l hlm => ?_)
    have hlm' := hI.mem_toFinset.mp hlm
    refine MemLp.add ?_ ?_
    · exact ((hl l hlm').restrict C).fun_mul hDf
    · exact (((hf.sub (hmeanC l)).fun_mul ((hDl l hlm').restrict C)).mono_exponent le_top)
  have hmain : MemLp (fun x => updResGradTerm p dat n σ Pm st ω ν z x i) (2 * d : ℕ) μ := by
    have hval : (fun x => updResGradTerm p dat n σ Pm st ω ν z x i) = fun x =>
        (f x - ∑ l ∈ hI.toFinset, lamAnn p st l x *
          (f x - meanPhiAnn p dat n σ Pm st ω ν z l)) * De x i +
        e x * (θ * dat.dphi ν z x i - ∑ l ∈ hI.toFinset,
          (lamAnn p st l x * (θ * dat.dphi ν z x i) +
            (f x - meanPhiAnn p dat n σ Pm st ω ν z l) * dat.dlam l x i)) := by
      funext x
      unfold updResGradTerm
      rw [finsum_mem_eq_finite_toFinset_sum _ hI, finsum_mem_eq_finite_toFinset_sum _ hI]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        trialDPhi]
      rfl
    rw [hval]
    refine MemLp.add ?_ ?_
    · exact ((hA1.fun_mul (hDe.restrict C)).mono_exponent le_top)
    · exact ((he.restrict C).fun_mul hA2)
  refine linreg_memLp_of_restrict (linreg_closedEBall_closed _ _).measurableSet hmain ?_
  filter_upwards [hA.deta_far] with x hx hxC
  unfold updResGradTerm
  have he' : etaPart st (substepScale p n (ν + 1)) z x = 0 := he0 x hxC
  rw [hx z hxC, he']
  simp

/-- `ψ_ν` is `NlW1` (Section 11) once it is bounded almost everywhere (Section 11). -/
theorem nlW1_psi (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hA : UpdResAE p kit dat n σ Pm st ω ν) (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hν : ν < nSub d) {B : ℝ} (hB : ∀ᵐ x ∂volume, |psiNu p dat n σ Pm st ω ν x| ≤ B) :
    NlW1 (psiNu p dat n σ Pm st ω ν) (updResGradPsi p dat n σ Pm st ω ν) := by
  have h := updRes_psi_h1 hG hA hdat hν
  refine nlW1_of_h1_lp hd h (fun K hK hKU => ?_) (fun i K hK hKU => ?_)
  · have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact MemLp.of_bound (h.1 K hK hKU).aestronglyMeasurable B
      ((ae_restrict_of_ae hB).mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
  · let S := substepScale p n (ν + 1)
    obtain ⟨t, ht⟩ := updRes_finite_lattice hK (1.02 * S)
    have hsum : MemLp (fun x => ∑ z ∈ t, updResGradTerm p dat n σ Pm st ω ν z x i) (2 * d : ℕ)
        (volumeOn K) :=
      (memLp_finsetSum t fun z _ => updRes_gradTerm_memLp hG hA hdat hν z i).restrict K
    refine hsum.ae_eq ?_
    refine (ae_restrict_iff' hK.measurableSet).mpr ?_
    filter_upwards [hA.deta_far] with x hx hxK
    have hz : ∀ z : Fin d → ℤ, z ∉ t → updResGradTerm p dat n σ Pm st ω ν z x = 0 := by
      intro z hzt
      have hfar : x ∉ closedEBall (latticePoint z) (1.02 * S) := fun h => hzt (ht z x hxK h)
      have he : etaPart st S z x = 0 := hG.eta_eq_zero ν z fun h =>
        hfar (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).le
      unfold updResGradTerm
      rw [hx z hfar, he, smul_zero, zero_smul, add_zero]
    have : updResGradPsi p dat n σ Pm st ω ν x = ∑ z ∈ t, updResGradTerm p dat n σ Pm st ω ν z x :=
      finsum_eq_sum_of_support_subset _ fun z hzs => by
        by_contra hzt
        exact hzs (hz z hzt)
    rw [this, Finset.sum_apply]

end IsotropicDrift.Construction

end
