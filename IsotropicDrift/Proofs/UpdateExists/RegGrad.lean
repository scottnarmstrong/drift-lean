/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.RegDelta
public import IsotropicDrift.Proofs.UpdateExists.RegBasic
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp

/-!
# The product-rule gradient of `η_z 𝒲φ_z` is in `L^{2d}` (Section 11)

`η_z` has compact support in `B_{1.02 S}(z)`, `∇φ*_z ∈ L^{2d}` on compact subsets of `B_{6S}(z)` and
`φ*_z` is locally bounded there (Morrey); so every term of the product-rule gradient is in `L^{2d}`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

theorem linb_capTheta_cases (z : Fin d → ℤ) :
    capTheta p dat n σ Pm st ω ν z = 1 ∨ capTheta p dat n σ Pm st ω ν z = 0 := by
  unfold capTheta
  split_ifs <;> simp

/-- The terms of the product-rule gradient of `ψ_ν` are in `L^{2d}`. -/
theorem linb_gradTerm_memLp (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hA : UpdResAE p kit dat n σ Pm st ω ν) (hdat : UpdateLinearBlock p kit dat n σ Pm st ω)
    (hν : ν < nSub d) (z : Fin d → ℤ) (j : Fin d) :
    MemLp (fun x => updResGradTerm p dat n σ Pm st ω ν z x j) (2 * d : ℕ) volume := by
  classical
  set S := substepScale p n (ν + 1) with hSdef
  have hS : 0 < S := hG.scale_pos ν
  set C := closedEBall (latticePoint z) (1.02 * S) with hCdef
  set U := eBall (latticePoint z) (6 * S) with hUdef
  have hCc : IsCompact C := linb_isCompact_closedEBall _ (by positivity)
  have hU : IsOpen U := linb_isOpen_eBall _ _
  have hCU : C ⊆ U := linb_closedEBall_subset_eBall (by linarith only [hS])
  have : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr hCc.measure_lt_top.ne
  obtain ⟨hsol, hloc⟩ := (hdat.2.2.2.2 ν hν).1 z
  obtain ⟨M, hM⟩ := linb_trial_bdd hd hU hsol hloc hCc hCU
  have hu : MemLp (dat.phi ν z) 2 (volume.restrict U) := hsol.2.2.2.1
  have hDu : ∀ k, MemLp (fun x => dat.dphi ν z x k) 2 (volume.restrict U) := hsol.2.2.2.2.1
  have hθ := linb_capTheta_cases (p := p) (dat := dat) (n := n) (σ := σ) (Pm := Pm) (st := st)
    (ω := ω) (ν := ν) z
  set e := etaPart st S z with hedef
  set De := dat.deta ν z with hDedef
  have he0 : ∀ x ∉ C, e x = 0 := fun x hx => hG.eta_eq_zero ν z fun h =>
    hx (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).le
  have hDe0 : ∀ᵐ x ∂volume, x ∉ C → De x = 0 := hA.deta_far.mono fun x hx hxC => hx z hxC
  have hecompact : HasCompactSupport e := HasCompactSupport.intro hCc he0
  have heTop : MemLp e ⊤ volume := (hA.eta_continuous z).memLp_of_hasCompactSupport hecompact
  have hDeTop (j : Fin d) : MemLp (fun x => De x j) ⊤ volume := by
    have h := ((hdat.2.2.2.1 ν hν z).1) j
    rwa [Measure.restrict_univ] at h
  -- the value `f`
  have hfTop : MemLp (trialPhi p dat n σ Pm st ω ν z) ⊤ (volume.restrict C) := by
    refine memLp_top_of_bound ?_ |M| ?_
    · have := (hu.const_mul (capTheta p dat n σ Pm st ω ν z)).mono_measure (Measure.restrict_mono hCU le_rfl)
      exact this.aestronglyMeasurable
    · filter_upwards [hM] with x hx
      unfold trialPhi
      rw [Real.norm_eq_abs, abs_mul]
      rcases hθ with h | h
      · rw [h]; simp only [abs_one, one_mul]; exact hx.trans (le_abs_self M)
      · rw [h]; simp
  have hDf (j : Fin d) : MemLp (fun x => trialDPhi p dat n σ Pm st ω ν z x j) (2 * d : ℕ)
      (volume.restrict C) := by
    have := ((hloc C hCc hCU j).const_mul (capTheta p dat n σ Pm st ω ν z))
    exact this
  have hI := hG.index_finite S z
  have hlam (i : Label d) (hi : i ∈ annIndex p st S z) : MemLp (lamAnn p st i) ⊤ volume := by
    have hir := hi.1
    obtain ⟨hr, _, hsupp⟩ := hG.root i hir
    obtain ⟨hLip, hs, _⟩ := lamAnn_eucLip_of_ramp_support p st hir hr hsupp
    have hlcont := hLip.continuous (show 0 ≤ 5 / i.radius by positivity)
    have hlcompact : HasCompactSupport (lamAnn p st i) := by
      refine HasCompactSupport.intro
        (linb_isCompact_closedEBall i.center (by positivity : 0 ≤ 1.39 * i.radius))
        fun x hx => image_eq_zero_of_notMem_tsupport fun hm => hx ?_
      exact (show vecEuclideanNorm (x - i.center) < 1.39 * i.radius from hs hm).le
    exact hlcont.memLp_of_hasCompactSupport hlcompact
  have hdlam (i : Label d) (hi : i ∈ annIndex p st S z) (j : Fin d) :
      MemLp (fun x => dat.dlam i x j) ⊤ volume := by
    have h := (hdat.2.2.1 i hi.1).1 j
    rwa [Measure.restrict_univ] at h
  have hterm : ∀ x, updResGradTerm p dat n σ Pm st ω ν z x j =
      (trialPhi p dat n σ Pm st ω ν z x - ∑ i ∈ hI.toFinset, lamAnn p st i x *
        (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i)) * De x j +
      e x * (trialDPhi p dat n σ Pm st ω ν z x j - ∑ i ∈ hI.toFinset,
        (lamAnn p st i x * trialDPhi p dat n σ Pm st ω ν z x j +
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) *
            dat.dlam i x j)) := by
    intro x
    unfold updResGradTerm
    rw [finsum_mem_eq_finite_toFinset_sum _ hI, finsum_mem_eq_finite_toFinset_sum _ hI]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply]
    rfl
  have hμ : MemLp (fun x => updResGradTerm p dat n σ Pm st ω ν z x j) (2 * d : ℕ)
      (volume.restrict C) := by
    have hA' : MemLp (fun x => trialPhi p dat n σ Pm st ω ν z x - ∑ i ∈ hI.toFinset,
        lamAnn p st i x * (trialPhi p dat n σ Pm st ω ν z x -
          meanPhiAnn p dat n σ Pm st ω ν z i)) ⊤ (volume.restrict C) :=
      hfTop.sub (memLp_finsetSum _ fun i hi =>
        ((hlam i (hI.mem_toFinset.mp hi)).restrict C).fun_mul (hfTop.sub (memLp_const _)))
    have hB' : MemLp (fun x => trialDPhi p dat n σ Pm st ω ν z x j - ∑ i ∈ hI.toFinset,
        (lamAnn p st i x * trialDPhi p dat n σ Pm st ω ν z x j +
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) *
            dat.dlam i x j)) (2 * d : ℕ) (volume.restrict C) :=
      (hDf j).sub (memLp_finsetSum _ fun i hi =>
        (((hlam i (hI.mem_toFinset.mp hi)).restrict C).fun_mul (hDf j)).add
          (((hfTop.sub (memLp_const _)).fun_mul
            ((hdlam i (hI.mem_toFinset.mp hi) j).restrict C)).mono_exponent le_top))
    have h1' : MemLp _ (⊤ : ℝ≥0∞) (volume.restrict C) :=
      hA'.fun_mul ((hDeTop j).restrict C)
    have h1 := h1'.mono_exponent (p := ((2 * d : ℕ) : ℝ≥0∞)) le_top
    have h2 : MemLp _ ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict C) :=
      (heTop.restrict C).fun_mul hB'
    simp_rw [hterm]
    exact h1.add h2
  have hind : MemLp (C.indicator fun x => updResGradTerm p dat n σ Pm st ω ν z x j)
      (2 * d : ℕ) volume := (memLp_indicator_iff_restrict hCc.measurableSet).mpr hμ
  refine hind.ae_eq ?_
  filter_upwards [hDe0] with x hx
  by_cases hxC : x ∈ C
  · rw [indicator_of_mem hxC]
  · rw [indicator_of_notMem hxC, hterm x, he0 x hxC, hx hxC]
    simp

/-- The product-rule gradient of `ψ_ν` is in `L^{2d}` on compact sets. -/
theorem linb_gradPsi_locLp (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hA : UpdResAE p kit dat n σ Pm st ω ν) (hdat : UpdateLinearBlock p kit dat n σ Pm st ω)
    (hν : ν < nSub d) {K : Set (Vec d)} (hK : IsCompact K) (j : Fin d) :
    MemLp (fun x => updResGradPsi p dat n σ Pm st ω ν x j) (2 * d : ℕ) (volume.restrict K) := by
  classical
  set S := substepScale p n (ν + 1) with hSdef
  obtain ⟨t, ht⟩ := updRes_finite_lattice hK (1.02 * S)
  have hmem : MemLp (fun x => ∑ z ∈ t, updResGradTerm p dat n σ Pm st ω ν z x j) (2 * d : ℕ)
      volume := memLp_finsetSum _ fun z _ => linb_gradTerm_memLp hd hG hA hdat hν z j
  refine (hmem.mono_measure Measure.restrict_le_self).ae_eq ?_
  filter_upwards [ae_restrict_of_ae hA.deta_far, ae_restrict_mem hK.measurableSet] with x hx hxK
  have hzero : ∀ z : Fin d → ℤ, z ∉ t → updResGradTerm p dat n σ Pm st ω ν z x = 0 := by
    intro z hzt
    have hfar : x ∉ closedEBall (latticePoint z) (1.02 * S) := fun h => hzt (ht z x hxK h)
    have he : etaPart st S z x = 0 := hG.eta_eq_zero ν z fun h =>
      hfar (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).le
    unfold updResGradTerm
    rw [hx z hfar, he, smul_zero, zero_smul, add_zero]
  unfold updResGradPsi
  rw [finsum_eq_sum_of_support_subset (s := t) _ (fun z hzs => by
    by_contra hzt
    exact hzs (hzero z hzt)), Finset.sum_apply]

end IsotropicDrift.Construction

end
