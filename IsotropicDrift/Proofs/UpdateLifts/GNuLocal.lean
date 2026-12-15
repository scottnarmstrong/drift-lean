/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateLinear.GNu
import IsotropicDrift.Proofs.UpdateLinear.HoleGeometry
import IsotropicDrift.Proofs.UpdateLifts.TrialCoeffLocal
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `𝐠_ν ∈ L^{2d}_loc` (Section 11)

`𝐠_ν = a_n^{Z,t} Σ_z φ_z ∇η_z + Φ_S * 𝐉_ν - ∇Γ_S * ∇·𝐉_ν` is in `L^{2d}` on every compact set:
the capped trials are bounded by `C_cap L^{1/n_sub} ε_n L^{-5/4}` on `B_{2S}(z)` (the cap `ϑ_z`),
`Σ_z S|∇η_z| ≤ C`, `a_n^Z` is bounded on compact sets, and the two convolutions are bounded since
`𝐉_ν, ∇·𝐉_ν ∈ L^{2d}_loc`. (This is the global version of `gNu_memLp`, which is stated on a hole
missing the mask.)
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The capped trial value is bounded by the cap threshold a.e. on `B_{2S}(z)`: if `ϑ_z = 1` the
essential supremum of `φ*_z` there is at most the threshold, and otherwise `φ_z = 0`. -/
theorem trialPhi_ae_le_capThreshold (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ)
    (hm : AEStronglyMeasurable (dat.phi ν z)
      (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1))))) :
    ∀ᵐ x ∂volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1))),
      |trialPhi p dat n σ Pm st ω ν z x| ≤ capThreshold p n := by
  have hA : 0 ≤ capThreshold p n := by
    have hr (k : ℕ) : 0 < p.S.r k := by unfold ScaleParameters.r; positivity
    have hL : 0 < p.S.bigL n := div_pos (hr _) (hr _)
    have he : 0 < p.S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
    unfold capThreshold
    exact (mul_pos (mul_pos (mul_pos p.E.cCap_pos (Real.rpow_pos_of_pos hL _)) he)
      (Real.rpow_pos_of_pos hL _)).le
  unfold trialPhi capTheta
  split
  · rename_i h
    have hcap : eLpNorm (dat.phi ν z) ⊤
        (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1)))) ≤
        ENNReal.ofReal (capThreshold p n) := (le_self_add.trans le_self_add).trans h
    filter_upwards [ae_le_eLpNormEssSup (f := dat.phi ν z)
      (μ := volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1))))] with y hy
    rw [one_mul, ← Real.norm_eq_abs]
    rw [eLpNorm_exponent_top hm] at hcap
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp ((ofReal_norm (dat.phi ν z y)).le.trans
      (hy.trans hcap))
  · exact Eventually.of_forall fun x => by simpa only [zero_mul, abs_zero] using hA

/-- **`𝐠_ν ∈ L^{2d}_loc`** (Section 11). For the data of substep `ν`: the trials solve the
Dirichlet problems on `B_{6S}(z)`, the weights have their weak gradients, and `𝐉_ν`, `∇·𝐉_ν` are in
`L^{2d}_loc` (clause (iii)), the current `𝐠_ν` is in `L^{2d}` on every compact set. -/
theorem gNu_memLp_compact (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      MollifierSpec kit.mollifier → IsAdmissibleHierarchy T n st.labels → 1 ≤ Λ →
      InRealizationSpace Λ ω → |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ z : Fin d → ℤ, IsDirichletSolution (eBall (latticePoint z) (6 * S))
        (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z)) →
      IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) →
      (∀ K : Set (Vec d), IsCompact K →
        VecMemLp (2 * d : ℕ) K (jNu p kit dat n σ Pm st ω ν) ∧
        MemLp (dat.divJ ν) (2 * d : ℕ) (volume.restrict K)) →
      ∀ Kc : Set (Vec d), IsCompact Kc →
        VecMemLp (2 * d : ℕ) Kc (gNu p kit dat n σ Pm st ω ν) := by
  classical
  obtain ⟨Cw, hCw, hweights⟩ := etaPart_weak_gradient_bounds hd
  apply ForHierarchyScales.mono (update_partition_scale_margins hd |>.and hweights)
  intro K α T ⟨hscale, hw⟩ E η Λ kit dat n σ Pm st ω ν
  dsimp only
  intro hΦ hH hΛ1 hΛ hσ hPm hrep hρ hskew hdeta htrial hJ hJloc Kc hKc
  have hphi (z : Fin d → ℤ) := (htrial z).2.2.2.1
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  obtain ⟨hs, hr, hcap, _⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hσpos : 0 < σ := by
    have := K.cEff_le
    linarith only [(abs_le.mp hσ).1, this]
  obtain ⟨hmeas, hbdd⟩ := trialCoeff_measurable_locBdd (p := p) hΛ hΛ1 hσpos hPm hrep hρ hskew
  obtain ⟨Mc, hMc⟩ := hbdd Kc hKc
  have hKm : MeasurableSet Kc := hKc.measurableSet
  have hKb : Bornology.IsBounded Kc := hKc.isBounded
  -- a bound for the Euclidean norm on `Kc`
  obtain ⟨RE, hRE⟩ := hKc.exists_bound_of_continuousOn
    (continuous_vecEuclideanNorm.continuousOn (s := Kc))
  have hRE' : ∀ x ∈ Kc, vecEuclideanNorm x ≤ RE := fun x hx =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hRE x hx)
  -- the compact set carrying the convolutions
  let K' : Set (Vec d) := Metric.closedBall 0 (RE + S)
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hDK : ∀ x ∈ Kc, eBall x S ⊆ K' := by
    intro x hx y hy
    have h2 : vecEuclideanNorm (y - x) < S := hy
    have h3 := euclidean_dist_triangle y x 0
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_vecEuclideanNorm y).trans ?_
    have h4 : vecEuclideanNorm (y - 0) = vecEuclideanNorm y := by rw [sub_zero]
    have h5 : vecEuclideanNorm (x - 0) = vecEuclideanNorm x := by rw [sub_zero]
    linarith only [h2, h3, h4, h5, hRE' x hx]
  intro j
  have hconv := gNu_convolution_memLp hd kit hΦ hS hJ.1 hJ.2.1 hKm hKb K' hDK
    (hJloc K' hK').1 (hJloc K' hK').2 j
  -- the first term
  let Zb := (finite_lattice_near (0 : Vec d) (RE + 1.02 * S + 1)).toFinset
  have hnear : ∀ x ∈ Kc, ∀ z : Fin d → ℤ, x ∈ eBall (latticePoint z) (1.02 * S) → z ∈ Zb := by
    intro x hx z hz
    refine (finite_lattice_near (0 : Vec d) (RE + 1.02 * S + 1)).mem_toFinset.mpr ?_
    have h3 := euclidean_dist_triangle 0 x (latticePoint z)
    have h4 : vecEuclideanNorm (x - latticePoint z) < 1.02 * S := hz
    have h5 : vecEuclideanNorm (0 - x) = vecEuclideanNorm x := by
      rw [vecEuclideanNorm_sub_comm, sub_zero]
    show vecEuclideanNorm (0 - latticePoint z) < RE + 1.02 * S + 1
    linarith only [h3, h4, h5, hRE' x hx]
  have hweightsae := hw n st S hH hr hcap (fun z => dat.deta ν z) hdeta
  have hB1 (z : Fin d → ℤ) : MeasurableSet (eBall (latticePoint z) (1.02 * S)) :=
    (eBall_isOpen _ _).measurableSet
  have hB12 (z : Fin d → ℤ) : eBall (latticePoint z) (1.02 * S) ⊆
      eBall (latticePoint z) (2 * S) := fun x hx => by
    have h2 : vecEuclideanNorm (x - latticePoint z) < 1.02 * S := hx
    show vecEuclideanNorm (x - latticePoint z) < 2 * S
    linarith only [h2, hS]
  have hB26 (z : Fin d → ℤ) : eBall (latticePoint z) (2 * S) ⊆
      eBall (latticePoint z) (6 * S) := fun x hx => by
    have h2 : vecEuclideanNorm (x - latticePoint z) < 2 * S := hx
    show vecEuclideanNorm (x - latticePoint z) < 6 * S
    linarith only [h2, hS]
  -- the trial value, cut off to `B_{1.02 S}(z)` where `η_z` lives
  let φ' (z : Fin d → ℤ) : Vec d → ℝ :=
    (eBall (latticePoint z) (1.02 * S)).indicator (trialPhi p dat n σ Pm st ω ν z)
  have hphim2 (z : Fin d → ℤ) : AEStronglyMeasurable (trialPhi p dat n σ Pm st ω ν z)
      (volume.restrict (eBall (latticePoint z) (2 * S))) :=
    (((hphi z).aestronglyMeasurable.mono_measure (Measure.restrict_mono (hB26 z) le_rfl))).const_mul _
  have hcapae : ∀ᵐ x ∂volume, ∀ z, |φ' z x| ≤ capThreshold p n := by
    rw [ae_all_iff]
    intro z
    have hA : 0 ≤ capThreshold p n := by
      have hr (k : ℕ) : 0 < p.S.r k := by unfold ScaleParameters.r; positivity
      have hL : 0 < p.S.bigL n := div_pos (hr _) (hr _)
      have he : 0 < p.S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
      unfold capThreshold
      exact (mul_pos (mul_pos (mul_pos p.E.cCap_pos (Real.rpow_pos_of_pos hL _)) he)
        (Real.rpow_pos_of_pos hL _)).le
    have h := trialPhi_ae_le_capThreshold p dat n σ Pm st ω ν z
      ((hphi z).aestronglyMeasurable.mono_measure (Measure.restrict_mono (hB26 z) le_rfl))
    have h' := ae_restrict_iff' (eBall_isOpen (latticePoint z) (2 * S)).measurableSet |>.mp h
    filter_upwards [h'] with x hx
    by_cases hxz : x ∈ eBall (latticePoint z) (1.02 * S)
    · simp only [φ', indicator_of_mem hxz]
      exact hx (hB12 z hxz)
    · simp only [φ', indicator_of_notMem hxz, abs_zero]
      exact hA
  have hfirst : MemLp (fun x => matTVec (trialCoeff σ Pm st ω x)
      (∑ᶠ z : Fin d → ℤ, φ' z x • dat.deta ν z x) j) (2 * d : ℕ) (volume.restrict Kc) := by
    refine gNu_first_term_memLp hKb _ φ'
      (fun z => dat.deta ν z) (trialCoeff σ Pm st ω) Zb (A := capThreshold p n)
      (B1 := Cw / S ^ d / S) (Mc := Mc) ?_ ?_ ?_ ?_ ?_ ?_ j
    · filter_upwards [ae_restrict_of_ae hweightsae, ae_restrict_mem hKm] with x hx hxK z hz
      refine hx.2.2.1 z fun hxz => hz ?_
      exact hnear x hxK z hxz
    · filter_upwards [ae_restrict_of_ae hweightsae, ae_restrict_of_ae hcapae] with x hx hc z hz
      refine ⟨?_, hc z⟩
      have h1 := (hx.1 z)
      have h2 := etaPart_nonneg st S z x
      have h3 : S * vecEuclideanNorm (dat.deta ν z x) ≤ Cw / S ^ d := by linarith only [h1, h2]
      rw [le_div_iff₀ hS]
      linarith only [h3, mul_comm S (vecEuclideanNorm (dat.deta ν z x))]
    · intro z _
      exact ((aestronglyMeasurable_indicator_iff (hB1 z)).mpr
        ((hphim2 z).mono_measure (Measure.restrict_mono (hB12 z) le_rfl))).mono_measure
        Measure.restrict_le_self
    · intro z i
      have := (hdeta z).1 i
      simpa only [Measure.restrict_univ] using
        this.aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ Kc) le_rfl)
    · intro i j'
      exact (continuous_apply j').comp_aestronglyMeasurable
        ((continuous_apply i).comp_aestronglyMeasurable
          (hmeas.mono_measure Measure.restrict_le_self))
    · filter_upwards [hMc] with x hx i j'
      exact Foundations.abs_apply_le_of_norm_matVecMul_le hx i j'
  have hfirst' : MemLp (fun x => matTVec (trialCoeff σ Pm st ω x)
      (∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x) j) (2 * d : ℕ)
      (volume.restrict Kc) := by
    refine hfirst.ae_eq ?_
    filter_upwards [ae_restrict_of_ae hweightsae] with x hx
    have : (∑ᶠ z : Fin d → ℤ, φ' z x • dat.deta ν z x) =
        ∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x := by
      refine finsum_congr fun z => ?_
      by_cases hxz : x ∈ eBall (latticePoint z) (1.02 * S)
      · simp only [φ', indicator_of_mem hxz]
      · rw [hx.2.2.1 z hxz, smul_zero, smul_zero]
    rw [this]
  exact (hfirst'.add hconv.1).sub hconv.2

end IsotropicDrift.Construction

end
