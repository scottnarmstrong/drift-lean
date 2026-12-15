/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateLinear.Closure
import IsotropicDrift.Proofs.UpdateLinear.Conv
import IsotropicDrift.Proofs.UpdateLinear.CoeffBound
import IsotropicDrift.Proofs.UpdateLinear.HoleGeometry
import IsotropicDrift.Proofs.UpdateLinear.Helpers
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.TrialCap
import IsotropicDrift.Foundations.UpdateKernel.Distribution
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The source `𝐠_ν` of the linear correction is in `L^{2d}` on the hole (Section 11)

On a hole `D` missing `𝒫_n^-`, `𝐠_ν = a_nᵗ Σ_z φ_z ∇η_z + Φ_S * 𝐉_ν - ∇Γ_S * ∇·𝐉_ν`. The first term is
bounded (the capped trials are bounded by `C_cap L^{1/n_sub} ε_n L^{-5/4}` on `B_{2S}(z)`, the
weights satisfy `Σ_z S|∇η_z| ≤ C`, and `a_n` has bounded entries on `D`); the two convolutions are
measurable and bounded on `D` by `exists_update_convolution_bounds` since `𝐉_ν, ∇·𝐉_ν ∈ L^{2d}_loc`.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The two convolution terms of `𝐠_ν` are in `L^{2d}(D)` for a bounded measurable `D`. -/
theorem gNu_convolution_memLp (hd : 3 ≤ d) (kit : Kit d) (hΦ : MollifierSpec kit.mollifier)
    {S : ℝ} (hS : 0 < S) {J : Vec d → Vec d} {g : Vec d → ℝ}
    (hJl : LocallyIntegrable J volume) (hgl : LocallyIntegrable g volume)
    {Dset : Set (Vec d)} (hDm : MeasurableSet Dset) (hDb : Bornology.IsBounded Dset)
    (K' : Set (Vec d)) (hDK : ∀ x ∈ Dset, eBall x S ⊆ K')
    (hJK : VecMemLp (2 * d : ℕ) K' J) (hgK : MemLp g (2 * d : ℕ) (volume.restrict K')) (j : Fin d) :
    MemLp (fun x => ∫ y, mollifierScaled kit.mollifier S (x - y) * J y j) (2 * d : ℕ)
        (volume.restrict Dset) ∧
      MemLp (fun x => ∫ y, dGammaS kit S (x - y) j * g y) (2 * d : ℕ) (volume.restrict Dset) := by
  have : IsFiniteMeasure (volume.restrict Dset) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hDb.measure_lt_top⟩
  have hJj : LocallyIntegrable (fun x => J x j) volume :=
    locallyIntegrableOn_univ.mp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).locallyIntegrableOn_comp
        (hJl.locallyIntegrableOn univ))
  obtain ⟨C1, hC1⟩ := conv_bounds_on_set hd kit hΦ hS (hJK j) hDK
  obtain ⟨C2, hC2⟩ := conv_bounds_on_set hd kit hΦ hS hgK hDK
  have hmoll : Continuous (mollifierScaled kit.mollifier S) := by
    unfold mollifierScaled
    exact continuous_const.mul (hΦ.1.continuous.comp (continuous_id.const_smul S⁻¹))
  have hdG : AEStronglyMeasurable (fun y => dGammaS kit S y j) volume :=
    (measurable_fderiv_apply_const ℝ (gammaS kit S) (basisVec j)).aestronglyMeasurable
  refine ⟨MemLp.of_bound ?_ C1 ?_, MemLp.of_bound ?_ C2 ?_⟩
  · exact (aestronglyMeasurable_conv_mul hmoll.aestronglyMeasurable
      hJj.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  · exact ae_restrict_of_forall_mem hDm fun x hx => by
      rw [Real.norm_eq_abs]; exact (hC1 x hx).2
  · exact (aestronglyMeasurable_conv_mul hdG hgl.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  · exact ae_restrict_of_forall_mem hDm fun x hx => by
      rw [Real.norm_eq_abs]; exact (hC2 x hx).1 j

/-- The first term of `𝐠_ν`: a locally finite sum of bounded trials times bounded gradients,
multiplied by a bounded coefficient, is in `L^{p}` on a bounded measurable set. -/
theorem gNu_first_term_memLp {Dset : Set (Vec d)}
    (hDb : Bornology.IsBounded Dset) (p : ℝ≥0∞) {ι : Type*}
    (phiF : ι → Vec d → ℝ) (Dz : ι → Vec d → Vec d) (c : Vec d → Mat d) (Zb : Finset ι)
    {A B1 Mc : ℝ}
    (hz0 : ∀ᵐ x ∂volume.restrict Dset, ∀ z, z ∉ Zb → Dz z x = 0)
    (hbd : ∀ᵐ x ∂volume.restrict Dset, ∀ z ∈ Zb, vecEuclideanNorm (Dz z x) ≤ B1 ∧ |phiF z x| ≤ A)
    (hphim : ∀ z ∈ Zb, AEStronglyMeasurable (phiF z) (volume.restrict Dset))
    (hDm' : ∀ z, ∀ i, AEStronglyMeasurable (fun x => Dz z x i) (volume.restrict Dset))
    (hcm : ∀ i j, AEStronglyMeasurable (fun x => c x i j) (volume.restrict Dset))
    (hcb : ∀ᵐ x ∂volume.restrict Dset, ∀ i j, |c x i j| ≤ Mc) (j : Fin d) :
    MemLp (fun x => matTVec (c x) (∑ᶠ z, phiF z x • Dz z x) j) p (volume.restrict Dset) := by
  classical
  have : IsFiniteMeasure (volume.restrict Dset) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hDb.measure_lt_top⟩
  have hVeq : ∀ᵐ x ∂volume.restrict Dset,
      (∑ᶠ z, phiF z x • Dz z x) = ∑ z ∈ Zb, phiF z x • Dz z x := by
    filter_upwards [hz0] with x hx
    refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
    by_contra hzb
    exact hz (by simp only [hx z hzb, smul_zero])
  have hexp : ∀ x, matTVec (c x) (∑ z ∈ Zb, phiF z x • Dz z x) j =
      ∑ i, c x i j * ∑ z ∈ Zb, phiF z x * Dz z x i := by
    intro x
    simp only [matTVec, matVecMul, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hae : (fun x => matTVec (c x) (∑ᶠ z, phiF z x • Dz z x) j) =ᵐ[volume.restrict Dset]
      fun x => ∑ i, c x i j * ∑ z ∈ Zb, phiF z x * Dz z x i := by
    filter_upwards [hVeq] with x hx
    rw [hx, hexp]
  refine MemLp.ae_eq hae.symm (MemLp.of_bound ?_ (d * |Mc| * (Zb.card * |A| * |B1|)) ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hcm i j).mul
      (Finset.aestronglyMeasurable_fun_sum _ fun z hz => (hphim z hz).mul (hDm' z i))
  · filter_upwards [hbd, hcb] with x hx hc
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |c x i j * ∑ z ∈ Zb, phiF z x * Dz z x i|
        ≤ ∑ _i : Fin d, |Mc| * (Zb.card * |A| * |B1|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          refine mul_le_mul ((hc i j).trans (le_abs_self Mc)) ?_ (abs_nonneg _) (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ z ∈ Zb, |phiF z x * Dz z x i| ≤ ∑ _z ∈ Zb, |A| * |B1| := by
                refine Finset.sum_le_sum fun z hz => ?_
                rw [abs_mul]
                exact mul_le_mul ((hx z hz).2.trans (le_abs_self A))
                  ((abs_apply_le_vecEuclideanNorm (Dz z x) i).trans
                    ((hx z hz).1.trans (le_abs_self B1))) (abs_nonneg _) (abs_nonneg _)
            _ = Zb.card * |A| * |B1| := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = d * |Mc| * (Zb.card * |A| * |B1|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
            mul_assoc]

/-- `𝐠_ν ∈ L^{2d}(D)` on a hole `D` missing `𝒫_n^-` (Section 11). -/
theorem gNu_memLp (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ) (D : Hole d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      MollifierSpec kit.mollifier → IsAdmissibleHierarchy T n st.labels → 1 ≤ Λ →
      InRealizationSpace Λ ω → st.fields.IsRepresentative →
      D ∈ holeSet st.labels → Disjoint D.carrier Pm →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ z : Fin d → ℤ, ContinuousOn (dat.phi ν z) (eBall (latticePoint z) (6 * S))) →
      IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) →
      (∀ K : Set (Vec d), IsCompact K →
        VecMemLp (2 * d : ℕ) K (jNu p kit dat n σ Pm st ω ν) ∧
        MemLp (dat.divJ ν) (2 * d : ℕ) (volume.restrict K)) →
      VecMemLp (2 * d : ℕ) D.carrier (gNu p kit dat n σ Pm st ω ν) := by
  classical
  obtain ⟨Cw, hCw, hweights⟩ := etaPart_weak_gradient_bounds hd
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and hweights (hole_roots hd)))
  intro K α T ⟨hscale, hw, hroots⟩ E η Λ kit dat n σ Pm st ω ν D
  dsimp only
  intro hΦ hH hΛ1 hΛ hF hDhole hDPm hdeta hcont hJ hJloc
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  obtain ⟨hs, hr, hcap, hR⟩ := hscale E η Λ n st hH ν
  obtain ⟨_, hRle, _, hDsub⟩ := hroots n st.labels hH D hDhole
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hDm : MeasurableSet D.carrier := (hole_isOpen hDhole).measurableSet
  have hDbdd : Bornology.IsBounded D.carrier :=
    (Metric.isBounded_ball (x := D.rootCenter) (r := 1.01 * D.rootRadius)).subset
      (fun x hx => by
        have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hDsub hx
        rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_le_vecEuclideanNorm (x - D.rootCenter)).trans_lt h1)
  have hcoef := coeff_measurable_bounded hΛ1 hΛ hF hDbdd
  obtain ⟨Mc, hMc⟩ := hcoef.2
  have hnearD : ∀ x ∈ D.carrier, vecEuclideanNorm (x - D.rootCenter) < 0.00101 * S := fun x hx => by
    have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hDsub hx
    linarith only [h1, hRle, hr]
  -- the compact set carrying the convolutions
  let K' : Set (Vec d) := Metric.closedBall D.rootCenter (1.01 * D.rootRadius + S)
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hDK : ∀ x ∈ D.carrier, eBall x S ⊆ K' := by
    intro x hx y hy
    have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hDsub hx
    have h2 : vecEuclideanNorm (y - x) < S := hy
    have h3 := euclidean_dist_triangle y x D.rootCenter
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm (y - D.rootCenter)).trans (by linarith only [h1, h2, h3])
  intro j
  have hconv := gNu_convolution_memLp hd kit hΦ hS hJ.1 hJ.2.1 hDm hDbdd K' hDK
    (hJloc K' hK').1 (hJloc K' hK').2 j
  -- the first term
  let Zb := (finite_lattice_near D.rootCenter (1.03 * S)).toFinset
  have hinB (z : Fin d → ℤ) (hz : z ∈ Zb) : D.carrier ⊆ eBall (latticePoint z) (2 * S) := by
    intro x hx
    have hz' : vecEuclideanNorm (D.rootCenter - latticePoint z) < 1.03 * S :=
      (finite_lattice_near D.rootCenter (1.03 * S)).mem_toFinset.mp hz
    have h3 := euclidean_dist_triangle x D.rootCenter (latticePoint z)
    show vecEuclideanNorm (x - latticePoint z) < 2 * S
    linarith only [hnearD x hx, hz', h3, hS]
  have hweightsae := hw n st S hH hr hcap (fun z => dat.deta ν z) hdeta
  have hfirst : MemLp (fun x => matTVec (trialCoeff σ Pm st ω x)
      (∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x) j) (2 * d : ℕ)
      (volume.restrict D.carrier) := by
    refine gNu_first_term_memLp hDbdd _ (fun z => trialPhi p dat n σ Pm st ω ν z)
      (fun z => dat.deta ν z) (trialCoeff σ Pm st ω) Zb (A := capThreshold p n)
      (B1 := Cw / S ^ d / S) (Mc := Mc) ?_ ?_ ?_ ?_ ?_ ?_ j
    · filter_upwards [ae_restrict_of_ae hweightsae, ae_restrict_mem hDm] with x hx hxD z hz
      refine hx.2.2.1 z fun hxz => hz ?_
      refine (finite_lattice_near D.rootCenter (1.03 * S)).mem_toFinset.mpr ?_
      have h3 := euclidean_dist_triangle D.rootCenter x (latticePoint z)
      have h4 : vecEuclideanNorm (x - latticePoint z) < 1.02 * S := hxz
      rw [vecEuclideanNorm_sub_comm D.rootCenter x] at h3
      show vecEuclideanNorm (D.rootCenter - latticePoint z) < 1.03 * S
      linarith only [hnearD x hxD, h3, h4, hS]
    · filter_upwards [ae_restrict_of_ae hweightsae, ae_restrict_mem hDm] with x hx hxD z hz
      refine ⟨?_, (trial_cap_bounds p dat n σ Pm st ω ν z (hcont z)).1 x (hinB z hz hxD)⟩
      have h1 := (hx.1 z)
      have h2 := etaPart_nonneg st S z x
      have h3 : S * vecEuclideanNorm (dat.deta ν z x) ≤ Cw / S ^ d := by linarith only [h1, h2]
      rw [le_div_iff₀ hS]
      linarith only [h3, mul_comm S (vecEuclideanNorm (dat.deta ν z x))]
    · intro z hz
      have hDB : D.carrier ⊆ eBall (latticePoint z) (6 * S) := fun x hx =>
        (show vecEuclideanNorm (x - latticePoint z) < 6 * S by
          have := hinB z hz hx
          have h2 : vecEuclideanNorm (x - latticePoint z) < 2 * S := this
          linarith only [h2, hS])
      have hB := (eBall_isOpen (latticePoint z) (6 * S)).measurableSet
      have h1 : AEStronglyMeasurable (dat.phi ν z)
          (volume.restrict (eBall (latticePoint z) (6 * S))) :=
        (hcont z).aestronglyMeasurable hB
      have h2 : AEStronglyMeasurable (dat.phi ν z) (volume.restrict D.carrier) :=
        h1.mono_measure (Measure.restrict_mono hDB le_rfl)
      exact h2.const_mul _
    · intro z i
      have := (hdeta z).1 i
      simpa only [Measure.restrict_univ] using
        this.aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ D.carrier) le_rfl)
    · intro i j'
      have h1 := (hcoef.1 i j').mono_measure (μ := volume) (ν := volume.restrict D.carrier)
        Measure.restrict_le_self
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem hDm] with x hx
      have hxPm : x ∉ Pm := fun h => (Set.disjoint_left.mp hDPm) hx h
      simp only [trialCoeff, hxPm, ite_false]
      rfl
    · filter_upwards [ae_restrict_of_ae hMc, ae_restrict_mem hDm] with x hx hxD i j'
      have hxPm : x ∉ Pm := fun h => (Set.disjoint_left.mp hDPm) hxD h
      simp only [trialCoeff, hxPm, ite_false]
      exact hx hxD i j'
  exact (hfirst.add hconv.1).sub hconv.2

end IsotropicDrift.Construction

end
