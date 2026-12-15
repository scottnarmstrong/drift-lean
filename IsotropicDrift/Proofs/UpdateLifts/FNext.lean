/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateLifts.GNuLocal
import IsotropicDrift.Proofs.UpdateCutoffs.TrialQMembership
import IsotropicDrift.Proofs.UpdateLifts.TrialCoeffLocal
import IsotropicDrift.Proofs.UpdateLifts.HoleSeparation
import IsotropicDrift.Proofs.UpdateLinear.HoleGeometry
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.UpdatePartition.PartitionLipschitz
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.UpdateBounds.HoleCount
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Sobolev.Ch4.Lipschitz

/-!
# The next residual `f_{ν+1} ∈ L^{2d}_loc` (Section 11)

`f_{ν+1} = 1_{ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)} ((1 - Σ_z η_z ϑ_z) f_ν + 𝐠_ν + Σ_D 𝓔_{ν,D})` is in `L^{2d}`
on every compact set, when `f_ν` is, `𝐠_ν` is (`gNu_memLp_compact`) and the errors `𝓔_{ν,D}` of the
linear corrections on the selected holes are in `L^{2d}` and vanish off `B_{1.65 r_D}(x_D)`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra

variable {d : ℕ}

/-- The cap-weighted partition sum `Σ_z η_z ϑ_z` with `η_z ≥ 0`, `Σ_z η_z = 1`, `ϑ_z ∈ {0,1}`
lies in `[0, 1]`. -/
theorem capWeight_mem_Icc {ι : Type*} (η ϑ : ι → ℝ) (h0 : ∀ z, 0 ≤ η z)
    (hϑ : ∀ z, ϑ z = 0 ∨ ϑ z = 1) (hsum : ∑ᶠ z, η z = 1) :
    0 ≤ ∑ᶠ z, η z * ϑ z ∧ ∑ᶠ z, η z * ϑ z ≤ 1 := by
  have hfin : (Function.support η).Finite := by
    by_contra h
    have := finsum_of_infinite_support h
    rw [hsum] at this
    exact one_ne_zero this
  have hle (z : ι) : η z * ϑ z ≤ η z := by
    rcases hϑ z with h | h <;> simp only [h, mul_zero, mul_one, h0 z, le_refl]
  refine ⟨finsum_nonneg fun z => ?_, ?_⟩
  · rcases hϑ z with h | h <;> simp only [h, mul_zero, mul_one, h0 z, le_refl]
  · rw [← hsum]
    refine finsum_le_finsum (hfin.subset fun z hz => ?_) hfin hle
    intro hz0
    exact hz (by simp only [hz0, zero_mul])

/-- Finitely many lattice points have `B_c(z)` meeting a compact set. -/
theorem exists_lattice_finset_cover {Kc : Set (Vec d)} (hKc : IsCompact Kc) (c : ℝ) :
    ∃ Zb : Finset (Fin d → ℤ), ∀ x ∈ Kc, ∀ z : Fin d → ℤ,
      x ∈ eBall (latticePoint z) c → z ∈ Zb := by
  obtain ⟨RE, hRE⟩ := hKc.exists_bound_of_continuousOn
    (continuous_vecEuclideanNorm.continuousOn (s := Kc))
  refine ⟨(finite_lattice_near (0 : Vec d) (RE + c + 1)).toFinset, fun x hx z hz => ?_⟩
  refine (finite_lattice_near (0 : Vec d) (RE + c + 1)).mem_toFinset.mpr ?_
  have h3 := euclidean_dist_triangle 0 x (latticePoint z)
  have h4 : vecEuclideanNorm (x - latticePoint z) < c := hz
  have h5 : vecEuclideanNorm (0 - x) = vecEuclideanNorm x := by
    rw [vecEuclideanNorm_sub_comm, sub_zero]
  have h6 : vecEuclideanNorm x ≤ RE := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using hRE x hx)
  show vecEuclideanNorm (0 - latticePoint z) < RE + c + 1
  linarith only [h3, h4, h5, h6]

/-- The finite part of the sum of the errors: on a compact set `Kc`, a sum over a set `sel` of
functions `g D` which vanish a.e. off `B_{ϱ_D}(x_D)` is a finite sum over the `D` whose ball meets
`Kc`, when there are finitely many of those. -/
theorem finsum_mem_ae_eq_finset_sum {ι : Type*} (sel : Set ι) (hsel : sel.Countable)
    (g : ι → Vec d → Vec d) (B : ι → Set (Vec d)) (Kc : Set (Vec d)) (hKm : MeasurableSet Kc)
    (hg : ∀ D ∈ sel, ∀ᵐ x ∂volume, x ∉ B D → g D x = 0)
    (hfin : {D ∈ sel | (B D ∩ Kc).Nonempty}.Finite) :
    ∀ᵐ x ∂volume.restrict Kc, ∑ᶠ D ∈ sel, g D x = ∑ D ∈ hfin.toFinset, g D x := by
  have hall : ∀ᵐ x ∂volume, ∀ D ∈ sel, x ∉ B D → g D x = 0 := (ae_ball_iff hsel).mpr hg
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hKm] with x hx hxK
  calc ∑ᶠ D ∈ sel, g D x = ∑ᶠ D ∈ {D ∈ sel | (B D ∩ Kc).Nonempty}, g D x := by
        rw [← finsum_mem_inter_support (fun D => g D x) sel,
          ← finsum_mem_inter_support (fun D => g D x) {D ∈ sel | (B D ∩ Kc).Nonempty}]
        refine finsum_mem_congr ?_ fun _ _ => rfl
        ext D
        simp only [mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support]
        constructor
        · rintro ⟨hD, hne⟩
          refine ⟨⟨hD, ?_⟩, hne⟩
          by_contra hemp
          refine hne (hx D hD fun hxB => hemp ⟨x, hxB, hxK⟩)
        · exact fun ⟨⟨hD, _⟩, hne⟩ => ⟨hD, hne⟩
    _ = ∑ D ∈ hfin.toFinset, g D x := finsum_mem_eq_finite_toFinset_sum _ hfin

/-- **`f_{ν+1} ∈ L^{2d}_loc`** (Section 11). The residual of substep `ν + 1` is in `L^{2d}` on
every compact set, if `f_ν` is, the trials solve their Dirichlet problems with `𝐉_ν`, `∇·𝐉_ν` in
`L^{2d}_loc` (clause (iii)), and the errors `𝓔_{ν,D}` of the linear corrections are in `L^{2d}`
and vanish off `B_{1.65 r_D}(x_D)` (the output of `l.patch`(a) on the selected holes). -/
theorem fNext_memLp (hd : 3 ≤ d) :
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
      (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat.f ν)) →
      (∀ D ∈ selectedHoles p n Pm st ω, VecMemLp (2 * d : ℕ) univ (dat.lin ν D).E ∧
        ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.lin ν D).E x = 0) →
      ∀ Kc : Set (Vec d), IsCompact Kc →
        VecMemLp (2 * d : ℕ) Kc (vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
          (1 - ∑ᶠ z : Fin d → ℤ, etaPart st S z x * capTheta p dat n σ Pm st ω ν z) • dat.f ν x +
            gNu p kit dat n σ Pm st ω ν x +
            ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x)) := by
  classical
  obtain ⟨Cb, _, hwb⟩ := etaPart_weight_bounds hd
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and hwb (ForHierarchyScales.and (etaPart_eucLip hd)
    (ForHierarchyScales.and (etaPart_tsupport_subset hd)
    (ForHierarchyScales.and (updRes_geometry hd) (gNu_memLp_compact hd))))))
  intro K α T ⟨hscale, hwb, hLip, hsupp, hgeom, hgNu⟩ E η Λ kit dat n σ Pm st ω ν
  dsimp only
  intro hΦ hH hΛ1 hΛ hσ hPm hrep hρ hskew hdeta htrial hJ hJloc hf hE Kc hKc
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  obtain ⟨hs, hr, hcap, _⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hG := hgeom E η Λ n st hH
  have hKm : MeasurableSet Kc := hKc.measurableSet
  -- the set `Pm ∪ ⋃𝒟_n` is measurable
  have hUm : MeasurableSet (Pm ∪ holeUnion p st)ᶜ := by
    refine (hPm.union ?_).compl
    refine (isOpen_biUnion fun D hD => (hG.hole D hD).1).measurableSet
  have hgN := hgNu E η Λ kit dat n σ Pm st ω ν hΦ hH hΛ1 hΛ hσ hPm hrep hρ hskew hdeta htrial hJ hJloc
    Kc hKc
  -- the weights `η_z` and the cap weights `Σ_z η_z ϑ_z`
  obtain ⟨Zb, hZb⟩ := exists_lattice_finset_cover hKc (1.02 * S)
  obtain ⟨L, hL0, hLz⟩ := hLip n st S hH hs hr hcap
  have hηc (z : Fin d → ℤ) : Continuous (etaPart st S z) := (hLz z).continuous hL0
  have hϑ (z : Fin d → ℤ) : capTheta p dat n σ Pm st ω ν z = 0 ∨
      capTheta p dat n σ Pm st ω ν z = 1 := capTheta_eq_zero_or_one p dat n σ Pm st ω ν z
  let sW : Vec d → ℝ := fun x =>
    ∑ᶠ z : Fin d → ℤ, etaPart st S z x * capTheta p dat n σ Pm st ω ν z
  have hsW (x : Vec d) : 0 ≤ sW x ∧ sW x ≤ 1 :=
    capWeight_mem_Icc (fun z => etaPart st S z x) (fun z => capTheta p dat n σ Pm st ω ν z)
      (fun z => etaPart_nonneg st S z x) hϑ ((hwb n st S hH hr hcap x).2)
  have hsWeq : ∀ x ∈ Kc, sW x =
      ∑ z ∈ Zb, etaPart st S z x * capTheta p dat n σ Pm st ω ν z := by
    intro x hx
    refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
    have hne : etaPart st S z x ≠ 0 := fun h0 => hz (by simp only [h0, zero_mul])
    exact Finset.mem_coe.mpr (hZb x hx z (hsupp n st S hH hr hcap z (subset_tsupport _ hne)))
  have hsWm : AEStronglyMeasurable sW (volume.restrict Kc) := by
    refine (Finset.aestronglyMeasurable_fun_sum (f := fun z x =>
      etaPart st S z x * capTheta p dat n σ Pm st ω ν z) Zb fun z _ =>
      ((hηc z).mul_const _).aestronglyMeasurable).congr ?_
    exact (ae_restrict_iff' hKm).mpr (Eventually.of_forall fun x hx => (hsWeq x hx).symm)
  have hA (i : Fin d) : MemLp (fun x => (1 - sW x) * dat.f ν x i) (2 * d : ℕ)
      (volume.restrict Kc) := by
    refine (hf Kc hKc i).of_le ((aestronglyMeasurable_const.sub hsWm).mul
      (hf Kc hKc i).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have h1 : ‖1 - sW x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [(hsW x).1, (hsW x).2]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _)
  -- the finitely many errors near `Kc`
  set sel := selectedHoles p n Pm st ω with hsel
  have hselh : ∀ D ∈ sel, D ∈ holes p st.labels := fun D hD => hD.1
  have hcount : sel.Countable := (holes_countable hG).mono hselh
  obtain ⟨RE, hRE⟩ := hKc.exists_bound_of_continuousOn
    (continuous_vecEuclideanNorm.continuousOn (s := Kc))
  have hfin : {D ∈ sel | (eBall D.rootCenter (1.65 * D.rootRadius) ∩ Kc).Nonempty}.Finite := by
    refine (hG.finite (Metric.closedBall 0 (1.65 * T.r n + RE)) Metric.isBounded_closedBall).subset ?_
    rintro D ⟨hD, y, hyB, hyK⟩
    refine ⟨hselh D hD, ?_⟩
    obtain ⟨_, _, hR, hRn, _, _⟩ := hG.hole D (hselh D hD)
    have h1 : vecEuclideanNorm (y - D.rootCenter) < 1.65 * D.rootRadius := hyB
    have h2 : vecEuclideanNorm y ≤ RE := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hRE y hyK)
    have h3 := euclidean_dist_triangle D.rootCenter y 0
    rw [vecEuclideanNorm_sub_comm D.rootCenter y] at h3
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_vecEuclideanNorm _).trans ?_
    have h4 : vecEuclideanNorm (D.rootCenter - 0) = vecEuclideanNorm D.rootCenter := by
      rw [sub_zero]
    have h5 : vecEuclideanNorm (y - 0) = vecEuclideanNorm y := by rw [sub_zero]
    linarith only [h1, h2, h3, h4, h5, hRn]
  have hEae := finsum_mem_ae_eq_finset_sum sel hcount (fun D => (dat.lin ν D).E)
    (fun D => eBall D.rootCenter (1.65 * D.rootRadius)) Kc hKm (fun D hD => (hE D hD).2) hfin
  intro i
  have hind : (fun x => vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
      (1 - ∑ᶠ z : Fin d → ℤ, etaPart st S z x * capTheta p dat n σ Pm st ω ν z) • dat.f ν x +
        gNu p kit dat n σ Pm st ω ν x +
        ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x) x i) =
      (Pm ∪ holeUnion p st)ᶜ.indicator (fun x =>
      ((1 - ∑ᶠ z : Fin d → ℤ, etaPart st S z x * capTheta p dat n σ Pm st ω ν z) • dat.f ν x +
        gNu p kit dat n σ Pm st ω ν x +
        ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x) i) := by
    funext x
    by_cases hx : x ∈ (Pm ∪ holeUnion p st)ᶜ
    · simp only [vecIndicator, hx, ite_true, indicator_of_mem hx]
    · simp only [vecIndicator, hx, ite_false, indicator_of_notMem hx]
      rfl
  rw [VecMemLp] at *
  show MemLp (fun x => vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
      (1 - ∑ᶠ z : Fin d → ℤ, etaPart st S z x * capTheta p dat n σ Pm st ω ν z) • dat.f ν x +
        gNu p kit dat n σ Pm st ω ν x +
        ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x) x i) (2 * d : ℕ) (volume.restrict Kc)
  rw [hind]
  refine MemLp.indicator hUm ?_
  have hG' : MemLp (fun x => (1 - sW x) * dat.f ν x i + gNu p kit dat n σ Pm st ω ν x i +
      ∑ D ∈ hfin.toFinset, (dat.lin ν D).E x i) (2 * d : ℕ) (volume.restrict Kc) :=
    ((hA i).add (hgN i)).add (memLp_finsetSum _ fun D hD =>
      ((hE D (hfin.mem_toFinset.mp hD).1).1 i).mono_measure
        (Measure.restrict_mono (subset_univ Kc) le_rfl))
  refine hG'.ae_eq ?_
  filter_upwards [hEae] with x hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hx, Finset.sum_apply]

end IsotropicDrift.Construction

end
