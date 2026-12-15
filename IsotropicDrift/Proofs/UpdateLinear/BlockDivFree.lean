/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateLinear.Closure
import IsotropicDrift.Proofs.UpdateLinear.AnnularBlock
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Volume
import PDEFoundation.PDE.DGNM.Bridge
import PDEFoundation.Sobolev.Trace.Density.Glue
import PDEFoundation.Sobolev.H1.ZeroBoundary

/-!
# One annular block `λ_i 𝐪_z + 𝐰_{zi}` is divergence free (Section 11)

For `i ∈ I_z` the field `λ_i 𝐪_z + 𝐰_{zi}` is weakly divergence free on `ℝ^d` and vanishes off
`B_{4S}(z)`. The test function `φ ∈ C_c^∞(ℝ^d)` is cut off to `χ φ ∈ H¹₀(B_{6S}(z))`, which agrees
with `φ` near `B̄_{4S}(z)`, and `annular_block_integral_eq_zero` applies.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra

variable {d : ℕ}

private theorem vecDot_add_left'' (a b v : Vec d) : vecDot (a + b) v = vecDot a v + vecDot b v := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem vecDot_smul_left'' (t : ℝ) (a v : Vec d) : vecDot (t • a) v = t * vecDot a v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The block `λ_i 𝐪_z + 𝐰_{zi}` is divergence free and vanishes off `B_{4S}(z)`
(Section 11; the vanishing is Section 11). -/
theorem annular_block_divFree (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      let B := eBall (latticePoint z) (6 * S)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) →
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      ∀ i ∈ annIndex p st S z,
        IsDivFreeOn univ (fun x => lamAnn p st i x • trialQ p dat n σ Pm st ω ν z x +
          liftZI p kit dat n σ Pm st ω ν z i x) ∧
        ∀ x, x ∉ eBall (latticePoint z) (4 * S) → lamAnn p st i x = 0 := by
  classical
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (update_lift_clearDomain hd)
    (ForHierarchyScales.and (dlam_eq_zero_off_clearing_exterior hd)
      (annular_block_integral_eq_zero hd κ))))))
  intro K α T ⟨hscale, hclear, hRamp, hDomain, hDsupport, hBlock⟩ E η Λ kit dat n σ Pm st ω ν z
  dsimp only
  intro hKit hstand hH hD hq htrial i hiI
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  let xz := latticePoint z
  let U := eBall xz (4 * S)
  let B := eBall xz (6 * S)
  let q := trialQ p dat n σ Pm st ω ν z
  obtain ⟨hs, hr, _, hR⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hiR := (hR i hiI.1).1
  have hClear := hclear E η Λ n st hH i hiI.1
  have hFixed := oldBalls_isFixedObstacleBalls p n st hH
  have hg := hDomain n st hH p dat σ Pm ω ν z i hiI hiR (hD i hiI.1).1 (hD i hiI.1).2 hq htrial
  obtain ⟨hLip, hLsupport, _⟩ :=
    lamAnn_eucLip_of_ramp_support p st hiI.1 hiR (hRamp n st hH p i hiI.1)
  have hLU : tsupport (lamAnn p st i) ⊆ U := fun x hx => by
    apply hiI.2 (subset_closure ?_)
    exact (show vecEuclideanNorm (x - i.center) < 1.39 * i.radius from hLsupport hx).trans
      (by linarith only [hiR])
  have hLzero : ∀ x, x ∉ U → lamAnn p st i x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hLU h))
  refine ⟨?_, hLzero⟩
  obtain ⟨hw, _, ⟨Sp, _, hSp, hsupp⟩, _, _⟩ :=
    (hKit hstand n _ hFixed _ _ _ hClear).1 (fun x => vecDot (dat.dlam i x) (q x)) hg
  have hw' : VecMemLp (4 * d : ℕ) univ (liftZI p kit dat n σ Pm st ω ν z i) := hw
  have hAp : clearAplus i.center i.radius ⊆ U := fun _ hx => hiI.2 (subset_closure hx.2)
  have hw0 : ∀ᵐ x ∂volume, x ∉ U → liftZI p kit dat n σ Pm st ω ν z i x = 0 := by
    filter_upwards [hsupp] with x hx hxU
    exact hx (fun h => hxU (hAp (hSp h)))
  have hp1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d from by omega)
  have hp4 : (1 : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 4 * d from by omega)
  have hL : 0 ≤ 5 / i.radius := by positivity
  have hLc : HasCompactSupport (lamAnn p st i) :=
    (PDE.isCompact_euclideanClosedBall xz (by positivity : 0 ≤ 4 * S)).of_isClosed_subset
      (isClosed_tsupport _) (fun x hx =>
        (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le
          (by positivity : 0 ≤ 4 * S)).mpr (hLU hx).le)
  obtain ⟨M, hM⟩ := (hLip.continuous hL).bounded_above_of_compact_support hLc
  have hUfin : volume U ≠ ⊤ := volume_eBall_ne_top _ _
  have hLq (j : Fin d) : LocallyIntegrable (fun x => (lamAnn p st i x • q x) j) volume := by
    have h1 : Integrable (fun x => q x j) (volume.restrict U) := by
      have : IsFiniteMeasure (volume.restrict U) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hUfin.lt_top⟩
      exact (hq j).integrable hp1
    have h2 : IntegrableOn (fun x => (lamAnn p st i x • q x) j) U := by
      have := h1.mul_bdd (hLip.continuous hL).aestronglyMeasurable (Eventually.of_forall hM)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
    have h3 : Integrable (fun x => (lamAnn p st i x • q x) j) volume := by
      refine (integrableOn_iff_integrable_of_support_subset (s := U) ?_).mp h2
      intro x hx
      by_contra hxU
      exact hx (by simp only [Pi.smul_apply, hLzero x hxU, zero_smul])
    exact h3.locallyIntegrable
  have hwj (j : Fin d) : LocallyIntegrable (fun x => liftZI p kit dat n σ Pm st ω ν z i x j) volume := by
    have := (hw' j).locallyIntegrable hp4
    simpa only [Measure.restrict_univ] using this
  rw [isDivFreeOn_univ_iff]
  refine ⟨locallyIntegrable_of_components fun j => ?_, fun φ hφ hc => ?_⟩
  · exact (hLq j).add (hwj j)
  · have hBopen : IsOpen B :=
      isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const
    have hcb : euclideanClosedBall xz (4 * S) ⊆ B := fun x hx => by
      have := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity : 0 ≤ 4 * S)).mp hx
      change vecEuclideanNorm (x - xz) < 6 * S
      linarith only [this, hS]
    obtain ⟨χ, hχ, hχc, hχB, hχ1⟩ := PDE.TraceLane.exists_cutoff_near_compact
      (PDE.isCompact_euclideanClosedBall xz (by positivity : 0 ≤ 4 * S)) hBopen hcb
    have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * φ x) := hχ.mul hφ
    have hψc : HasCompactSupport (fun x => χ x * φ x) := hχc.mul_right
    have hψB : tsupport (fun x => χ x * φ x) ⊆ B := tsupport_mul_subset_left.trans hχB
    let ψ := PDE.H10Function.ofContDiff hBopen hψ hψc hψB
    have hgrad : ∀ x ∈ U, ψ.grad x = fun j => fderiv ℝ φ x (basisVec j) := by
      intro x hx
      have hx' : x ∈ euclideanClosedBall xz (4 * S) :=
        (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity : 0 ≤ 4 * S)).mpr
          (le_of_lt hx)
      have hev : (fun y => χ y * φ y) =ᶠ[nhds x] φ :=
        (hχ1 x hx').mono fun y hy => by simp only [hy, one_mul]
      funext j
      change (fderiv ℝ (fun y => χ y * φ y) x) (basisVec j) = _
      rw [hev.fderiv_eq]
    have key := (hBlock E η Λ kit dat n σ Pm st ω ν z hKit hstand hH hD hq htrial i hiI ψ).2.2
    have hUm : MeasurableSet U :=
      (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := U)]
    · rw [← key]
      refine setIntegral_congr_fun hUm fun x hx => ?_
      simp only [vecDot_add_left'', vecDot_smul_left'', hgrad x hx]
    · filter_upwards [hw0] with x hx hxU
      rw [hLzero x hxU, zero_smul, zero_add, hx hxU]
      simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

end IsotropicDrift.Construction

end
