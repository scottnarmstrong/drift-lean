/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `𝒥𝐪_z ∈ L^{2d}(B_{2S}(z))`

The qualitative half of Section 11: `𝒥𝐪_z = Π 𝐪_z - Σ_{i ∈ I_z} 𝐰_{zi}` with finitely many
`𝐰_{zi} ∈ L^{4d}` (the lift, `LiftSpec`) and `𝐪_z ∈ L^{2d}(B_{4S}(z))`.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem jQ_vecMemLp (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d)
      (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
      (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      let B := eBall (latticePoint z) (6 * S)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) →
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (2 * S)) (jQ p kit dat n σ Pm st ω ν z) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (annIndex_finite hd)
    (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (piAnn_continuous_and_bounds hd) (update_lift_clearDomain hd))))))
  intro K α T ⟨hscale, hfinite, hclear, hRamp, hPi, hDomain⟩ E η Λ kit dat n σ Pm st ω ν z
  dsimp only
  intro hKit hstand hH hD hq htrial
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  let q := trialQ p dat n σ Pm st ω ν z
  let Q := jQ p kit dat n σ Pm st ω ν z
  let U := eBall (latticePoint z) (4 * S)
  let B := eBall (latticePoint z) (2 * S)
  let I := annIndex p st S z
  let w (i : Label d) := liftZI p kit dat n σ Pm st ω ν z i
  obtain ⟨hs, _, _, hroot⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  obtain ⟨hPiC, hPiRange, _⟩ := hPi n st hH p
  have hFixed := oldBalls_isFixedObstacleBalls p n st hH
  have hIF := hfinite n st hH p S z
  have hLift (i : Label d) (hi : i ∈ I) :
      VecMemLp (4 * d : ℕ) univ (w i) := by
    have hdom := hDomain n st hH p dat σ Pm ω ν z i hi (hroot i hi.1).1
      (hD i hi.1).1 (hD i hi.1).2 hq htrial
    have hgrad := lamAnn_weak_gradient_le_of_ramp_support p st hi.1 (hroot i hi.1).1
      (hRamp n st hH p i hi.1) (hD i hi.1).1 (hD i hi.1).2
    exact (liftZI_support_and_avgLpNorm_le κ p kit dat n σ Pm st ω ν z i hKit hstand
      hFixed (hclear E η Λ n st hH i hi.1) hdom
      ((hgrad.mono fun _ hy => hy.1).filter_mono (ae_mono Measure.restrict_le_self))).1
  intro j
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top _ _).lt_top⟩
  have hBU : B ⊆ U := fun _ hx =>
    (show vecEuclideanNorm _ < 2 * S from hx).trans (by linarith only [hS])
  have hPiTop : MemLp (piAnn p st) ⊤ (volume.restrict B) :=
    memLp_top_of_bound hPiC.aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hPiRange x).1]
      exact (hPiRange x).2)
  have hqj := (hq j).mono_measure (Measure.restrict_mono hBU le_rfl)
  let t := hIF.toFinset
  have hw : MemLp (fun x => ∑ i ∈ t, w i x j) (2 * d : ℕ) (volume.restrict B) := by
    refine memLp_finsetSum _ fun i hi => ?_
    apply (((hLift i (hIF.mem_toFinset.mp hi)) j).mono_measure
      (Measure.restrict_mono (subset_univ B) le_rfl)).mono_exponent
    exact_mod_cast (show 2 * d ≤ 4 * d by omega)
  have heq : (fun x => Q x j) = fun x => piAnn p st x * q x j - ∑ i ∈ t, w i x j := by
    funext x
    change (piAnn p st x • q x - (∑ᶠ i ∈ I, w i x)) j = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hIF, Pi.sub_apply, Finset.sum_apply]
    rfl
  rw [heq]
  exact (hPiTop.mul (r := (2 * d : ℕ)) hqj).sub hw

end IsotropicDrift.Construction

end
