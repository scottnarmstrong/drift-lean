/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry

/-!
# The lifts `𝐰_{zi}` vanish off `A_i^+` (Section 11)

For every lattice point `z`, almost every `x` lies outside `A_i^+` or has `𝐰_{zi}(x) = 0`, for all
`i ∈ I_z` at once (`I_z` is finite).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem liftZI_ae_support (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d)
      (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
      (ν : ℕ) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) →
      IsDirichletSolution (eBall (latticePoint z) (6 * S))
        (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ i ∈ annIndex p st S z,
        y ∉ clearAplus i.center i.radius → liftZI p kit dat n σ Pm st ω ν z i y = 0 := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (annIndex_finite hd)
    (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd) (update_lift_clearDomain hd)))))
  intro K α T ⟨hscale, hfinite, hclear, hRamp, hDomain⟩ E η Λ kit dat n σ Pm st ω ν z
  dsimp only
  intro hKit hstand hH hD hq htrial
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  obtain ⟨-, -, -, hroot⟩ := hscale E η Λ n st hH ν
  have hFixed := oldBalls_isFixedObstacleBalls p n st hH
  have hIF := hfinite n st hH p S z
  rw [MeasureTheory.ae_ball_iff hIF.countable]
  intro i hi
  have hdom := hDomain n st hH p dat σ Pm ω ν z i hi (hroot i hi.1).1
    (hD i hi.1).1 (hD i hi.1).2 hq htrial
  have hgrad := lamAnn_weak_gradient_le_of_ramp_support p st hi.1 (hroot i hi.1).1
    (hRamp n st hH p i hi.1) (hD i hi.1).1 (hD i hi.1).2
  exact (liftZI_support_and_avgLpNorm_le κ p kit dat n σ Pm st ω ν z i hKit hstand
    hFixed (hclear E η Λ n st hH i hi.1) hdom
    ((hgrad.mono fun _ hy => hy.1).filter_mono (ae_mono Measure.restrict_le_self))).2.1
