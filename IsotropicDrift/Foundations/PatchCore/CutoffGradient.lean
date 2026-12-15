/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.PDE.Ch4.CaccioppoliEnergy
import PDEFoundation.Sobolev.Ch4.LipschitzProduct

/-!
# Weak gradients of the patch cutoffs

The bound and annular localization of the cutoff gradient in Section 11.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE PDE.Ch4Infra

variable {d : ℕ} {p : ConstructionParams d} {H : Set (Label d)} {D : Hole d}

private theorem classicalGradient_eq_zero_of_eqOn_open {f : Vec d → ℝ} {S : Set (Vec d)}
    (hS : IsOpen S) {b : ℝ} (hf : EqOn f (fun _ => b) S) {x : Vec d} (hx : x ∈ S) :
    classicalGradient f x = 0 := by
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds hx
  have he : f =ᶠ[𝓝 x] fun _ => b := hmem.mono hf
  ext i
  rw [classicalGradient_apply, he.fderiv_eq, fderiv_const_apply, Pi.zero_apply, zero_apply]

/-- The cutoff at Section 11 has a bounded whole-space weak gradient. -/
theorem holeCutoff_hasWeakGradientOn (hR : 0 < D.rootRadius) :
    let χ := holeCutoff p H D
    HasWeakGradientOn univ χ (classicalGradient χ) ∧
      VecMemLp ⊤ univ (classicalGradient χ) ∧
      ∀ x, vecEuclideanNorm (classicalGradient χ x) ≤ 7 / D.rootRadius := by
  let χ := holeCutoff p H D
  have hL : 0 ≤ 7 / D.rootRadius := div_nonneg (by norm_num) hR.le
  have hLip : EucLip (7 / D.rootRadius) χ := abs_holeCutoff_sub_le hR
  refine ⟨fun i => hLip.hasWeakPartialDerivOn_univ hL i, ?_,
    hLip.vecEuclideanNorm_classicalGradient_le' hL⟩
  intro i
  rw [Measure.restrict_univ]
  exact memLp_top_of_bound (EucLip.aestronglyMeasurable_partialDeriv i) (7 / D.rootRadius)
    (hLip.ae_abs_partialDeriv_le hL i)

/-- The gradient is supported in the annulus `A` from Section 11. -/
theorem holeCutoff_gradient_eq_zero_off_clearA (hR : 0 < D.rootRadius)
    (hsupp : tsupport (holeCutoff p H D) ⊆ eBall D.rootCenter (1.39 * D.rootRadius))
    {x : Vec d} (hx : x ∉ clearA D.rootCenter D.rootRadius) :
    classicalGradient (holeCutoff p H D) x = 0 := by
  change ¬ (1.10 * D.rootRadius < vecEuclideanNorm (x - D.rootCenter) ∧
    vecEuclideanNorm (x - D.rootCenter) < 1.60 * D.rootRadius) at hx
  by_cases hlo : 1.10 * D.rootRadius < vecEuclideanNorm (x - D.rootCenter)
  · have hhi := le_of_not_gt (fun h => hx ⟨hlo, h⟩)
    refine classicalGradient_eq_zero_of_eqOn_open (isClosed_tsupport _).isOpen_compl
      (fun _ h => image_eq_zero_of_notMem_tsupport h) ?_
    intro hs
    have hs' : vecEuclideanNorm (x - D.rootCenter) < 1.39 * D.rootRadius := hsupp hs
    linarith only [hR, hs', hhi]
  · refine classicalGradient_eq_zero_of_eqOn_open (eBall_isOpen _ _)
      (fun _ h => holeCutoff_eq_one_of_mem_eBall hR h) ?_
    change vecEuclideanNorm (x - D.rootCenter) < 1.21 * D.rootRadius
    linarith only [hR, le_of_not_gt hlo]

/-- The cutoff gradient vanishes on every open hole where the cutoff is
constant, as in Section 11. -/
theorem holeCutoff_gradient_eq_zero_on_hole {D' : Hole d} (hD' : D' ∈ holes p H)
    {b : ℝ} (hχ : EqOn (holeCutoff p H D) (fun _ => b) D'.carrier)
    {x : Vec d} (hx : x ∈ D'.carrier) :
    classicalGradient (holeCutoff p H D) x = 0 := by
  obtain ⟨⟨y, _, hy⟩, _⟩ := hD'
  have ho : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
    isOpen_iUnion fun B => isOpen_iUnion fun _ => eBall_isOpen B.center B.radius
  exact classicalGradient_eq_zero_of_eqOn_open (hy ▸ ho.connectedComponentIn (x := y)) hχ hx

end IsotropicDrift.Foundations.PatchCore
