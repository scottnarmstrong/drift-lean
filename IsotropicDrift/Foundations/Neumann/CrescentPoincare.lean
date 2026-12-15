/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.AnnulusPoincare
public import IsotropicDrift.Foundations.Neumann.TransverseDensity
public import IsotropicDrift.Foundations.Neumann.StableCover
public import IsotropicDrift.Foundations.Neumann.CrescentTemplate
public import IsotropicDrift.Foundations.Neumann.CrescentQuadratic

/-!
# Uniform Poincaré for the physical crescents

Section 4 of an earlier version, requires an energy constant
uniform in the parent radii and normals. We use fixed star cores on the
orthant template and local inward translations for Sobolev density.
-/

@[expose] public section

open MeasureTheory PDE Set Metric Filter Topology
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

local notation "Iₗ" => (ContinuousLinearMap.id ℝ (Vec d))

private theorem eventually_unitCrescent_nonempty (hd : 0 < d) (J : Finset (Fin d)) :
    ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (Iₗ, 0), (unitCrescent J a.1 a.2).Nonempty := by
  obtain ⟨x, hx⟩ := reference_crescent_nonempty hd J
  have h : ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (Iₗ, 0),
      ∀ i, 0 < crescentWall J a i x := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous (fun a : (Vec d →L[ℝ] Vec d) × Vec d => crescentWall J a i x) :=
      (continuous_crescentWall J i).comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt.eventually (eventually_gt_nhds (hx i))
  exact h.mono fun a ha => ⟨x, ha⟩

private theorem exists_eventually_smooth_poincare_on_unitCrescent (hd : 2 ≤ d)
    (J : Finset (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (Iₗ, 0),
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        ∫ x in unitCrescent J a.1 a.2, (φ x - integralAverage (unitCrescent J a.1 a.2) φ) ^ 2 ≤
          C * ∫ x in unitCrescent J a.1 a.2, vecNormSq (classicalGradient φ x) := by
  let L := euclideanClosedBall (0 : Vec d) 2
  have hL : IsCompact L := isCompact_euclideanClosedBall _ (by norm_num)
  have hD : HasEuclideanDiameterLE L 4 := by
    intro x hx y hy
    have hx' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by norm_num : (0 : ℝ) ≤ 2)).mp hx
    have hy' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by norm_num : (0 : ℝ) ≤ 2)).mp hy
    rw [sub_zero] at hx' hy'
    have h := vecEuclideanNorm_add_le x (-y)
    rw [vecEuclideanNorm_neg, ← sub_eq_add_neg] at h
    linarith only [h, hx', hy']
  have hβ : ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (Iₗ, 0), ‖a.2‖ ≤ 1 :=
    ((continuous_snd.norm).continuousAt.eventually (eventually_lt_nhds
      (show ‖(0 : Vec d)‖ < 1 by simp))).mono fun _ h => h.le
  have hdir (x : Vec d) (_ : ∀ i, 0 ≤ crescentWall J (Iₗ, 0) i x) :=
    reference_crescent_transverse J x
  exact exists_eventually_smooth_poincare_of_quadratic_faces (crescentWall J) (Iₗ, 0)
    hL hD (Nat.cast_nonneg d) (continuous_crescentWall J)
    (fun i => (contDiff_crescentWall J (Iₗ, 0) i).differentiable one_ne_zero)
    (Eventually.of_forall fun a _ hx => mem_closedBall_of_crescentWall_nonneg (fun i => (hx i).le))
    (hβ.mono fun a ha => crescentWall_segment_defect J a ha)
    (closure_strict_faces_eq_of_transverse_faces (contDiff_crescentWall J (Iₗ, 0)) hdir).symm
    (reference_crescent_nonempty (by omega) J) (isPreconnected_reference_crescent hd J) hdir

private theorem eventually_density_on_unitCrescent (J : Finset (Fin d)) :
    ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (Iₗ, 0),
      ∀ (u : W1pFunction (unitCrescent J a.1 a.2) (ENNReal.ofReal 2)),
        TraceLane.ApproxW1p (unitCrescent J a.1 a.2) 2 u := by
  have hL : IsCompact (euclideanClosedBall (0 : Vec d) 2) :=
    isCompact_euclideanClosedBall _ (by norm_num)
  have hnear := eventually_transverse_faces (a₀ := (Iₗ, (0 : Vec d))) hL
    (continuous_crescentWall J) (continuous_fderiv_crescentWall J)
    (fun x _ _ => reference_crescent_transverse J x)
  filter_upwards [hnear] with a ha u
  have hcont := contDiff_crescentWall J a
  refine approxW1p_of_transverse_faces hcont
    (hL.isBounded.subset fun x hx => mem_closedBall_of_crescentWall_nonneg (fun i => (hx i).le))
    (fun x hx => ?_) (by norm_num) u
  have hx' (i : Bool ⊕ Fin d) : 0 ≤ crescentWall J a i x :=
    closure_minimal (fun _ hy => (hy i).le)
      (isClosed_le continuous_const (hcont i).continuous) hx
  exact ha x (mem_closedBall_of_crescentWall_nonneg hx') hx'

/-- On normalized physical crescents the Poincaré constant is uniform
over a neighborhood of the orthant parameters. -/
theorem exists_eventually_centered_poincare_on_unitCrescent (hd : 2 ≤ d)
    (J : Finset (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (Iₗ, 0),
      (unitCrescent J a.1 a.2).Nonempty ∧
      ∀ u : H1Function (unitCrescent J a.1 a.2),
        ∫ x in unitCrescent J a.1 a.2, (u x - integralAverage (unitCrescent J a.1 a.2) u) ^ 2 ≤
          C * ∫ x in unitCrescent J a.1 a.2, vecNormSq (u.grad x) := by
  obtain ⟨C, hC, hP⟩ := exists_eventually_smooth_poincare_on_unitCrescent hd J
  refine ⟨C, hC, ?_⟩
  filter_upwards [hP, eventually_density_on_unitCrescent J,
    eventually_unitCrescent_nonempty (by omega) J] with a hp hdense hne
  have hL : IsCompact (euclideanClosedBall (0 : Vec d) 2) :=
    isCompact_euclideanClosedBall _ (by norm_num)
  exact ⟨hne, centered_poincare_of_smooth_density (isOpen_unitCrescent J a.1 a.2)
    (hL.isBounded.subset fun _ hx => mem_closedBall_of_crescentWall_nonneg (fun i => (hx i).le))
    hne hdense hp⟩

/-- A physical crescent is the translated dilation of the normalized
quadratic-wall domain. -/
def physicalCrescent (J : Finset (Fin d)) (T : Vec d →L[ℝ] Vec d) (β z : Vec d) (R : ℝ) :
    Set (Vec d) :=
  translateSet z (R • unitCrescent J T β)

/-- Physical crescent membership in normalized coordinates. -/
theorem mem_physicalCrescent_iff (J : Finset (Fin d)) (T : Vec d →L[ℝ] Vec d) (β z : Vec d)
    {R : ℝ} (hR : 0 < R) (x : Vec d) :
    x ∈ physicalCrescent J T β z R ↔ R⁻¹ • (x - z) ∈ unitCrescent J T β := by
  rw [physicalCrescent, mem_translateSet_iff_sub_mem]
  constructor
  · rintro ⟨y, hy, he⟩
    rw [← he, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    exact hy
  · intro hx
    refine ⟨R⁻¹ • (x - z), hx, ?_⟩
    change R • (R⁻¹ • (x - z)) = x - z
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- Translation and positive dilation preserve openness of the crescent. -/
theorem isOpen_physicalCrescent (J : Finset (Fin d)) (T : Vec d →L[ℝ] Vec d) (β z : Vec d)
    {R : ℝ} (hR : 0 < R) : IsOpen (physicalCrescent J T β z R) := by
  have hunit := isOpen_unitCrescent J T β
  rw [show physicalCrescent J T β z R =
    Set.preimage (fun x => R⁻¹ • (x - z)) (unitCrescent J T β) by
      ext x; exact mem_physicalCrescent_iff J T β z hR x]
  exact hunit.preimage (by fun_prop)

/-- The centered Poincaré bound for each physical crescent scales with the
square of its child radius. Both the constant and the admissible neighborhood
are chosen before the center, radius, normals and curvatures. -/
theorem exists_eventually_centered_poincare_on_physicalCrescent (hd : 2 ≤ d)
    (J : Finset (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (Iₗ, 0),
      ∀ (z : Vec d) (R : ℝ), 0 < R →
      (physicalCrescent J a.1 a.2 z R).Nonempty ∧
      ∀ u : H1Function (physicalCrescent J a.1 a.2 z R),
        ∫ x in physicalCrescent J a.1 a.2 z R,
          (u x - integralAverage (physicalCrescent J a.1 a.2 z R) u) ^ 2 ≤
            C * R ^ 2 * ∫ x in physicalCrescent J a.1 a.2 z R, vecNormSq (u.grad x) := by
  obtain ⟨C, hC, h⟩ := exists_eventually_centered_poincare_on_unitCrescent hd J
  exact ⟨C, hC, h.mono fun a ha z R hR =>
    ⟨by
      obtain ⟨x, hx⟩ := ha.1
      refine ⟨z + R • x, (mem_physicalCrescent_iff J a.1 a.2 z hR _).mpr ?_⟩
      rw [add_comm z, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      exact hx,
      centered_poincare_translate (centered_poincare_dilate ha.2 hR) z⟩⟩

end IsotropicDrift.Foundations.Neumann
