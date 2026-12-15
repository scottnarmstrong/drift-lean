/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.BorelField
public import PDEFoundation.Sobolev.H1.HilbertGraph
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv
import PDEFoundation.Sobolev.H1.CoefficientGradientAction
import PDEFoundation.Sobolev.H1.GraphPairing
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Measurable changes between representatives and L² classes

For Section 8, a jointly measurable scalar datum gives a Borel
map into the fixed scalar Hilbert space. A Borel vector L² class
has jointly measurable representatives on the fixed solve domain.
-/

public section

open MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {A : Type*} [MeasurableSpace A] {d : ℕ} {U : Set (Vec d)}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- Scalar classes associated with jointly measurable data form a Borel
map into the fixed (L^2) space. -/
theorem measurable_sweepScalarLp {g : A → Vec d → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg₂ : ∀ a, MemL2On U (g a)) :
    @Measurable A (ScalarLp U 2) _ (borel _) (fun a => (hg₂ a).toLp (g a)) := by
  let L := ScalarLp U 2
  let B : Set (Set L) := {s | ∃ x : L, ∃ r : ℝ, s = Metric.ball x r}
  have hB : IsTopologicalBasis B := isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨x, r, rfl⟩; exact Metric.isOpen_ball)
    (by
      intro x s hx hs
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
      exact ⟨Metric.ball x r, ⟨x, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩)
  rw [hB.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨x, r, rfl⟩
  have hd : Measurable fun a => dist ((hg₂ a).toLp (g a)) x := by
    have hsub : Measurable (Function.uncurry fun a => g a - (x : Vec d → ℝ)) :=
      hg.sub ((Lp.stronglyMeasurable x).measurable.comp measurable_snd)
    have he (a : A) : dist ((hg₂ a).toLp (g a)) x =
        (eLpNorm (g a - (x : Vec d → ℝ)) 2 (volumeOn U)).toReal := by
      have hh := Lp.edist_toLp_toLp (g a) x (hg₂ a) (Lp.memLp x)
      rw [Lp.toLp_coeFn] at hh
      rw [Lp.dist_edist, hh]
    simp only [he]
    exact (IsotropicDrift.DriftLimit.measurable_eLpNorm_sections hsub _ (by norm_num)
      (by norm_num)).ennreal_toReal
  exact measurableSet_lt hd measurable_const

private theorem indicator_native_coordinate (f : Vec d → Vec d) (U : Set (Vec d)) (i : Fin d) :
    (fun x => U.indicator f x i) = U.indicator (fun x => f x i) := by
  funext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rfl

/-- A Borel vector `L²` class on a fixed open set of finite volume has
a representative jointly measurable in the class parameter and point. -/
theorem exists_joint_sweepVectorLp_rep (hU : IsOpen U) (hvol : volume U < ∞)
    (G : A → HilbertVectorLp U 2) (hG : @Measurable A (HilbertVectorLp U 2) _ (borel _) G) :
    ∃ F : A × Vec d → Vec d, Measurable F ∧
      ∀ a, (fun x => F (a, x)) =ᵐ[volumeOn U] fun x => (G a x).toVec := by
  let : MeasurableSpace (HilbertVectorLp U 2) := borel _
  let : BorelSpace (HilbertVectorLp U 2) := ⟨rfl⟩
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hvol.ne
  let J (a : A) := U.indicator (nativeRepresentative (G a))
  have hJ (E : BoundedBorel (univ : Set (Vec d))) (i : Fin d) :
      Measurable (fun a => localIntegrals univ (J a) E i) := by
    let ψ : Vec d → Vec d := E.1.indicator (fun _ => basisVec i)
    have hψ (j : Fin d) : MemLp (fun x => ψ x j) 2 (volumeOn U) := by
      rw [show (fun x => ψ x j) = E.1.indicator (fun _ => basisVec i j) from
        indicator_native_coordinate _ _ _]
      exact (memLp_const (basisVec i j)).indicator E.2.1
    let Ψ := (show MemVectorL2On U ψ from hψ).toHilbertVectorLp
    have he (a : A) : localIntegrals univ (J a) E i = inner ℝ (G a) Ψ := by
      have h := setIntegral_vecDot_eq_inner_of_ae_eq (G a) Ψ
        (nativeRepresentative (G a)) ψ
        (Filter.EventuallyEq.of_eq (funext fun x => (Vec.toHilbertVec_toVec (G a x)).symm))
        (show MemVectorL2On U ψ from hψ).coeFn_toHilbertVectorLp
      rw [← h]
      have hdot (x : Vec d) : vecDot (nativeRepresentative (G a) x) (ψ x) =
          E.1.indicator (fun x => nativeRepresentative (G a) x i) x := by
        by_cases hx : x ∈ E.1
        · rw [show ψ x = basisVec i from indicator_of_mem hx _,
            indicator_of_mem hx, vecDot_basisVec_right]
        · rw [show ψ x = 0 from indicator_of_notMem hx _, indicator_of_notMem hx]
          simp [vecDot]
      simp_rw [hdot]
      unfold localIntegrals J
      rw [indicator_native_coordinate, integral_indicator hU.measurableSet,
          integral_indicator E.2.1,
        Measure.restrict_restrict hU.measurableSet, Measure.restrict_restrict E.2.1, inter_comm]
    have hm : Measurable (fun g : HilbertVectorLp U 2 => inner ℝ g Ψ) :=
      (continuous_id.inner continuous_const).measurable
    simp_rw [he]
    exact hm.comp hG
  have hLp (a : A) (i : Fin d) : MemLp (fun x => J a x i) 2 (volume.restrict U) := by
    rw [show (fun x => J a x i) = _ from indicator_native_coordinate _ _ _]
    exact (nativeRepresentative_memVectorL2On (G a) i).indicator hU.measurableSet
  obtain ⟨F, hF, ha⟩ := exists_joint_field_representative (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (V := fun _ => U) (J := J) (fun _ => hU) (hU.measurableSet.preimage measurable_snd) hJ hLp
  refine ⟨F, hF, fun a => (ha a).trans ?_⟩
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  exact indicator_of_mem hx _

end IsotropicDrift.Foundations.SweepCore
