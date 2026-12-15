/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchCore.Dirichlet
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.Deficit.FieldResponse
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import Mathlib.Topology.Instances.Matrix

/-!
# Coefficients of the patch equation

The regularity and coercivity in Section 11 give the coefficient
hypotheses for the linear Dirichlet solve in Section 11.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ} {p : ConstructionParams d} {C : ℝ} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ}
  {Dρ : Vec d → Vec d} {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}

/-- The gauged coefficient of Section 11 is measurable on the equation ball. -/
theorem aestronglyMeasurable_patch_coeff (hp : PatchHyp p C n H tr D a ρ Dρ h Dh) :
    AEStronglyMeasurable (gaugedCoeff a ρ h)
      (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) := by
  obtain ⟨ha, _, _, hρ, _, hh, _, _, _, _, _⟩ := hp
  have hhm : AEMeasurable (fun x (i j : Fin d) => h x i j)
      (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (hh.1 i j).aemeasurable
  exact (hρ.aestronglyMeasurable.smul ha).sub hhm.aestronglyMeasurable

/-- The transposed coefficient of Section 11 meets the qualitative
Lax–Milgram hypotheses on the equation domain. -/
theorem patch_coeff_transpose_boundedCoercive (hp : PatchHyp p C n H tr D a ρ Dρ h Dh) :
    ∃ μ M : ℝ, 0 < μ ∧ RoughDrift.IsBoundedCoercive
      (fun x => (gaugedCoeff a ρ h x).transpose)
      (eBall D.rootCenter (1.8 * D.rootRadius)) μ M := by
  have hm := continuous_id.matrix_transpose.comp_aestronglyMeasurable
    (aestronglyMeasurable_patch_coeff hp)
  obtain ⟨_, _, _, _, _, _, _, ⟨M, hM⟩, ⟨μ, hμ, hμc⟩, _, _⟩ := hp
  refine ⟨μ, max M 0, hμ, ⟨fun i j => (continuous_id.matrix_elem i j).comp_aestronglyMeasurable hm,
    le_max_right _ _, ?_, ?_⟩⟩
  · filter_upwards [hM] with x hx
    exact RoughGradient.vecEuclideanNorm_matVecMul_transpose_le (le_max_right M 0)
      (fun ξ => (hx ξ).trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
        (vecEuclideanNorm_nonneg ξ)))
  · filter_upwards [hμc] with x hx ξ
    rw [← Truncation.vecDot_matVecMul_symmPart, symmPart_transpose_eq]
    exact hx ξ

private theorem isOpen_patch_hole (hD : D ∈ holes p H) : IsOpen D.carrier := by
  obtain ⟨⟨x, _, hx⟩, _⟩ := hD
  rw [← hx]
  apply IsOpen.connectedComponentIn
  exact isOpen_iUnion fun B => isOpen_iUnion fun _ => eBall_isOpen B.center B.radius

/-- The flux in Section 11 gives a zero-trace solution on the patch ball. -/
theorem exists_patch_dirichlet_solution_of_patchHyp (hd : 3 ≤ d) (hD : D ∈ holes p H)
    (hp : PatchHyp p C n H tr D a ρ Dρ h Dh) (F : Vec d → Vec d)
    (hF : VecMemLp (2 * d : ℕ) D.carrier F) :
    ∃ w : H10Function (eBall D.rootCenter (1.8 * D.rootRadius)),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) w w.grad := by
  classical
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  have hB : Bornology.IsBounded B :=
    Metric.isBounded_ball.subset (fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans_lt
        (show vecEuclideanNorm (x - D.rootCenter) < _ from hx))
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hDF : MemVectorL2On B (vecIndicator D.carrier F) := by
    intro i
    have hI : MemLp (D.carrier.indicator (fun x => F x i)) (2 * d : ℕ) volume :=
      (memLp_indicator_iff_restrict (isOpen_patch_hole hD).measurableSet).mpr (hF i)
    have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 2 ≤ 2 * d by omega)
    apply ((hI.mono_measure Measure.restrict_le_self).mono_exponent hq).ae_eq
    exact ae_of_all _ fun x => by
      change D.carrier.indicator (fun y => F y i) x = vecIndicator D.carrier F x i
      by_cases hx : x ∈ D.carrier
      · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
      · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]
  obtain ⟨μ, M, hμ, hc⟩ := patch_coeff_transpose_boundedCoercive hp
  obtain ⟨w, _, hw⟩ :=
    exists_patch_dirichlet_solution hd (eBall_isOpen _ _) hB hμ hc _ hDF
  exact ⟨w, hw⟩

end IsotropicDrift.Foundations.PatchCore
