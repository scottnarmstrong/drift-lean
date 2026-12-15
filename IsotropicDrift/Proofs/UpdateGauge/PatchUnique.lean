/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Proofs.UpdateSolve.Unique
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct

/-!
# The nonlinear Dirichlet solution `u` is `1 + d_F`

`p.update`, Step 1 (Section 11): at a passing hole the multiplier is `𝔥_D = 1 + w = u` on `D`.
The `d_F` of `l.patch`(a) solves `-∇·(𝐜ᵗ∇d_F + 1_D F) = 0` in `B_{1.8 r_D}(x_D)` with zero trace;
`u - 1` solves the same problem, so the two agree by uniqueness for the zero-data Dirichlet problem
(under `PatchHyp`, which makes `𝐜ᵗ` bounded and coercive).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- Subtracting the boundary datum `1` turns a Dirichlet solution with datum `1` into one with
datum `0`. -/
theorem isDirichletSolution_sub_one {B : Set (Vec d)} (hB : Bornology.IsBounded B)
    {A : Vec d → Mat d} {F : Vec d → Vec d} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du) :
    IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun x => u x - 1) Du := by
  obtain ⟨-, -, hg, hu, hDu, hwu, hw0, htest⟩ := h
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hl {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict B)) :
      LocallyIntegrable f (volumeOn B) :=
    hf.locallyIntegrable (by norm_num)
  have hc : MemLp (fun _ : Vec d => (1 : ℝ)) 2 (volume.restrict B) := memLp_const _
  refine ⟨MemLp.zero, fun _ => MemLp.zero, HasWeakGradientOn.zero, hu.sub hc, hDu, ?_, ?_, htest⟩
  · have := HasWeakGradientOn.sub hwu hg (hl hu) (hl hc) (fun i => hl (hDu i))
      (fun i => hl (MemLp.zero))
    have e1 : (u - fun _ : Vec d => (1 : ℝ)) = fun x => u x - 1 := rfl
    have e2 : (Du - fun _ : Vec d => (0 : Vec d)) = Du := by funext x; simp
    rw [e1, e2] at this
    exact this
  · simpa only [sub_zero] using hw0

open PatchCore in
/-- **The solution `u` of the nonlinear problem is `1 + d_F`** (Section 11): two zero-trace
solutions of `-∇·(𝐜ᵗ∇· + 1_D F) = 0` in `B_{1.8 r_D}(x_D)` agree: `u - 1 = d_F` a.e. -/
theorem patch_sub_one_ae_eq {p : ConstructionParams d} {C : ℝ} {n tr : ℕ} {H : Set (Label d)}
    {D : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
    {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d} (hd : 3 ≤ d)
    (hDo : IsOpen D.carrier) (hp : PatchHyp p C n H tr D a ρ Dρ h Dh) {F : Vec d → Vec d}
    (hF : VecMemLp (2 * d : ℕ) D.carrier F) {dF : Vec d → ℝ} {DdF : Vec d → Vec d}
    {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hdF : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF)
    (hu : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du) :
    (fun x => u x - 1) =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] dF := by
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
      (memLp_indicator_iff_restrict hDo.measurableSet).mpr (hF i)
    have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 2 ≤ 2 * d by omega)
    apply ((hI.mono_measure Measure.restrict_le_self).mono_exponent hq).ae_eq
    exact ae_of_all _ fun x => by
      change D.carrier.indicator (fun y => F y i) x = vecIndicator D.carrier F x i
      by_cases hx : x ∈ D.carrier
      · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
      · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]
  obtain ⟨μ, M, hμ, hc⟩ := patch_coeff_transpose_boundedCoercive hp
  have hm := continuous_id.matrix_transpose.comp_aestronglyMeasurable
    (aestronglyMeasurable_patch_coeff hp)
  exact (isDirichletSolution_zero_unique hd (eBall_isOpen _ _) hB hμ hc hm hDF
    (isDirichletSolution_sub_one hB hu) hdF).1

end IsotropicDrift.Construction

end
