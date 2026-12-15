/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentRegularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Near-identity derivative of the radial crescent chart

Section 4 of an earlier version, proof step `e.annular.8`.
The derivative of the actual radius-preserving chart converges uniformly
to the identity as the parent frame and curvatures tend to their flat values.
-/

public section

open Set Filter PDE
open scoped Topology ContDiff

namespace IsotropicDrift.Foundations.Clearing

open Poincare

private abbrev Parameters (d : ℕ) := (Vec d →L[ℝ] Vec d) × Vec d

variable {d : ℕ}

private abbrev identityParameters : Parameters d :=
  (ContinuousLinearMap.id ℝ (Vec d), 0)

private noncomputable def chartDirection (p : Parameters d × Vec d) : Vec d :=
  p.1.1 (radialUnit p.2) + vecEuclideanNorm p.2 • p.1.2

private noncomputable def chartFamily (p : Parameters d × Vec d) : Vec d :=
  vecEuclideanNorm p.2 • radialUnit (chartDirection p)

private theorem contDiffAt_vecEuclideanNorm {x : Vec d} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 vecEuclideanNorm x := by
  have h : (fun z : Vec d => vecNormSq z) = fun z => euclideanSqDist z 0 := by
    simp only [euclideanSqDist, sub_zero]
  have hs : ContDiff ℝ 1 (fun z : Vec d => vecNormSq z) := by
    rw [h]
    exact (contDiff_euclideanSqDist_left 0).of_le (by simp)
  exact hs.contDiffAt.sqrt (fun hz => hx (vecNormSq_eq_zero hz))

private theorem contDiffAt_radialUnit {x : Vec d} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 radialUnit x :=
  ((contDiffAt_vecEuclideanNorm hx).inv (vecEuclideanNorm_pos_iff.mpr hx).ne').smul contDiffAt_id

private theorem contDiffAt_chartFamily {p : Parameters d × Vec d}
    (hx : p.2 ≠ 0) (hn : chartDirection p ≠ 0) :
    ContDiffAt ℝ 1 chartFamily p := by
  have hr := (contDiffAt_vecEuclideanNorm hx).comp p contDiff_snd.contDiffAt
  have hu := (contDiffAt_radialUnit hx).comp p contDiff_snd.contDiffAt
  have hT : ContDiffAt ℝ 1 (fun w : Parameters d × Vec d => w.1.1) p := by fun_prop
  have hb : ContDiffAt ℝ 1 (fun w : Parameters d × Vec d => w.1.2) p := by fun_prop
  have hw : ContDiffAt ℝ 1 chartDirection p := (hT.clm_apply hu).add (hr.smul hb)
  exact hr.smul ((contDiffAt_radialUnit hn).comp p hw)

private theorem direction_at_identity {x : Vec d} :
    chartDirection (identityParameters, x) = radialUnit x := by
  simp only [chartDirection, ContinuousLinearMap.id_apply, smul_zero, add_zero]

private theorem chart_at_identity {x : Vec d} (hx : x ≠ 0) :
    chartFamily (identityParameters, x) = x := by
  have hu : radialUnit (radialUnit x) = radialUnit x := by
    unfold radialUnit at *
    change (vecEuclideanNorm (radialUnit x))⁻¹ • radialUnit x = radialUnit x
    rw [norm_radialUnit hx, inv_one, one_smul]
  rw [chartFamily, direction_at_identity, hu, norm_smul_radialUnit_self hx]

private noncomputable def chartDerivative (p : Parameters d × Vec d) : Vec d →L[ℝ] Vec d :=
  fderiv ℝ (fun x => chartFamily (p.1, x)) p.2

private theorem continuousAt_chartDerivative {x : Vec d} (hx : x ≠ 0) :
    ContinuousAt chartDerivative (identityParameters, x) := by
  have hn : chartDirection (identityParameters, x) ≠ 0 := by
    rw [direction_at_identity]
    exact vecEuclideanNorm_pos_iff.mp (by rw [norm_radialUnit hx]; exact zero_lt_one)
  have h := (contDiffAt_chartFamily hx hn).continuousAt_fderiv (by norm_num)
  let E : Vec d →L[ℝ] Parameters d × Vec d :=
    (0 : Vec d →L[ℝ] Parameters d).prod (ContinuousLinearMap.id ℝ (Vec d))
  have hdiff : ∀ᶠ q : Parameters d × Vec d in 𝓝 (identityParameters, x),
      DifferentiableAt ℝ chartFamily q :=
    (contDiffAt_chartFamily hx hn).eventually (by simp) |>.mono
      (fun _ hq => hq.differentiableAt (by norm_num))
  have heq : chartDerivative =ᶠ[𝓝 (identityParameters, x)]
      (fun q => (fderiv ℝ chartFamily q).comp E) := by
    filter_upwards [hdiff] with q hq
    have hE : HasFDerivAt (fun y : Vec d => (q.1, y)) E q.2 := by
      exact (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    exact (hq.hasFDerivAt.comp q.2 hE).fderiv
  have hc : ContinuousAt (fun q : Parameters d × Vec d => (fderiv ℝ chartFamily q).comp E)
      (identityParameters, x) :=
    ((ContinuousLinearMap.compL ℝ (Vec d) (Parameters d × Vec d) (Vec d)).continuous₂
      |>.continuousAt).comp (h.prodMk continuousAt_const)
  exact hc.congr heq.symm

private theorem chartDerivative_at_identity {x : Vec d} (hx : x ≠ 0) :
    chartDerivative (identityParameters, x) = ContinuousLinearMap.id ℝ (Vec d) := by
  have heq : (fun y : Vec d => chartFamily (identityParameters, y)) =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact chart_at_identity hy
  rw [chartDerivative, heq.fderiv_eq, fderiv_id]

/-- The forward radial chart is smooth to first order on the normalized
physical crescent in the enclosure range of Section 4 of an earlier version. -/
theorem contDiffOn_forward_crescentChart (T : CoordEquiv d) (β : Vec d) {q : ℝ}
    (hq : 1 < q) (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2)
    (I : Finset (Fin d)) : ContDiffOn ℝ 1 (crescentChart T β) (physicalCrescent T β I q) := by
  intro x hx
  have hxW := roundAnnulus_subset_paddedClosedShell hq hx.1
  have hx0 : x ≠ 0 := vecEuclideanNorm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hxW.1)
  have henc := crescent_enclosure_of_small T β hq hsmall hxW
  change ContDiffWithinAt ℝ 1 (fun y => chartFamily ((T.toContinuousLinearMap, β), y))
    (physicalCrescent T β I q) x
  have hc : ContDiffAt ℝ 1 chartFamily ((T.toContinuousLinearMap, β), x) :=
    contDiffAt_chartFamily hx0 (crescentDirection_ne_zero T β hx0 henc)
  exact (hc.comp x (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

/-- Uniform smallness of the differential on the closed shell for the
actual chart of Section 4 of an earlier version. The chosen neighborhood is independent of the
subset of coordinates corresponding to incident parents. -/
theorem eventually_norm_fderiv_crescentChart_sub_id_lt (q : ℝ) (hq : 1 < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : (Vec d →L[ℝ] Vec d) × Vec d in
        𝓝 (ContinuousLinearMap.id ℝ (Vec d), 0),
      ∀ (T : CoordEquiv d) (β : Vec d), p = (T.toContinuousLinearMap, β) →
        ∀ x ∈ paddedClosedShell d q,
          ‖fderiv ℝ (crescentChart T β) x - ContinuousLinearMap.id ℝ (Vec d)‖ < ε := by
  let W := paddedClosedShell d q
  have hW : IsCompact W :=
    (isCompact_euclideanClosedBall (0 : Vec d) (by positivity : 0 ≤ 2 * q)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_vecEuclideanNorm) (fun x hx =>
        (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
          (by simpa only [sub_zero] using hx.2))
  let S : Set (Parameters d × Vec d) :=
    {p | ‖chartDerivative p - ContinuousLinearMap.id ℝ (Vec d)‖ < ε}
  have hS : S ∈ 𝓝 identityParameters ×ˢ 𝓝ˢ W := by
    apply hW.mem_prod_nhdsSet_of_forall
    intro x hx
    have hx₀ : x ≠ 0 := vecEuclideanNorm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1)
    have hcont := (continuousAt_chartDerivative hx₀).sub
      (continuousAt_const (y := ContinuousLinearMap.id ℝ (Vec d)))
    have hmem : chartDerivative (identityParameters, x) - ContinuousLinearMap.id ℝ (Vec d)
        ∈ Metric.ball 0 ε := by
      rw [chartDerivative_at_identity hx₀, sub_self]
      exact Metric.mem_ball_self hε
    rw [← nhds_prod_eq]
    have hh := hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem)
    refine Filter.mem_of_superset hh fun y hy => ?_
    change chartDerivative y - ContinuousLinearMap.id ℝ (Vec d) ∈ Metric.ball 0 ε at hy
    change ‖chartDerivative y - ContinuousLinearMap.id ℝ (Vec d)‖ < ε
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  obtain ⟨V, hV, W', hW', hsub⟩ := Filter.mem_prod_iff.mp hS
  filter_upwards [hV] with p hp T β hpb x hx
  have hxW : x ∈ W := hx
  have h := hsub (show (p, x) ∈ V ×ˢ W' from ⟨hp, (subset_of_mem_nhdsSet hW') hxW⟩)
  subst p
  exact h

end IsotropicDrift.Foundations.Clearing
