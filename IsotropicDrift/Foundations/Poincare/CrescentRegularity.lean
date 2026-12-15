/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentGeometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Quantitative regularity of the crescent chart

In the annular Poincaré estimates the linear row frame and its inverse are both bounded and the
translated sphere stays a fixed distance from the centre. A compact
parameter family controls both chart Lipschitz constants and the inverse
derivative uniformly.
-/

public section

open Set
open scoped NNReal Topology ContDiff

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private abbrev ChartData (d : ℕ) :=
  (Vec d →L[ℝ] Vec d) × (Vec d →L[ℝ] Vec d) × Vec d

private abbrev ChartInput (d : ℕ) := ChartData d × Vec d

private def chartData (T : CoordEquiv d) (β : Vec d) : ChartData d :=
  (T.toContinuousLinearMap, T.symm.toContinuousLinearMap, β)

private noncomputable def jointDirection (p : ChartInput d) : Vec d :=
  p.1.1 (radialUnit p.2) + vecEuclideanNorm p.2 • p.1.2.2

private noncomputable def jointChart (p : ChartInput d) : Vec d :=
  vecEuclideanNorm p.2 • radialUnit (jointDirection p)

private noncomputable def inverseDirection (p : ChartInput d) : Vec d :=
  p.1.2.1 (radialUnit p.2)

private noncomputable def inverseOffset (p : ChartInput d) : Vec d :=
  p.1.2.1 (vecEuclideanNorm p.2 • p.1.2.2)

private noncomputable def jointInv (p : ChartInput d) : Vec d :=
  vecEuclideanNorm p.2 •
    (rayParameter (inverseDirection p) (inverseOffset p) • inverseDirection p - inverseOffset p)

private theorem contDiff_vecNormSq : ContDiff ℝ 1 (vecNormSq (d := d)) := by
  change ContDiff ℝ 1 (fun x : Vec d => vecNormSq x)
  have h : (fun x : Vec d => vecNormSq x) = fun x => euclideanSqDist x 0 := by
    simp only [euclideanSqDist, sub_zero]
  rw [h]
  exact (contDiff_euclideanSqDist_left 0).of_le (by simp)

private theorem contDiffAt_euclideanNorm {x : Vec d} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 vecEuclideanNorm x :=
  (contDiff_vecNormSq).contDiffAt.sqrt (fun h => hx (vecNormSq_eq_zero h))

private theorem contDiffAt_radialUnit {x : Vec d} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 radialUnit x :=
  ((contDiffAt_euclideanNorm hx).inv (vecEuclideanNorm_pos_iff.mpr hx).ne')
    |>.smul contDiffAt_id

private theorem contDiff_vecDot :
    ContDiff ℝ 1 (fun p : Vec d × Vec d => vecDot p.1 p.2) := by
  unfold vecDot
  exact ContDiff.sum fun i _ =>
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul
      ((contDiff_apply ℝ ℝ i).comp contDiff_snd)

private theorem contDiffAt_rayParameter {w b : Vec d} (hw : w ≠ 0)
    (hb : vecNormSq b < 1) :
    ContDiffAt ℝ 1 (fun p : Vec d × Vec d => rayParameter p.1 p.2) (w, b) := by
  have hs : vecNormSq w ≠ 0 := fun h => hw (vecNormSq_eq_zero h)
  have hc : 0 < vecNormSq w := lt_of_le_of_ne (vecNormSq_nonneg w) hs.symm
  have c := (contDiff_vecDot (d := d)).contDiffAt (x := (w, b))
  have a := ((contDiff_vecNormSq).comp contDiff_fst).contDiffAt (x := (w, b))
  have u := ((contDiff_vecNormSq).comp contDiff_snd).contDiffAt (x := (w, b))
  have hD : 0 < vecDot w b ^ 2 + vecNormSq w * (1 - vecNormSq b) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hc (sub_pos.mpr hb))
  exact (c.add (((c.pow 2).add (a.mul (contDiffAt_const.sub u))).sqrt hD.ne')).div a hs

private theorem contDiffAt_jointChart {p : ChartInput d} (hx : p.2 ≠ 0)
    (hdir : jointDirection p ≠ 0) : ContDiffAt ℝ 1 jointChart p := by
  have hm := (contDiffAt_euclideanNorm hx).comp p contDiff_snd.contDiffAt
  have hr := (contDiffAt_radialUnit hx).comp p contDiff_snd.contDiffAt
  have hT : ContDiffAt ℝ 1 (fun z : ChartInput d => z.1.1) p := by fun_prop
  have hb : ContDiffAt ℝ 1 (fun z : ChartInput d => z.1.2.2) p := by fun_prop
  have hd : ContDiffAt ℝ 1 jointDirection p := (hT.clm_apply hr).add (hm.smul hb)
  exact hm.smul ((contDiffAt_radialUnit hdir).comp p hd)

private theorem contDiffAt_jointInv {p : ChartInput d} (hx : p.2 ≠ 0)
    (ha : inverseDirection p ≠ 0) (hb : vecNormSq (inverseOffset p) < 1) :
    ContDiffAt ℝ 1 jointInv p := by
  have hm := (contDiffAt_euclideanNorm hx).comp p contDiff_snd.contDiffAt
  have hr := (contDiffAt_radialUnit hx).comp p contDiff_snd.contDiffAt
  have hS : ContDiffAt ℝ 1 (fun z : ChartInput d => z.1.2.1) p := by fun_prop
  have hβ : ContDiffAt ℝ 1 (fun z : ChartInput d => z.1.2.2) p := by fun_prop
  have hu : ContDiffAt ℝ 1 inverseDirection p := hS.clm_apply hr
  have hv : ContDiffAt ℝ 1 inverseOffset p := hS.clm_apply (hm.smul hβ)
  have ht := (contDiffAt_rayParameter ha hb).comp p (hu.prodMk hv)
  exact hm.smul ((ht.smul hu).sub hv)

private def chartParameterSet (d : ℕ) (q K : ℝ) : Set (ChartData d) :=
  Metric.closedBall 0 K ∩
    {p | p.1 ∘L p.2.1 = ContinuousLinearMap.id ℝ (Vec d) ∧
      p.2.1 ∘L p.1 = ContinuousLinearMap.id ℝ (Vec d)} ∩
    {p | vecNormSq (p.2.1 p.2.2) ≤ (1 / (4 * q)) ^ 2}

/-- A compact radial neighborhood of the shell used for derivative bounds. -/
@[expose] def paddedClosedShell (d : ℕ) (q : ℝ) : Set (Vec d) :=
  {x | vecEuclideanNorm x ∈ Icc (1 / 2) (2 * q)}

private theorem isCompact_chartParameterSet (q K : ℝ) :
    IsCompact (chartParameterSet d q K) := by
  have hT : Continuous (fun p : ChartData d => p.1) := continuous_fst
  have hS : Continuous (fun p : ChartData d => p.2.1) := continuous_fst.comp continuous_snd
  have hb : Continuous (fun p : ChartData d => p.2.2) := continuous_snd.comp continuous_snd
  have hTS : Continuous (fun p : ChartData d => p.1 ∘L p.2.1) :=
    (ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Vec d)).continuous₂.comp
      (hT.prodMk hS)
  have hST : Continuous (fun p : ChartData d => p.2.1 ∘L p.1) :=
    (ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Vec d)).continuous₂.comp
      (hS.prodMk hT)
  apply ((isCompact_closedBall (0 : ChartData d) K).inter_right
    ((isClosed_eq hTS continuous_const).inter (isClosed_eq hST continuous_const))).inter_right
  exact isClosed_le ((contDiff_vecNormSq).continuous.comp (hS.clm_apply hb)) continuous_const

private theorem isCompact_paddedClosedShell {q : ℝ} (hq : 0 < q) :
    IsCompact (paddedClosedShell d q) := by
  refine (isCompact_euclideanClosedBall (0 : Vec d) (show 0 ≤ 2 * q by positivity))
    |>.of_isClosed_subset (isClosed_Icc.preimage continuous_vecEuclideanNorm) ?_
  intro x hx
  exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
    (by simpa only [sub_zero] using hx.2)

private theorem joint_enclosure {p : ChartInput d} {q K : ℝ} (hq : 0 < q)
    (hp : p.1 ∈ chartParameterSet d q K)
    (hx : p.2 ∈ paddedClosedShell d q) :
    vecNormSq (inverseOffset p) < 1 := by
  have hρ : vecEuclideanNorm p.2 ≤ 2 * q := hx.2
  have h1 : (vecEuclideanNorm p.2)^2 ≤ (2 * q)^2 :=
    (sq_le_sq₀ (vecEuclideanNorm_nonneg _) (by positivity)).mpr hρ
  rw [inverseOffset, map_smul, vecNormSq_smul]
  calc
    _ ≤ (2 * q)^2 * (1 / (4 * q))^2 := by
      exact mul_le_mul h1 hp.2 (vecNormSq_nonneg _) (sq_nonneg _)
    _ = 1 / 4 := by field_simp; ring
    _ < _ := by norm_num

private theorem chartData_mem {q K : ℝ} (T : CoordEquiv d) (β : Vec d)
    (hT : ‖T.toContinuousLinearMap‖ ≤ K) (hS : ‖T.symm.toContinuousLinearMap‖ ≤ K)
    (hβ : ‖β‖ ≤ K) (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2) :
    chartData T β ∈ chartParameterSet d q K := by
  refine ⟨⟨?_, ?_, ?_⟩, hsmall⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    exact max_le hT (max_le hS hβ)
  · apply ContinuousLinearMap.ext
    intro x
    exact T.apply_symm_apply x
  · apply ContinuousLinearMap.ext
    intro x
    exact T.symm_apply_apply x

/-- A fixed shell ratio and bounds for the frame and its inverse control both
chart Lipschitz constants and the inverse Sobolev energy distortion. -/
theorem exists_uniform_crescentChart_bounds (q K : ℝ) (hq : 1 < q) :
    ∃ L₁ L₂ : ℝ≥0, ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2 →
      LipschitzOnWith L₁ (crescentChart T β) (paddedClosedShell d q) ∧
      LipschitzOnWith L₂ (crescentChartInv T β) (paddedClosedShell d q) ∧
      ∀ x ∈ roundAnnulus (0 : Vec d) 1 q,
        (∑ i : Fin d, vecNormSq (fderiv ℝ (crescentChartInv T β) x (basisVec i))) ≤
          (d : ℝ)^2 * (L₂ : ℝ)^2 := by
  let P := chartParameterSet d q K
  let W := paddedClosedShell d q
  have hComp : IsCompact (P ×ˢ W) :=
    (isCompact_chartParameterSet q K).prod (isCompact_paddedClosedShell (zero_lt_one.trans hq))
  have hN (p : ChartInput d) (hp : p ∈ P ×ˢ W) : p.2 ≠ 0 := by
    have hρ : (1 / 2 : ℝ) ≤ vecEuclideanNorm p.2 := hp.2.1
    exact vecEuclideanNorm_pos_iff.mp ((show (0 : ℝ) < 1 / 2 by norm_num).trans_le hρ)
  have hOff (p : ChartInput d) (hp : p ∈ P ×ˢ W) : vecNormSq (inverseOffset p) < 1 :=
    joint_enclosure (zero_lt_one.trans hq) hp.1 hp.2
  have hA (p : ChartInput d) (hp : p ∈ P ×ˢ W) : inverseDirection p ≠ 0 := by
    intro he
    have hinv : p.1.1 (p.1.2.1 (radialUnit p.2)) = radialUnit p.2 :=
      DFunLike.congr_fun hp.1.1.2.1 _
    change p.1.2.1 (radialUnit p.2) = 0 at he
    rw [he, map_zero] at hinv
    have h := norm_radialUnit (hN p hp)
    rw [← hinv, vecEuclideanNorm_eq_zero_iff.mpr rfl] at h
    exact zero_ne_one h
  have hDir (p : ChartInput d) (hp : p ∈ P ×ˢ W) : jointDirection p ≠ 0 := by
    intro he
    have h := congrArg p.1.2.1 he
    have hr : p.1.2.1 (p.1.1 (radialUnit p.2)) = radialUnit p.2 :=
      DFunLike.congr_fun hp.1.1.2.2 _
    simp only [jointDirection, map_add, hr, map_zero] at h
    have hn := norm_radialUnit (hN p hp)
    rw [eq_neg_of_add_eq_zero_left h, vecEuclideanNorm_neg] at hn
    have ho := hOff p hp
    change vecNormSq (p.1.2.1 (vecEuclideanNorm p.2 • p.1.2.2)) < 1 at ho
    rw [← vecEuclideanNorm_sq, hn, one_pow] at ho
    exact lt_irrefl _ ho
  have hSmooth₁ (p : ChartInput d) (hp : p ∈ P ×ˢ W) :=
    contDiffAt_jointChart (hN p hp) (hDir p hp)
  have hSmooth₂ (p : ChartInput d) (hp : p ∈ P ×ˢ W) :=
    contDiffAt_jointInv (hN p hp) (hA p hp) (hOff p hp)
  obtain ⟨L₁, hL₁⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hComp
    (fun p hp => by
      obtain ⟨L, V, hV, hd⟩ := (hSmooth₁ p hp).exists_lipschitzOnWith
      exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, hd⟩)
  obtain ⟨L₂, hL₂⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hComp
    (fun p hp => by
      obtain ⟨L, V, hV, hd⟩ := (hSmooth₂ p hp).exists_lipschitzOnWith
      exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, hd⟩)
  refine ⟨L₁, L₂, fun T β hT hS hβ hsmall => ?_⟩
  let t := chartData T β
  have ht : t ∈ P := chartData_mem T β hT hS hβ hsmall
  have h₁ : LipschitzOnWith L₁ (crescentChart T β) W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hL₁.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
    simp only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg (x := x) (y := y))] at h
    exact h
  have h₂ : LipschitzOnWith L₂ (crescentChartInv T β) W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hL₂.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
    simp only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg (x := x) (y := y))] at h
    exact h
  refine ⟨h₁, h₂, fun x hx => ?_⟩
  have hx' := (mem_roundAnnulus (z := (0 : Vec d)) zero_le_one (zero_lt_one.trans hq)).mp hx
  simp only [sub_zero] at hx'
  have hOpen : IsOpen {y : Vec d | vecEuclideanNorm y ∈ Ioo (1 / 2) (2 * q)} :=
    isOpen_Ioo.preimage continuous_vecEuclideanNorm
  have hN : W ∈ 𝓝 x :=
    Filter.mem_of_superset (hOpen.mem_nhds
      (show vecEuclideanNorm x ∈ Ioo _ _ from ⟨by linarith [hx'.1], by linarith [hx'.2, hq]⟩))
      (preimage_mono Ioo_subset_Icc_self)
  have hder := norm_fderiv_le_of_lipschitzOn ℝ hN h₂
  calc
    _ ≤ ∑ i : Fin d, (d : ℝ) * (L₂ : ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply (vecNormSq_le_natCast_mul_norm_sq _).trans
      have hEi : ‖basisVec i‖ ≤ 1 := by rw [← vecEuclideanNorm_basisVec i]; exact norm_le_vecEuclideanNorm _
      have hh := (fderiv ℝ (crescentChartInv T β) x).le_opNorm (basisVec i)
      have hh' := hh.trans ((mul_le_of_le_one_right (norm_nonneg _) hEi).trans hder)
      gcongr
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring


/-- The squared enclosure condition throughout the shell follows from the
bound on the translated inverse frame vector. -/
theorem crescent_enclosure_of_small (T : CoordEquiv d) (β : Vec d) {q : ℝ} (hq : 1 < q)
    (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2)
    {x : Vec d} (hx : x ∈ paddedClosedShell d q) :
    vecNormSq (T.symm (vecEuclideanNorm x • β)) < 1 := by
  let K := max ‖T.toContinuousLinearMap‖ (max ‖T.symm.toContinuousLinearMap‖ ‖β‖)
  have hK₁ : ‖T.toContinuousLinearMap‖ ≤ K := le_max_left _ _
  have hK₂ : ‖T.symm.toContinuousLinearMap‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₃ : ‖β‖ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  exact joint_enclosure (p := (chartData T β, x)) (zero_lt_one.trans hq)
    (chartData_mem T β hK₁ hK₂ hK₃ hsmall) hx

/-- The unit template lies strictly inside the padded compact radial region. -/
theorem roundAnnulus_subset_paddedClosedShell {q : ℝ} (hq : 1 < q) :
    roundAnnulus (0 : Vec d) 1 q ⊆ paddedClosedShell d q := by
  intro x hx
  have h := (mem_roundAnnulus (z := (0 : Vec d)) zero_le_one (zero_lt_one.trans hq)).mp hx
  simp only [sub_zero] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2, hq]⟩

/-- The inverse chart is C¹ on the normalized round shell. -/
theorem contDiffOn_crescentChartInv (T : CoordEquiv d) (β : Vec d) {q : ℝ} (hq : 1 < q)
    (hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2) :
    ContDiffOn ℝ 1 (crescentChartInv T β) (roundAnnulus 0 1 q) := by
  intro x hx
  let p : ChartInput d := (chartData T β, x)
  have hxW := roundAnnulus_subset_paddedClosedShell hq hx
  have hx0 : x ≠ 0 :=
    vecEuclideanNorm_pos_iff.mp ((show (0 : ℝ) < 1 / 2 by norm_num).trans_le hxW.1)
  have hA : inverseDirection p ≠ 0 := by
    change T.symm (radialUnit x) ≠ 0
    intro h
    have hn := norm_radialUnit hx0
    have he := T.symm.injective (show T.symm (radialUnit x) = T.symm 0 by rw [h, map_zero])
    rw [he, vecEuclideanNorm_eq_zero_iff.mpr rfl] at hn
    exact zero_ne_one hn
  have hB : vecNormSq (inverseOffset p) < 1 := crescent_enclosure_of_small T β hq hsmall hxW
  have hi := contDiffAt_jointInv (p := p) hx0 hA hB
  have hcomp := hi.comp x
    (contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ 1
      (fun y : Vec d => (chartData T β, y)) x)
  exact hcomp.contDiffWithinAt

end IsotropicDrift.Foundations.Poincare
