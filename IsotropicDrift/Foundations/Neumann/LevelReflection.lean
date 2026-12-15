/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gluing.LevelInterface
public import IsotropicDrift.Foundations.Neumann.SmoothPullback
import PDEFoundation.Sobolev.W1p.Smooth

/-!
# Sobolev reflection across a fixed level

For the Neumann reflection in Section 4 of an earlier version, a chart
fixing the common interface gives matching traces for smooth approximants.
Pass to the Sobolev limit by the finite gluing theorem.
-/

public section

open MeasureTheory PDE Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

open IsotropicDrift.Foundations.Gluing

variable {d : ℕ} {U : Set (Vec d)} {g : Vec d → ℝ} {c : ℝ}

private theorem level_of_frontier_false (hU : IsOpen U) (hg : Continuous g)
    {x : Vec d} (hx : x ∈ U ∩ frontier (levelSide U g c false)) : g x = c := by
  have hside := isOpen_levelSide hU hg c false
  have hfront := hside.frontier_eq ▸ hx.2
  have hle : c ≤ g x :=
    closure_minimal (fun _ hy => hy.2.le) (isClosed_Ici.preimage hg) hfront.1
  exact le_antisymm (le_of_not_gt fun h => hfront.2 ⟨hx.1, h⟩) hle

private theorem tendsto_coordinates_of_tendsto_pairNorm {p : ℝ}
    {V : Set (Vec d)} (u : W1pFunction V (ENNReal.ofReal p))
    (v : ℕ → W1pFunction V (ENNReal.ofReal p))
    (h : Tendsto (fun n => w1pPairNorm V p ((v n).toFun - u.toFun) ((v n).grad - u.grad))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => v n x - u x) (ENNReal.ofReal p) (volumeOn V)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n => eLpNorm (fun x => (v n).grad x i - u.grad x i)
      (ENNReal.ofReal p) (volumeOn V)) atTop (𝓝 0) := by
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun _ => le_add_right le_rfl)
  · intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) fun n => ?_
    have hm := ((v n).gradMemLp i).aestronglyMeasurable.sub (u.gradMemLp i).aestronglyMeasurable
    exact (eLpNorm_mono_real hm fun x => by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_vecEuclideanNorm ((v n).grad x - u.grad x) i).trans (le_add_left le_rfl)

/-- Reflection across a null level extends a Sobolev function to both
sides when the smooth chart fixes the interface and maps the second
side into the first. The extension has the stated value and gradient
on each open side. -/
theorem exists_w1p_reflected_across_level
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hg : Continuous g)
    (hnull : volume {x | g x = c} = 0) {φ : Vec d → Vec d}
    (hφ : ContDiffOn ℝ 1 φ U) (hm : Measurable φ)
    (hFix : ∀ x ∈ U, g x = c → φ x = x)
    (hUV : MapsTo φ (levelSide U g c false) (levelSide U g c true))
    {J : ℝ≥0∞} (hJ : J ≠ ∞)
    (hmap : Measure.map φ (volumeOn (levelSide U g c false)) ≤ J • volumeOn (levelSide U g c true))
    {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ x ∈ levelSide U g c false, ∀ i : Fin d,
      vecEuclideanNorm (fderiv ℝ φ x (basisVec i)) ≤ L)
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction (levelSide U g c true) (ENNReal.ofReal p))
    (hu : TraceLane.ApproxW1p (levelSide U g c true) p u) :
    ∃ z : W1pFunction U (ENNReal.ofReal p),
      EqOn z.toFun u.toFun (levelSide U g c true) ∧
      EqOn z.grad u.grad (levelSide U g c true) ∧
      EqOn z.toFun (u.toFun ∘ φ) (levelSide U g c false) ∧
      EqOn z.grad (pullbackGradient φ u.grad) (levelSide U g c false) := by
  let V := levelSide U g c true
  let W := levelSide U g c false
  let q := ENNReal.ofReal p
  let : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp⟩
  have hVo := isOpen_levelSide hU hg c true
  have hWo := isOpen_levelSide hU hg c false
  have hWsub := levelSide_subset (U := U) g c false
  have hVsub := levelSide_subset (U := U) g c true
  have hφW := hφ.mono hWsub
  let reflect (v : W1pFunction V q)
      (hv : HasWeakGradientOn W (v.toFun ∘ φ) (pullbackGradient φ v.grad)) :
      W1pFunction W q :=
    { toFun := v.toFun ∘ φ
      grad := pullbackGradient φ v.grad
      memLp := (memLp_comp_and_eLpNorm_le_of_map_volumeOn_le hJ hm hmap v.memLp).1
      gradMemLp := (gradMemLpOn_pullbackGradient hWo hφW hm hJ hmap hL hD v.gradMemLp).1
      hasWeakGradient := hv }
  let u' := reflect u (hasWeakGradientOn_pullback_of_smooth_density hWo hVo (hUb.subset hVsub)
    hφW hm hUV hJ hmap hL hD hp u hu)
  let target : ∀ b, W1pFunction (levelSide U g c b) q
    | false => u'
    | true => u
  choose f hf hfclose using fun n : ℕ =>
    hu (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  let lift (n : ℕ) : W1pFunction U q :=
    W1pFunction.ofContDiffOnIsSobolevRegularDomain
      ⟨hU.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hUb⟩
      ((hf n).of_le (by simp) : ContDiff ℝ 1 (f n))
  let v (n : ℕ) := (lift n).restrict hVo hVsub
  let v' (n : ℕ) := reflect (v n) (hasWeakGradientOn_comp_contDiff hWo hφW hUV (hf n))
  let piece (n : ℕ) : ∀ b, W1pFunction (levelSide U g c b) q
    | false => v' n
    | true => v n
  have hTrace (n : ℕ) (b : Bool) (x : Vec d) (hx : x ∈ U ∩ frontier (levelSide U g c b)) :
      Tendsto (fun y => (piece n b).toFun y - (lift n).toFun y)
        (𝓝[levelSide U g c b] x) (𝓝 0) := by
    cases b
    · have hfix := hFix x hx.1 (level_of_frontier_false hU hg hx)
      have hcφ := (hφ.continuousOn x hx.1).continuousAt (hU.mem_nhds hx.1)
      have hc : ContinuousAt (fun y => f n (φ y) - f n y) x :=
        ((hf n).continuous.continuousAt.comp hcφ).sub (hf n).continuous.continuousAt
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := W))
      change Tendsto (fun y => f n (φ y) - f n y) (𝓝[W] x) (𝓝 0)
      rwa [hfix, sub_self] at ht
    · change Tendsto (fun y => f n y - f n y) (𝓝[V] x) (𝓝 0)
      simp only [sub_self, tendsto_const_nhds]
  have hClose : Tendsto (fun n => w1pPairNorm V p ((v n).toFun - u.toFun)
      ((v n).grad - u.grad)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (fun _ => bot_le) (fun n => (hfclose n).le)
  have hT := tendsto_coordinates_of_tendsto_pairNorm u v hClose
  have hT' := tendsto_pullback_of_tendsto_pairNorm hWo hφW hm hJ hmap hL hD hp u v hClose
  obtain ⟨z, hz⟩ := exists_w1p_glued_of_piecewise_approx_of_frontier_tendsto
    (ENNReal.ofReal_ne_top (r := p)) hU (levelSide U g c) (isOpen_levelSide hU hg c)
    (levelSide_subset g c) (pairwise_disjoint_levelSide g c)
    (volume_sdiff_iUnion_levelSide hnull) target piece lift hTrace
    (fun b => Bool.rec hT'.1 hT.1 b) (fun b => Bool.rec hT'.2 hT.2 b)
  exact ⟨z, (hz true).1, (hz true).2, (hz false).1, (hz false).2⟩

end IsotropicDrift.Foundations.Neumann
