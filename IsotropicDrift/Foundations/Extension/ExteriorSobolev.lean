/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorGradientBound
public import IsotropicDrift.Foundations.Extension.ExteriorLocal
public import IsotropicDrift.Foundations.Extension.ExteriorTrace
public import IsotropicDrift.Foundations.Extension.LocalLipschitz
public import IsotropicDrift.Foundations.Gluing.ContinuousTrace

/-!
# Sobolev gluing for the exterior fill

Section 4 of an earlier version. For smooth ambient data, the local derivative
bounds and continuous wall values give the quantitative Sobolev fill on
the full target patch.
-/

public section

open MeasureTheory Set Metric PDE Filter Function
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

/-- The two restricted norms bound the full norm when the pieces are
disjoint and cover up to a null set. -/
theorem eLpNorm_le_add_of_cover {d : ℕ} {U A B : Set (Vec d)} {q : ℝ≥0∞}
    (hq : 1 ≤ q) {f : Vec d → ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hd : Disjoint A B)
    (hnull : volume (U \ (A ∪ B)) = 0) :
    eLpNorm f q (volumeOn U) ≤ eLpNorm f q (volumeOn A) + eLpNorm f q (volumeOn B) := by
  let fA := A.indicator f
  let fB := B.indicator f
  have hμA : (volumeOn U).restrict A = volumeOn A := by
    rw [volumeOn, Measure.restrict_restrict hA, inter_eq_left.mpr hAU]
  have hμB : (volumeOn U).restrict B = volumeOn B := by
    rw [volumeOn, Measure.restrict_restrict hB, inter_eq_left.mpr hBU]
  have hcover : ∀ᵐ x ∂volumeOn U, x ∈ A ∪ B := by
    rw [ae_iff]
    change (volume.restrict U) (A ∪ B)ᶜ = 0
    rw [Measure.restrict_apply (hA.union hB).compl]
    simpa only [sdiff_eq, inter_comm] using hnull
  have heq : f =ᵐ[volumeOn U] fA + fB := hcover.mono fun x hx => by
    change f x = A.indicator f x + B.indicator f x
    rcases hx with hx | hx
    · rw [indicator_of_mem hx, indicator_of_notMem (fun hx' => disjoint_left.mp hd hx hx'), add_zero]
    · rw [indicator_of_mem hx, indicator_of_notMem (fun hx' => disjoint_left.mp hd hx' hx), zero_add]
  rw [eLpNorm_congr_ae heq, ← hμA, ← hμB, ← eLpNorm_indicator_eq_eLpNorm_restrict hA,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hB]
  exact eLpNorm_add_le hq

private theorem gradMemLp_of_classicalGradient_norm {d : ℕ} {U : Set (Vec d)} {q : ℝ≥0∞}
    {f : Vec d → ℝ}
    (hf : MemLp (fun x => vecEuclideanNorm (classicalGradient f x)) q (volumeOn U)) :
    GradMemLpOn U q (classicalGradient f) := by
  intro i
  apply hf.mono (measurable_fderiv_apply_const ℝ f (basisVec i)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact abs_apply_le_vecEuclideanNorm (classicalGradient f x) i

/-- Glued (W^{1,p}) fill for compact smooth data. The localized estimates
use exterior density and the scalar oscillation inequality (E.1) on the
prescribed observation balls. -/
theorem exists_w1p_exteriorFill_of_contDiff (d : ℕ) (K : ℝ≥0)
    {θ s p A P : ℝ} (hθ : 0 < θ) (hs : 1 ≤ s) (hp : s < p)
    (hA : 4 / 3 ≤ A) (hP : 0 ≤ P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {E U V : Set (Vec d)} {η u : Vec d → ℝ},
      E.Nonempty → IsOpen E → IsOpen U → IsOpen V → U ⊆ V →
      volume (frontier E) = 0 →
      LipschitzWith K η → ContDiff ℝ 1 η →
      (∀ z, η z ∈ Icc (0 : ℝ) 1) →
      EqOn η 1 (euclideanBall 0 2) → EqOn η 0 (euclideanBall 0 3)ᶜ →
      (∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
        (volume (euclideanBall z r ∩ E)).toReal) →
      (∀ x ∈ U \ closure E, euclideanBall x (3 * A * exteriorDepth E x) ⊆ V) →
      ContDiff ℝ 1 u → HasCompactSupport u →
      (∀ x ∈ U \ closure E, ∃ a : ℝ,
        eLpNorm (fun y => u y - a) (ENNReal.ofReal s)
            (volumeOn (euclideanBall x (3 * exteriorDepth E x) ∩ E)) ≤
          ENNReal.ofReal (P * exteriorDepth E x) *
            eLpNorm (fun y => vecEuclideanNorm (classicalGradient u y)) (ENNReal.ofReal s)
              (volumeOn (euclideanBall x (3 * A * exteriorDepth E x) ∩ E))) →
      ∃ w : W1pFunction U (ENNReal.ofReal p),
        w.toFun =ᵐ[volumeOn U] exteriorFill E η u ∧
        EqOn w.toFun u (U ∩ E) ∧ EqOn w.grad (classicalGradient u) (U ∩ E) ∧
        EqOn w.grad (classicalGradient (exteriorFill E η u)) (U \ closure E) ∧
        eLpNorm w.toFun (ENNReal.ofReal p) (volumeOn U) ≤
          C * eLpNorm u (ENNReal.ofReal p) (volumeOn (V ∩ E)) ∧
        eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) (volumeOn U) ≤
          C * eLpNorm (fun x => vecEuclideanNorm (classicalGradient u x))
            (ENNReal.ofReal p) (volumeOn (V ∩ E)) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (hs.trans hp.le)
  have : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨Cg, hCg, hg⟩ := exists_eLpNorm_exteriorFill_gradient_obstacle_le d K hθ hs hp hA hP
  let Cv := ENNReal.ofReal ((6 : ℝ) ^ d / θ) *
    ENNReal.ofReal (2 * (((3 : ℝ) ^ d * p / (p - 1)) ^ (1 / p)))
  have hCv : Cv < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨1 + max Cv Cg, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, max_lt_iff.mpr ⟨hCv, hCg⟩⟩, ?_⟩
  intro E U V η u hne hE hU hV hUV hfront hlip hη hbounds hone hzero hdens hobs hu huc hosc
  let O := U \ closure E
  let S := U ∩ E
  let W := V ∩ E
  let f := exteriorFill E η u
  let g := fun x => vecEuclideanNorm (classicalGradient u x)
  have hO : IsOpen O := hU.sdiff isClosed_closure
  have hS : IsOpen S := hU.inter hE
  have hW : IsOpen W := hV.inter hE
  have hOS : Disjoint O S := disjoint_left.mpr fun x hx hy => hx.2 (subset_closure hy.2)
  have hSU : S ⊆ U := inter_subset_left
  have hOU : O ⊆ U := sdiff_subset
  have hSW : S ⊆ W := inter_subset_inter_left _ hUV
  have hnull : volume (U \ (S ∪ O)) = 0 := by
    apply measure_mono_null _ hfront
    intro x hx
    have hxE : x ∈ closure E := by
      by_contra h
      exact hx.2 (Or.inr ⟨hx.1, h⟩)
    rw [hE.frontier_eq]
    exact ⟨hxE, fun h => hx.2 (Or.inl ⟨hx.1, h⟩)⟩
  let lift := W1pFunction.ofContDiff hU hu huc q
  let data := W1pFunction.ofContDiff hW hu huc q
  have hdata : MemLp u q (volumeOn W) := data.memLp
  have hGdata : MemLp g q (volumeOn W) := data.gradMemLp.memLp_vecEuclideanNorm
  have hA₀ : 0 < A := by linarith
  have hsub (x : Vec d) (hx : x ∈ O) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 3 * A) :
      euclideanBall x (b * exteriorDepth E x) ⊆ V := by
    have ht := exteriorDepth_pos hne hx.2
    apply (euclideanBall_subset_of_center_norm_add_le (by positivity : 0 < b * exteriorDepth E x)
      (by positivity : 0 < 3 * A * exteriorDepth E x) ?_).trans (hobs x hx)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
    exact mul_le_mul_of_nonneg_right hb₁ ht.le
  have hfbd : eLpNorm f q (volumeOn O) ≤ Cv * eLpNorm u q (volumeOn W) :=
    eLpNorm_exteriorFill_obstacle_le hne hE.measurableSet hU.measurableSet hV.measurableSet
      hη.continuous hbounds hone hzero hθ hdens (fun x hx => hsub x hx (by norm_num) (by linarith))
      (hs.trans_lt hp) hu.continuous.measurable hdata
  have hgbd : eLpNorm (fun x => vecEuclideanNorm (classicalGradient f x)) q (volumeOn O) ≤
      Cg * eLpNorm g q (volumeOn W) :=
    hg hne hE.measurableSet hU.measurableSet hV.measurableSet hlip hη hbounds hone hzero
      hdens hobs hq hdata hGdata hosc
  have hfm : MemLp f q (volumeOn O) := memLp_iff.mpr
    (hfbd.trans_lt (ENNReal.mul_lt_top hCv hdata.eLpNorm_lt_top))
  have hgm : GradMemLpOn O q (classicalGradient f) := gradMemLp_of_classicalGradient_norm
    (memLp_iff.mpr (hgbd.trans_lt (ENNReal.mul_lt_top hCg hGdata.eLpNorm_lt_top)))
  have hwf : HasWeakGradientOn O f (classicalGradient f) := by
    apply hasWeakGradientOn_of_locally_lipschitz hO
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hfm.locallyIntegrable hq)
    · intro i
      exact locallyIntegrableOn_of_locallyIntegrable_restrict ((hgm i).locallyIntegrable hq)
    · intro x hx
      have ht := exteriorDepth_pos hne hx.2
      have hloc : IntegrableOn u (euclideanBall x (4 * exteriorDepth E x) ∩ E) :=
        (hu.continuous.continuousOn.integrableOn_compact
          (isCompact_euclideanClosedBall x (by positivity))).mono_set
          (inter_subset_left.trans (euclideanBall_subset_euclideanClosedBall _ _))
      exact exists_lipschitzOnWith_exteriorFill_near hne hE.measurableSet hx.2 hlip
        hbounds hone hzero hθ hdens hloc
  let wO : W1pFunction O q := ⟨f, classicalGradient f, hfm, hgm, hwf⟩
  let parts : Bool → Set (Vec d) := fun i => cond i O S
  have hparts (i : Bool) : IsOpen (parts i) := by cases i; exact hS; exact hO
  have hpartsU (i : Bool) : parts i ⊆ U := by cases i; exact hSU; exact hOU
  have hdisj : Pairwise (Disjoint on parts) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hOS.symm
    · exact hOS
    · exact (hij rfl).elim
  let fields : (i : Bool) → W1pFunction (parts i) q := by
    intro i
    cases i
    · exact lift.restrict hS hSU
    · exact wO
  obtain ⟨w, hw⟩ := Gluing.exists_w1p_glued_of_frontier_tendsto (p := q)
    ENNReal.ofReal_ne_top hU parts hparts hpartsU hdisj fields lift (by
      intro i x hx
      cases i
      · change Tendsto (fun y => u y - u y) _ _
        simp only [sub_self, tendsto_const_nhds]
      · have hxE : x ∈ closure E := by
          by_contra hxE
          have hxo : x ∈ O := ⟨hx.1, hxE⟩
          have hxf : x ∈ frontier O := hx.2
          rw [hO.frontier_eq] at hxf
          exact hxf.2 hxo
        have hcont := continuousAt_exteriorFill_of_mem_closure hxE hne hE.measurableSet
          hu.continuous hη.continuous hbounds hone hzero hθ hdens
        have hzero' : f x - u x = 0 := by
          rw [show f x = u x by exact ite_eq_left hxE, sub_self]
        change Tendsto (fun y => f y - u y) (𝓝[O] x) (𝓝 0)
        rw [← hzero']
        exact (hcont.sub hu.continuous.continuousAt).continuousWithinAt)
  have hwS : EqOn w.toFun u S ∧ EqOn w.grad (classicalGradient u) S := hw false
  have hwO : EqOn w.toFun f O ∧ EqOn w.grad (classicalGradient f) O := hw true
  have hver : EqOn w.toFun f (S ∪ O) := fun x hx => by
    rcases hx with hx | hx
    · exact (hwS.1 hx).trans (exteriorFill_eq hx.2).symm
    · exact hwO.1 hx
  have haec : ∀ᵐ x ∂volumeOn U, x ∈ S ∪ O := by
    rw [ae_iff]
    change (volume.restrict U) (S ∪ O)ᶜ = 0
    rw [Measure.restrict_apply (hS.measurableSet.union hO.measurableSet).compl]
    simpa only [sdiff_eq, inter_comm] using hnull
  refine ⟨w, haec.mono (fun _ hx => hver hx), hwS.1, hwS.2, hwO.2, ?_, ?_⟩
  · refine (eLpNorm_le_add_of_cover hq (f := w.toFun) hS.measurableSet hO.measurableSet
      hSU hOU hOS.symm hnull).trans ?_
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hS.measurableSet (fun _ hx => hwS.1 hx)),
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hO.measurableSet (fun _ hx => hwO.1 hx)), add_mul,
      one_mul]
    exact add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hSW le_rfl))
      (hfbd.trans (mul_le_mul_left (le_max_left _ _) _))
  · refine (eLpNorm_le_add_of_cover hq (f := fun x => vecEuclideanNorm (w.grad x))
      hS.measurableSet hO.measurableSet hSU hOU hOS.symm hnull).trans ?_
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hS.measurableSet
        (fun _ hx => congrArg vecEuclideanNorm (hwS.2 hx))),
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hO.measurableSet
        (fun _ hx => congrArg vecEuclideanNorm (hwO.2 hx))), add_mul, one_mul]
    exact add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hSW le_rfl))
      (hgbd.trans (mul_le_mul_left (le_max_right _ _) _))

end IsotropicDrift.Foundations.Extension
