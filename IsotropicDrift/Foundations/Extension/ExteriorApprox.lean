/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorSobolev
public import IsotropicDrift.Foundations.Extension.ExteriorLinear
public import IsotropicDrift.Foundations.Extension.Density
import PDEFoundation.Sobolev.W1p.Closure

/-!
# Exterior extension for Sobolev data

Section 4 of an earlier version, (E.7). Compact smooth data approximate the
input on the observation patch. The uniform localized bounds pass to the
weak-gradient graph, identifying the limit with the average (E.6).
-/

public section

open MeasureTheory Set PDE Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

private theorem integrableOn_ball_inter_of_memLp {d : ℕ} {W E : Set (Vec d)}
    {f : Vec d → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (hf : MemLp f q (volumeOn W))
    {x : Vec d} {r : ℝ} (hr : 0 ≤ r) (hsub : euclideanBall x r ∩ E ⊆ W) :
    IntegrableOn f (euclideanBall x r ∩ E) := by
  have : IsFiniteMeasure (volumeOn (euclideanBall x r ∩ E)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top (volume_euclideanBall_ne_top _ hr)
      (measure_mono inter_subset_left))
  exact (hf.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable hq

private theorem tendsto_zero_of_inv_nat_bound {f : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C < ⊤) (h : ∀ k, f k ≤ C * ((k : ℝ≥0∞))⁻¹) :
    Tendsto f atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC.ne)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) h

/-- Localized exterior extension for (W^{1,p}) data when the observation
patch admits the smooth ambient approximation used in the manuscript.
The stated oscillation hypothesis is the exterior Poincaré estimate (E.1). -/
theorem exists_w1p_exteriorFill (n : ℕ) (K : ℝ≥0)
    {θ s p A P : ℝ} (hθ : 0 < θ) (hs : 1 ≤ s) (hp : s < p)
    (hA : 4 / 3 ≤ A) (hP : 0 ≤ P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {E U V : Set (Vec (n + 1))} {η : Vec (n + 1) → ℝ},
        E.Nonempty → IsOpen E → IsOpen U → IsOpen V → U ⊆ V →
        volume (frontier E) = 0 →
        Bornology.IsBounded (V ∩ E) → HasLocalInwardDirections (V ∩ E) →
        LipschitzWith K η → ContDiff ℝ 1 η →
        (∀ z, η z ∈ Icc (0 : ℝ) 1) →
        EqOn η 1 (euclideanBall 0 2) → EqOn η 0 (euclideanBall 0 3)ᶜ →
        (∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
          (volume (euclideanBall z r ∩ E)).toReal) →
        (∀ x ∈ U \ closure E, euclideanBall x (3 * A * exteriorDepth E x) ⊆ V) →
        (∀ v : W1pFunction (V ∩ E) (ENNReal.ofReal p), ∀ x ∈ U \ closure E, ∃ a : ℝ,
          eLpNorm (fun y => v.toFun y - a) (ENNReal.ofReal s)
              (volumeOn (euclideanBall x (3 * exteriorDepth E x) ∩ E)) ≤
            ENNReal.ofReal (P * exteriorDepth E x) *
              eLpNorm (fun y => vecEuclideanNorm (v.grad y)) (ENNReal.ofReal s)
                (volumeOn (euclideanBall x (3 * A * exteriorDepth E x) ∩ E))) →
        ∀ u : W1pFunction (V ∩ E) (ENNReal.ofReal p),
          ∃ w : W1pFunction U (ENNReal.ofReal p),
            w.toFun = exteriorFill E η u.toFun ∧
            EqOn w.toFun u.toFun (U ∩ E) ∧ EqOn w.grad u.grad (U ∩ E) ∧
            EqOn w.grad (classicalGradient (exteriorFill E η u.toFun)) (U \ closure E) ∧
            eLpNorm w.toFun (ENNReal.ofReal p) (volumeOn U) ≤
              C * eLpNorm u.toFun (ENNReal.ofReal p) (volumeOn (V ∩ E)) ∧
            eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) (volumeOn U) ≤
              C * eLpNorm (fun x => vecEuclideanNorm (u.grad x))
                (ENNReal.ofReal p) (volumeOn (V ∩ E)) := by
  classical
  let d := n + 1
  let q := ENNReal.ofReal p
  have hp₁ : 1 ≤ p := hs.trans hp.le
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp₁
  have : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨Cg, hCg, hg⟩ := exists_eLpNorm_exteriorFill_gradient_obstacle_le d K hθ hs hp hA hP
  obtain ⟨_, _, hsmooth⟩ := exists_w1p_exteriorFill_of_contDiff d K hθ hs hp hA hP
  let Cv := ENNReal.ofReal ((6 : ℝ) ^ d / θ) *
    ENNReal.ofReal (2 * (((3 : ℝ) ^ d * p / (p - 1)) ^ (1 / p)))
  have hCv : Cv < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let C := 1 + max Cv Cg
  have hC : C < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, max_lt_iff.mpr ⟨hCv, hCg⟩⟩
  refine ⟨C, hC, ?_⟩
  intro E U V η hne hE hU hV hUV hfront hbounded hin hlip hη hbounds hone hzero hdens hobs hPoinc u
  let W := V ∩ E
  let O := U \ closure E
  let S := U ∩ E
  have hO : IsOpen O := hU.sdiff isClosed_closure
  have hS : IsOpen S := hU.inter hE
  have hW : IsOpen W := hV.inter hE
  have hSU : S ⊆ U := inter_subset_left
  have hOU : O ⊆ U := sdiff_subset
  have hSW : S ⊆ W := inter_subset_inter_left _ hUV
  have hSO : Disjoint S O := disjoint_left.mpr fun _ hx hy => hy.2 (subset_closure hx.2)
  have hnull : volume (U \ (S ∪ O)) = 0 := by
    apply measure_mono_null _ hfront
    intro x hx
    have hc : x ∈ closure E := by
      by_contra h
      exact hx.2 (Or.inr ⟨hx.1, h⟩)
    rw [hE.frontier_eq]
    exact ⟨hc, fun h => hx.2 (Or.inl ⟨hx.1, h⟩)⟩
  have hA₀ : 0 < A := by linarith
  have hsub (x : Vec d) (hx : x ∈ O) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 3 * A) :
      euclideanBall x (b * exteriorDepth E x) ⊆ V := by
    have ht := exteriorDepth_pos hne hx.2
    apply (euclideanBall_subset_of_center_norm_add_le (by positivity : 0 < b * exteriorDepth E x)
      (by positivity : 0 < 3 * A * exteriorDepth E x) ?_).trans (hobs x hx)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
    exact mul_le_mul_of_nonneg_right hb' ht.le
  have hsub₃ (x : Vec d) (hx : x ∈ O) :
      euclideanBall x (3 * exteriorDepth E x) ⊆ V := hsub x hx (by norm_num) (by linarith)
  have hsub₄ (x : Vec d) (hx : x ∈ O) :
      euclideanBall x (4 * exteriorDepth E x) ⊆ V := hsub x hx (by norm_num) (by linarith)
  have hint (v : W1pFunction W q) (x : Vec d) (hx : x ∈ O) {b : ℝ} (hb : 0 < b)
      (hsub' : euclideanBall x (b * exteriorDepth E x) ⊆ V) :
      IntegrableOn v.toFun (euclideanBall x (b * exteriorDepth E x) ∩ E) := by
    have ht := exteriorDepth_pos hne hx.2
    exact integrableOn_ball_inter_of_memLp hq v.memLp (by positivity)
      (inter_subset_inter_left _ hsub')
  let F (v : W1pFunction W q) := exteriorFill E η v.toFun
  let G (v : W1pFunction W q) (x : Vec d) :=
    if x ∈ O then classicalGradient (F v) x else v.grad x
  have hG_S (v : W1pFunction W q) : EqOn (G v) v.grad S :=
    fun _ hx => ite_eq_right (fun ho => disjoint_left.mp hSO hx ho)
  have hG_O (v : W1pFunction W q) : EqOn (G v) (classicalGradient (F v)) O :=
    fun _ hx => ite_eq_left hx
  have hFbound (v : W1pFunction W q) :
      eLpNorm (F v) q (volumeOn U) ≤ C * eLpNorm v.toFun q (volumeOn W) := by
    refine (eLpNorm_le_add_of_cover hq hS.measurableSet hO.measurableSet hSU hOU hSO hnull).trans ?_
    have h1 : eLpNorm (F v) q (volumeOn S) ≤ eLpNorm v.toFun q (volumeOn W) := by
      rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hS.measurableSet
        (fun _ hx => exteriorFill_eq hx.2))]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hSW le_rfl)
    have h2 := eLpNorm_exteriorFill_obstacle_le_of_memLp hne hE.measurableSet hU.measurableSet
      hV.measurableSet hη.continuous hbounds hone hzero hθ hdens hsub₃ (hs.trans_lt hp) v.memLp
    change eLpNorm (F v) q (volumeOn O) ≤ Cv * eLpNorm v.toFun q (volumeOn W) at h2
    apply (add_le_add h1 (h2.trans (mul_le_mul_left (le_max_left Cv Cg) _))).trans_eq
    simp only [C, add_mul, one_mul]
  have hGbound (v : W1pFunction W q) :
      eLpNorm (fun x => vecEuclideanNorm (G v x)) q (volumeOn U) ≤
        C * eLpNorm (fun x => vecEuclideanNorm (v.grad x)) q (volumeOn W) := by
    refine (eLpNorm_le_add_of_cover hq hS.measurableSet hO.measurableSet hSU hOU hSO hnull).trans ?_
    have h1 : eLpNorm (fun x => vecEuclideanNorm (G v x)) q (volumeOn S) ≤
        eLpNorm (fun x => vecEuclideanNorm (v.grad x)) q (volumeOn W) := by
      rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hS.measurableSet
        (fun _ hx => congrArg vecEuclideanNorm (hG_S v hx)))]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hSW le_rfl)
    have h2 := hg hne hE.measurableSet hU.measurableSet hV.measurableSet hlip hη hbounds hone hzero
      hdens hobs hq v.memLp v.gradMemLp.memLp_vecEuclideanNorm (hPoinc v)
    change eLpNorm (fun x => vecEuclideanNorm (classicalGradient (F v) x)) q (volumeOn O) ≤
      Cg * eLpNorm (fun x => vecEuclideanNorm (v.grad x)) q (volumeOn W) at h2
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hO.measurableSet
      (fun _ hx => congrArg vecEuclideanNorm (hG_O v hx)))]
    apply (add_le_add h1 (h2.trans (mul_le_mul_left (le_max_right Cv Cg) _))).trans_eq
    simp only [C, add_mul, one_mul]
  have hFm (v : W1pFunction W q) : MemLp (F v) q (volumeOn U) :=
    memLp_iff.mpr ((hFbound v).trans_lt (ENNReal.mul_lt_top hC v.memLp.eLpNorm_lt_top))
  have hGm (v : W1pFunction W q) : GradMemLpOn U q (G v) := by
    intro i
    have hnorm : MemLp (fun x => vecEuclideanNorm (G v x)) q (volumeOn U) :=
      memLp_iff.mpr ((hGbound v).trans_lt
        (ENNReal.mul_lt_top hC v.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_lt_top))
    apply memLp_iff.mpr
    refine (eLpNorm_le_add_of_cover hq hS.measurableSet hO.measurableSet hSU hOU hSO hnull).trans_lt ?_
    have ha : MemLp (fun x => G v x i) q (volumeOn S) :=
      ((v.gradMemLp i).mono_measure (Measure.restrict_mono hSW le_rfl)).ae_eq
        (ae_restrict_of_forall_mem hS.measurableSet (fun _ hx => congrArg (· i) (hG_S v hx).symm))
    have hb : MemLp (fun x => G v x i) q (volumeOn O) := by
      have hnormO : MemLp (fun x => vecEuclideanNorm (G v x)) q (volumeOn O) :=
        hnorm.mono_measure (Measure.restrict_mono hOU le_rfl)
      apply hnormO.mono
      · exact (measurable_fderiv_apply_const ℝ (F v) (basisVec i)).aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem hO.measurableSet
            (fun _ hx => congrArg (· i) (hG_O v hx).symm))
      · exact Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
          exact abs_apply_le_vecEuclideanNorm (G v x) i
    exact ENNReal.add_lt_top.mpr ⟨ha.eLpNorm_lt_top, hb.eLpNorm_lt_top⟩
  have hFlin (v w : W1pFunction W q) : EqOn (F (v - w)) (F v - F w) U :=
    exteriorFill_sub_on hne hη.continuous hbounds hzero
      (fun x hx => hint v x hx (by norm_num) (hsub₃ x hx))
      (fun x hx => hint w x hx (by norm_num) (hsub₃ x hx))
  have hdep : ∀ᵐ x ∂(volume : Measure (Vec d)), DifferentiableAt ℝ (exteriorDepth E) x :=
    (lipschitzWith_exteriorDepth hne).ae_differentiableAt
  have hGlin (v w : W1pFunction W q) :
      G (v - w) =ᵐ[volumeOn U] G v - G w := by
    filter_upwards [ae_restrict_of_ae hdep, ae_restrict_mem hU.measurableSet] with x hd hx
    by_cases hxo : x ∈ O
    · have hdF (z : W1pFunction W q) : DifferentiableAt ℝ (F z) x :=
        (norm_fderiv_exteriorFill_le 0 hne hE.measurableSet hxo.2 hlip hη hbounds hone
          hzero hθ hdens hd (hint z x hxo (by norm_num) (hsub₄ x hxo))).1
      have he : F (v - w) =ᶠ[𝓝 x] F v - F w :=
        (hFlin v w).eventuallyEq_of_mem (hU.mem_nhds hx)
      rw [Pi.sub_apply, hG_O _ hxo, hG_O _ hxo, hG_O _ hxo]
      funext i
      simp only [classicalGradient_apply, he.fderiv_eq, fderiv_sub (hdF v) (hdF w),
        sub_apply, Pi.sub_apply]
    · simp only [G, ite_eq_right hxo, Pi.sub_apply, W1pFunction.sub_grad]
  have hε (k : ℕ) : 0 < ((k : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  choose φ hφ hφc herr using fun k : ℕ =>
    exists_compact_smooth_approx_of_local_inward_directions hW hbounded hin hp₁ u (hε k)
  let v (k : ℕ) := W1pFunction.ofContDiff hW ((hφ k).of_le (by simp)) (hφc k) q
  have hchoice (k : ℕ) := hsmooth hne hE hU hV hUV hfront hlip hη hbounds hone hzero hdens hobs
    ((hφ k).of_le (by simp)) (hφc k) (hPoinc (v k))
  choose w hw using hchoice
  have hvgrad (k : ℕ) : (v k).grad = classicalGradient (φ k) := rfl
  have hwgrad (k : ℕ) : (w k).grad =ᵐ[volumeOn U] G (v k) := by
    have hcover : ∀ᵐ x ∂volumeOn U, x ∈ S ∪ O := by
      rw [ae_iff]
      change (volume.restrict U) (S ∪ O)ᶜ = 0
      rw [Measure.restrict_apply (hS.measurableSet.union hO.measurableSet).compl]
      simpa only [sdiff_eq, inter_comm] using hnull
    filter_upwards [hcover] with x hx
    rcases hx with hx | hx
    · rw [hG_S _ hx, hvgrad]
      exact (hw k).2.2.1 hx
    · rw [hG_O _ hx]
      exact (hw k).2.2.2.1 hx
  have hvalue : Tendsto (fun k => eLpNorm ((w k).toFun - F u) q (volumeOn U)) atTop (𝓝 0) := by
    apply tendsto_zero_of_inv_nat_bound hC
    intro k
    have hlin := ae_restrict_of_forall_mem (μ := (volume : Measure (Vec d))) hU.measurableSet (fun _ hx => (hFlin (v k) u hx).symm)
    rw [eLpNorm_congr_ae (((hw k).1.sub (EventuallyEq.refl _ _)).trans hlin)]
    refine (hFbound (v k - u)).trans (mul_le_mul_right ?_ C)
    exact le_self_add.trans (herr k).le
  have hgradient (i : Fin d) :
      Tendsto (fun k => eLpNorm (fun x => (w k).grad x i - G u x i) q (volumeOn U)) atTop (𝓝 0) := by
    apply tendsto_zero_of_inv_nat_bound hC
    intro k
    have hlin := ((hwgrad k).sub (EventuallyEq.refl _ _)).trans (hGlin (v k) u).symm
    have he : (fun x => (w k).grad x i - G u x i) =ᵐ[volumeOn U]
        fun x => G (v k - u) x i := hlin.mono fun _ hx => congrArg (· i) hx
    rw [eLpNorm_congr_ae he]
    have hcoord : eLpNorm (fun x => G (v k - u) x i) q (volumeOn U) ≤
        eLpNorm (fun x => vecEuclideanNorm (G (v k - u) x)) q (volumeOn U) := by
      apply eLpNorm_mono_real ((hGm (v k - u) i).aestronglyMeasurable)
      intro x
      rw [Real.norm_eq_abs]
      exact abs_apply_le_vecEuclideanNorm (G (v k - u) x) i
    refine hcoord.trans ?_
    refine (hGbound (v k - u)).trans (mul_le_mul_right ?_ C)
    exact le_add_self.trans (herr k).le
  have hweak := HasWeakGradientOn.of_tendsto_eLpNorm (hFm u) (hGm u)
    (fun k => (w k).memLp) (fun k => (w k).gradMemLp) (fun k => (w k).hasWeakGradient)
    hvalue hgradient
  exact ⟨⟨F u, G u, hFm u, hGm u, hweak⟩, rfl, fun _ hx => exteriorFill_eq hx.2,
    hG_S u, hG_O u, hFbound u, hGbound u⟩

end IsotropicDrift.Foundations.Extension
