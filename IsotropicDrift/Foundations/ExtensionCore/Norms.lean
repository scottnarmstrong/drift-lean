/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Kernel
public import IsotropicDrift.Foundations.ExtensionCore.Oscillation
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.Extension.ExteriorSobolev

/-!
# Value and piecewise gradient estimates

In Section 8, the maximal estimates control the value
and the gradient assembled from the exterior and the open obstacle.
The two observation patches can be the whole space, or the target
ball and its enlargement.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem interior_eq_compl_closure (K : Set (Vec d)) :
    interior K = (closure Kᶜ)ᶜ := by rw [closure_compl, compl_compl]

private theorem null_sdiff_exterior_union_interior {K U : Set (Vec d)} (hK : IsClosed K)
    (hwall : volume (frontier K) = 0) :
    volume (U \ ((U ∩ Kᶜ) ∪ (U ∩ interior K))) = 0 := by
  apply measure_mono_null _ hwall
  intro x hx
  rw [frontier, hK.closure_eq]
  exact ⟨by_contra fun hn => hx.2 (Or.inl ⟨hx.1, hn⟩),
    fun hi => hx.2 (Or.inr ⟨hx.1, hi⟩)⟩

/-- The gradient from each of the two regions in Section 8. The value
on the null boundary is taken from the exterior representative. -/
@[expose] noncomputable def piecewiseGradient (Bs : Set (Label d)) (u : Vec d → ℝ)
    (g : Vec d → Vec d) (x : Vec d) : Vec d := by
  classical
  exact if x ∈ interior (obstacleSet Bs) then classicalGradient (extend Bs u) x else g x

/-- The two unnormalized norm estimates of Section 8 on the exterior and
the interior of the obstacle. This lemma also allows different value and
gradient exponents, as needed for the (H^1) case at Section 8. -/
theorem extend_piecewise_norms (hd : 3 ≤ d) {θ P p q : ℝ}
    (hθ : 0 < θ) (hP : 0 ≤ P) (hp : 3 / 2 < p) (hq : 3 / 2 < q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {Bs : Set (Label d)} {U V : Set (Vec d)}, IsOpen U → IsOpen V →
        U ⊆ V →
        (obstacleSet Bs)ᶜ.Nonempty →
        volume (frontier (obstacleSet Bs)) = 0 →
        (∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
          (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
        (∀ (z : Vec d) (r : ℝ), 0 < r →
          ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
            (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
              (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
                ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad) →
        (∀ x ∈ U ∩ interior (obstacleSet Bs),
          euclideanBall x (3 * cZero d * exteriorDepth (obstacleSet Bs)ᶜ x) ⊆ V) →
        ∀ u : W1pFunction (V ∩ (obstacleSet Bs)ᶜ) (ENNReal.ofReal p),
          GradMemLpOn (V ∩ (obstacleSet Bs)ᶜ) (ENNReal.ofReal q) u.grad →
          let Tu := extend Bs u
          let DT := piecewiseGradient Bs u u.grad
          MemLp Tu (ENNReal.ofReal p) (volumeOn U) ∧ GradMemLpOn U (ENNReal.ofReal q) DT ∧
          eLpNorm Tu (ENNReal.ofReal p) (volumeOn U) ≤
            C * eLpNorm u (ENNReal.ofReal p) (volumeOn (V ∩ (obstacleSet Bs)ᶜ)) ∧
          vecLpNorm (ENNReal.ofReal q) U DT ≤
            C * vecLpNorm (ENNReal.ofReal q) (V ∩ (obstacleSet Bs)ᶜ) u.grad := by
  classical
  obtain ⟨hsm, ⟨L, hL⟩, hb, hone, _⟩ := cutoff_properties d
  have hs : 1 ≤ (3 / 2 : ℝ) := by norm_num
  have hp' : 1 < p := hs.trans_lt hp
  have hq' : 1 < q := hs.trans_lt hq
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp'.le
  have hq₁ : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq'.le
  have hA := four_thirds_le_cZero hd
  obtain ⟨Cg, hCg, hg⟩ := exists_eLpNorm_exteriorFill_gradient_obstacle_le d L hθ hs hq hA
    (show 0 ≤ 6 * P by positivity)
  let Cv := ENNReal.ofReal ((6 : ℝ) ^ d / θ) *
    ENNReal.ofReal (2 * (((3 : ℝ) ^ d * p / (p - 1)) ^ (1 / p)))
  have hCv : Cv < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let C := 1 + max Cv Cg
  have hC : C < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, max_lt_iff.mpr ⟨hCv, hCg⟩⟩
  refine ⟨C, hC, ?_⟩
  intro Bs U V hU hV hUV hne hwall hdens hclear hobs u huq
  let K := obstacleSet Bs
  let E := Kᶜ
  let S := U ∩ E
  let O := U ∩ interior K
  let F := extend Bs u
  let G := piecewiseGradient Bs u u.grad
  have hK : IsClosed K := isClosed_closure
  have hE := hK.isOpen_compl
  have hS := hU.inter hE
  have hO : IsOpen O := hU.inter isOpen_interior
  have hOU : O ⊆ U := inter_subset_left
  have hSU : S ⊆ U := inter_subset_left
  have hSO : Disjoint S O := disjoint_left.mpr fun _ hx hy => hx.2 (interior_subset hy.2)
  have hnull := null_sdiff_exterior_union_interior (U := U) hK hwall
  have hobs' : ∀ x ∈ U \ closure E, euclideanBall x (3 * cZero d * exteriorDepth E x) ⊆ V := by
    intro x hx
    apply hobs x ⟨hx.1, ?_⟩
    exact (interior_eq_compl_closure K).symm ▸ hx.2
  have hOeq : O = U \ closure E := by
    change U ∩ interior K = U \ closure Kᶜ
    rw [interior_eq_compl_closure]
    rfl
  have hobs₃ (x : Vec d) (hx : x ∈ U \ closure E) :
      euclideanBall x (3 * exteriorDepth E x) ⊆ V := by
    have ht := exteriorDepth_pos hne hx.2
    have hA' : 0 < cZero d := by linarith only [hA]
    refine (euclideanBall_subset_of_center_norm_add_le (mul_pos (by norm_num) ht)
      (mul_pos (mul_pos (by norm_num) hA') ht) ?_).trans (hobs' x hx)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hA] : 3 ≤ 3 * cZero d) ht.le
  have hnormO : eLpNorm F (ENNReal.ofReal p) (volumeOn O) ≤
      Cv * eLpNorm u (ENNReal.ofReal p) (volumeOn (V ∩ E)) := by
    rw [hOeq]
    exact eLpNorm_exteriorFill_obstacle_le_of_memLp hne hE.measurableSet hU.measurableSet
      hV.measurableSet hsm.continuous hb hone cutoff_eq_zero hθ
      (fun z hz => hdens z (subset_closure hz)) hobs₃ hp' u.memLp
  have hgradO : eLpNorm (fun x => vecEuclideanNorm (classicalGradient F x)) (ENNReal.ofReal q)
      (volumeOn O) ≤ Cg * vecLpNorm (ENNReal.ofReal q) (V ∩ E) u.grad := by
    rw [hOeq]
    exact hg hne hE.measurableSet hU.measurableSet hV.measurableSet hL (hsm.of_le (by simp))
      hb hone cutoff_eq_zero (fun z hz => hdens z (subset_closure hz)) hobs' hp₁ u.memLp
      huq.memLp_vecEuclideanNorm (fun x hx => clearing_oscillation hd hne hclear hp.le hx.2
        (hobs' x hx) u)
  have hμ : volumeOn S ≤ volumeOn (V ∩ E) :=
    Measure.restrict_mono (inter_subset_inter_left E hUV) le_rfl
  have hG_S : EqOn G u.grad S :=
    fun _ hx => by
      rw [show G = piecewiseGradient Bs u u.grad by rfl, piecewiseGradient,
        ite_eq_right (fun ho => hx.2 (interior_subset ho))]
  have hG_O : EqOn G (classicalGradient F) O := fun _ hx => by
    rw [show G = piecewiseGradient Bs u u.grad by rfl, piecewiseGradient, ite_eq_left hx.2]
  have hnorm : eLpNorm F (ENNReal.ofReal p) (volumeOn U) ≤
      C * eLpNorm u (ENNReal.ofReal p) (volumeOn (V ∩ E)) := by
    refine (eLpNorm_le_add_of_cover hp₁ hS.measurableSet hO.measurableSet hSU hOU hSO hnull).trans ?_
    have hSbound : eLpNorm F (ENNReal.ofReal p) (volumeOn S) ≤
        eLpNorm u (ENNReal.ofReal p) (volumeOn (V ∩ E)) := by
      rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hS.measurableSet
        (fun _ hx => extend_eq Bs u hx.2))]
      exact eLpNorm_mono_measure _ hμ
    rw [show C = 1 + max Cv Cg by rfl, add_mul, one_mul]
    exact add_le_add hSbound (hnormO.trans (mul_le_mul_left (le_max_left _ _) _))
  have hgrad : vecLpNorm (ENNReal.ofReal q) U G ≤
      C * vecLpNorm (ENNReal.ofReal q) (V ∩ E) u.grad := by
    refine (eLpNorm_le_add_of_cover hq₁ hS.measurableSet hO.measurableSet hSU hOU hSO hnull).trans ?_
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hS.measurableSet
      (fun _ hx => congrArg vecEuclideanNorm (hG_S hx))),
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hO.measurableSet
        (fun _ hx => congrArg vecEuclideanNorm (hG_O hx))),
      show C = 1 + max Cv Cg by rfl, add_mul, one_mul]
    exact add_le_add (eLpNorm_mono_measure _ hμ) (hgradO.trans (mul_le_mul_left (le_max_right _ _) _))
  have hGm : GradMemLpOn U (ENNReal.ofReal q) G := by
    have hNm : MemLp (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal q) (volumeOn U) :=
      memLp_iff.mpr (hgrad.trans_lt (ENNReal.mul_lt_top hC huq.memLp_vecEuclideanNorm.eLpNorm_lt_top))
    intro i
    refine ((eLpNorm_le_add_of_cover hq₁ hS.measurableSet hO.measurableSet hSU hOU hSO hnull).trans_lt
      (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩))
    · rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hS.measurableSet
        (fun _ hx => congrArg (· i) (hG_S hx)))]
      exact ((huq i).mono_measure hμ).eLpNorm_lt_top
    · have hNmO := hNm.mono_measure (Measure.restrict_mono hOU le_rfl)
      have hcoord : MemLp (fun x => G x i) (ENNReal.ofReal q) (volumeOn O) := by
        apply hNmO.mono
        · exact (measurable_fderiv_apply_const ℝ F (basisVec i)).aestronglyMeasurable.congr
            (ae_restrict_of_forall_mem hO.measurableSet (fun _ hx => congrArg (· i) (hG_O hx).symm))
        · exact Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
            exact abs_apply_le_vecEuclideanNorm _ i
      exact hcoord.eLpNorm_lt_top
  exact ⟨memLp_iff.mpr (hnorm.trans_lt (ENNReal.mul_lt_top hC u.memLp.eLpNorm_lt_top)),
    hGm, hnorm, hgrad⟩

end IsotropicDrift.Foundations.ExtensionCore

end
