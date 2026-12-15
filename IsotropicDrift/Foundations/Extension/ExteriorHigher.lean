/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorApprox
public import PDEFoundation.Sobolev.H1.GradientLpUpgrade

/-!
# Exterior fills with higher gradient integrability

Section 4 of an earlier version. The averaging formula defines an H¹
extension of H¹ data. Its gradient bound at a higher exponent uses
only the corresponding higher gradient norm of the input.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Extension

/-- The exterior fill preserves H¹ and obeys the local higher-gradient
estimate in (E.7). It belongs to W¹ᵖ on each interior ball. -/
theorem exists_h1_exteriorFill_with_higher_gradient (n : ℕ) (K : ℝ≥0)
    {θ s p A P : ℝ} (hθ : 0 < θ) (hs : 1 ≤ s) (hs₂ : s < 2) (hp : 2 ≤ p)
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
        (∀ v : W1pFunction (V ∩ E) 2, ∀ x ∈ U \ closure E, ∃ a : ℝ,
          eLpNorm (fun y => v.toFun y - a) (ENNReal.ofReal s)
              (volumeOn (euclideanBall x (3 * exteriorDepth E x) ∩ E)) ≤
            ENNReal.ofReal (P * exteriorDepth E x) *
              eLpNorm (fun y => vecEuclideanNorm (v.grad y)) (ENNReal.ofReal s)
                (volumeOn (euclideanBall x (3 * A * exteriorDepth E x) ∩ E))) →
        ∀ u : H1Function (V ∩ E),
          GradMemLpOn (V ∩ E) (ENNReal.ofReal p) u.grad →
          ∃ w : H1Function U,
            w.toFun = exteriorFill E η u.toFun ∧
            EqOn w.toFun u.toFun (U ∩ E) ∧ EqOn w.grad u.grad (U ∩ E) ∧
            eLpNorm w.toFun 2 (volumeOn U) ≤
              C * eLpNorm u.toFun 2 (volumeOn (V ∩ E)) ∧
            eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) (volumeOn U) ≤
              C * eLpNorm (fun x => vecEuclideanNorm (u.grad x))
                (ENNReal.ofReal p) (volumeOn (V ∩ E)) ∧
            ∀ (x : Vec (n + 1)) {r : ℝ}, 0 < r → euclideanBall x r ⊆ U →
              ∃ v : W1pFunction (euclideanBall x r) (ENNReal.ofReal p),
                v.toFun = w.toFun ∧ v.grad = w.grad := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by linarith)
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  obtain ⟨Cv, hCv, hv⟩ := exists_w1p_exteriorFill n K hθ hs hs₂ hA hP
  obtain ⟨Cg, hCg, hg⟩ :=
    exists_eLpNorm_exteriorFill_gradient_obstacle_le (n + 1) K hθ hs (hs₂.trans_le hp) hA hP
  rw [htwo] at hv
  let C := max Cv (1 + Cg)
  refine ⟨C, max_lt_iff.mpr ⟨hCv, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCg⟩⟩, ?_⟩
  intro E U V η hne hE hU hV hUV hfront hbnd hin hlip hη hbounds hone hzero hdens hobs hosc u hu
  obtain ⟨w₂, hF, hval, hgrad, hclass, hvalue, _⟩ :=
    hv hne hE hU hV hUV hfront hbnd hin hlip hη hbounds hone hzero hdens hobs hosc u.toW1pFunction
  let w := w₂.toH1Function
  let S := U ∩ E
  let O := U \ closure E
  have hS : MeasurableSet S := (hU.inter hE).measurableSet
  have hO : MeasurableSet O := (hU.sdiff isClosed_closure).measurableSet
  have hdis : Disjoint S O := disjoint_left.mpr fun _ hx hy => hy.2 (subset_closure hx.2)
  have hnull : volume (U \ (S ∪ O)) = 0 := by
    apply measure_mono_null _ hfront
    intro x hx
    rw [hE.frontier_eq]
    exact ⟨by_contra fun h => hx.2 (Or.inr ⟨hx.1, h⟩), fun h => hx.2 (Or.inl ⟨hx.1, h⟩)⟩
  have hμ : volumeOn S ≤ volumeOn (V ∩ E) :=
    Measure.restrict_mono (inter_subset_inter_left _ hUV) le_rfl
  have hN : MemLp (fun x => vecEuclideanNorm (u.grad x)) q (volumeOn (V ∩ E)) :=
    hu.memLp_vecEuclideanNorm
  have hOg := hg hne hE.measurableSet hU.measurableSet hV.measurableSet hlip hη hbounds hone hzero
    hdens hobs (by norm_num : (1 : ℝ≥0∞) ≤ 2) u.memL2 hN (hosc u.toW1pFunction)
  have hbound : eLpNorm (fun x => vecEuclideanNorm (w.grad x)) q (volumeOn U) ≤
      (1 + Cg) * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) q (volumeOn (V ∩ E)) := by
    refine (eLpNorm_le_add_of_cover hq hS hO inter_subset_left sdiff_subset hdis hnull).trans ?_
    change eLpNorm (fun x => vecEuclideanNorm (w₂.grad x)) q (volumeOn S) +
      eLpNorm (fun x => vecEuclideanNorm (w₂.grad x)) q (volumeOn O) ≤ _
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hS (fun _ hx => congrArg vecEuclideanNorm (hgrad hx))),
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hO (fun _ hx => congrArg vecEuclideanNorm (hclass hx))),
      add_mul, one_mul]
    exact add_le_add (eLpNorm_mono_measure _ hμ) hOg
  have hhigh : GradMemLpOn U q w.grad := by
    intro i
    have hNorm : MemLp (fun x => vecEuclideanNorm (w.grad x)) q (volumeOn U) :=
      memLp_iff.mpr (hbound.trans_lt
        (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCg⟩) hN.eLpNorm_lt_top))
    apply hNorm.mono
    · exact (w.gradMemL2 i).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact abs_apply_le_vecEuclideanNorm (w.grad x) i
  refine ⟨w, hF, hval, hgrad, hvalue.trans (mul_le_mul_left (le_max_left _ _) _),
    hbound.trans (mul_le_mul_left (le_max_right _ _) _), ?_⟩
  intro x r hr hsub
  let v := w.restrict (isOpen_euclideanBall x r) hsub
  have hgradB : GradMemLpOn (euclideanBall x r) q v.grad := fun i =>
    (hhigh i).mono_measure (Measure.restrict_mono hsub le_rfl)
  exact ⟨v.toW1pOfGradMemLp (Nat.succ_pos _) (isOpenBoundedConvexDomain_euclideanBall x hr)
    (volume_euclideanBall_pos x hr) p hp hgradB, rfl, rfl⟩

end IsotropicDrift.Foundations.Extension
