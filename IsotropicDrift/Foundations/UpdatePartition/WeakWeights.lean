/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Proofs.Holes.ScaleBounds
import Mathlib.Analysis.Calculus.FDeriv.Congr
import PDEFoundation.Sobolev.WeakDerivative

/-!
# Weak-gradient representatives of the update partition

The estimates and support properties of Section 11
transfer to arbitrary weak-gradient representatives for use in the paper.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- Every update weight in Section 11 is nonnegative. -/
theorem etaPart_nonneg (st : State d) (s : ℝ) (z : Fin d → ℤ) (x : Vec d) :
    0 ≤ etaPart st s z x := by
  have h (w : Fin d → ℤ) : 0 ≤ varpiRamp st s w x := le_max_left _ _
  exact div_nonneg (h z) (finsum_nonneg h)

private theorem fderiv_etaPart_eq_zero_off_tsupport
    (st : State d) (s : ℝ) (z : Fin d → ℤ) {x : Vec d}
    (hx : x ∉ tsupport (etaPart st s z)) :
    fderiv ℝ (etaPart st s z) x = 0 := by
  have h : etaPart st s z =ᶠ[𝓝 x] fun _ => 0 :=
    ((isClosed_tsupport (f := etaPart st s z)).isOpen_compl.eventually_mem hx).mono
      fun _ hy => image_eq_zero_of_notMem_tsupport hy
  rw [h.fderiv_eq]
  change fderiv ℝ (Function.const (Vec d) (0 : ℝ)) x = 0
  rw [fderiv_const]
  rfl

private theorem fderiv_etaPart_eq_zero_on_collapsed_ball
    (st : State d) (s : ℝ) (z : Fin d → ℤ) {β : Label d} (hβ : β ∈ st.labels)
    {x : Vec d} (hx : x ∈ eBall β.center (4 * (cRad d * β.radius))) :
    fderiv ℝ (etaPart st s z) x = 0 := by
  let B := eBall β.center (4 * (cRad d * β.radius))
  have hB : IsOpen B :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have h : etaPart st s z =ᶠ[𝓝 x] fun _ => etaPart st s z x :=
    (hB.eventually_mem hx).mono fun _ hy =>
      etaPart_eq_on_collapsedBall st s z hβ
        (show _ ∈ closedEBall β.center (4 * (cRad d * β.radius)) from le_of_lt (show
          vecEuclideanNorm (_ - β.center) < 4 * (cRad d * β.radius) from hy))
        (show x ∈ closedEBall β.center (4 * (cRad d * β.radius)) from le_of_lt (show
          vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius) from hx))
  rw [h.fderiv_eq]
  change fderiv ℝ (Function.const (Vec d) (etaPart st s z x)) x = 0
  rw [fderiv_const]
  rfl

/-- The weak form of the value and gradient estimates of Section 11. -/
theorem etaPart_weak_gradient_bounds (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun _ _ T =>
      ∀ (n : ℕ) (st : State d) (s : ℝ), IsAdmissibleHierarchy T n st.labels →
      T.r n ≤ s / 1000 → (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ T.r n) →
      ∀ D : (Fin d → ℤ) → Vec d → Vec d,
      (∀ z, VecMemLp ⊤ univ (D z) ∧ HasWeakGradientOn univ (etaPart st s z) (D z)) →
      ∀ᵐ x ∂volume,
        (∀ z, etaPart st s z x + s * vecEuclideanNorm (D z x) ≤ C / s ^ d) ∧
        (∑ᶠ z : Fin d → ℤ, (etaPart st s z x + s * vecEuclideanNorm (D z x))) ≤ C ∧
        (∀ z, x ∉ eBall (latticePoint z) (1.02 * s) → D z x = 0) ∧
        (∀ β ∈ st.labels, x ∈ eBall β.center (4 * (cRad d * β.radius)) → ∀ z, D z x = 0) := by
  obtain ⟨C, hC, hb⟩ := etaPart_value_gradient_bounds hd
  refine ⟨C, hC, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hb
    (ForHierarchyScales.and (etaPart_hasWeakGradient hd) (etaPart_tsupport_subset hd)))
  intro K α T ⟨hb, hgrad, hsupp⟩ n st s hH hs hcap D hD
  let D0 (z : Fin d → ℤ) (x : Vec d) (i : Fin d) :=
    fderiv ℝ (etaPart st s z) x (basisVec i)
  have hspos : 0 < s := by
    have hr : 0 < T.r n := by unfold ScaleParameters.r; positivity
    linarith only [hr, hs]
  have hD0 (z : Fin d → ℤ) (i : Fin d) : MemLp (fun x => D0 z x i) ⊤ volume := by
    apply memLp_top_of_bound ((measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable)
      (C / s ^ d / s)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_vecEuclideanNorm (D0 z x) i).trans (by
      apply (le_div_iff₀ hspos).mpr
      rw [mul_comm]
      exact (le_add_of_nonneg_left (etaPart_nonneg st s z x)).trans
        ((hb n st s hH hs hcap x).1 z))
  have hEq (z : Fin d → ℤ) : ∀ᵐ x ∂volume, D z x = D0 z x := by
    have hc (i : Fin d) : (fun x => D z x i) =ᵐ[volume.restrict univ] fun x => D0 z x i := by
      apply HasWeakPartialDerivOn.ae_eq isOpen_univ
      · exact locallyIntegrableOn_of_locallyIntegrable_restrict
          ((hD z).1 i |>.locallyIntegrable le_top)
      · apply locallyIntegrableOn_of_locallyIntegrable_restrict
        rw [Measure.restrict_univ]
        exact (hD0 z i).locallyIntegrable le_top
      · exact (hD z).2 i
      · exact hgrad n st s hH hs hcap z i
    have hae : ∀ᵐ x ∂volume, ∀ i, D z x i = D0 z x i := by
      rw [ae_all_iff]
      intro i
      have h := hc i
      rw [Measure.restrict_univ] at h
      exact h
    exact hae.mono (fun _ hx => funext hx)
  have hAll : ∀ᵐ x ∂volume, ∀ z, D z x = D0 z x := ae_all_iff.mpr hEq
  filter_upwards [hAll] with x hx
  refine ⟨fun z => ?_, ?_, fun z hz => ?_, fun β hβ hxb z => ?_⟩
  · rw [hx z]
    exact (hb n st s hH hs hcap x).1 z
  · simp only [hx]
    exact (hb n st s hH hs hcap x).2
  · rw [hx z]
    funext i
    change fderiv ℝ (etaPart st s z) x (basisVec i) = 0
    rw [fderiv_etaPart_eq_zero_off_tsupport st s z
      (fun h => hz (hsupp n st s hH hs hcap z h)), zero_apply]
  · rw [hx z]
    funext i
    change fderiv ℝ (etaPart st s z) x (basisVec i) = 0
    rw [fderiv_etaPart_eq_zero_on_collapsed_ball st s z hβ hxb, zero_apply]

end IsotropicDrift.Construction

end
