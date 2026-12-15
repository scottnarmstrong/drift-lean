/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Locality

/-!
# Weak gradients and translations (`p.records`(v), Section 13)

The translate of a weak gradient is the weak gradient of the translate, and two locally integrable
weak gradients of one function on `ℝ^d` agree almost everywhere.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The weak gradient of the translate is the translate of the weak gradient. -/
theorem hasWeakGradientOn_shiftField {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (h : HasWeakGradientOn Set.univ f Df) (z : Fin d → ℤ) :
    HasWeakGradientOn Set.univ (shiftField z f) (shiftField z Df) := by
  intro i φ hφ hc _
  let v : Vec d := latticePoint z
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ (x + -v)) :=
    hφ.comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport (fun x => φ (x + -v)) :=
    hc.comp_homeomorph (Homeomorph.addRight (-v))
  have h1 := h i (fun x => φ (x + -v)) hψ hψc (subset_univ _)
  have hder : ∀ x, fderiv ℝ (fun x => φ (x + -v)) x = fderiv ℝ φ (x + -v) := fun x =>
    fderiv_comp_add_right (-v)
  simp only [hder, Measure.restrict_univ] at h1
  have e1 : ∫ x, shiftField z f x * (fderiv ℝ φ x) (basisVec i) =
      ∫ x, f x * (fderiv ℝ φ (x + -v)) (basisVec i) := by
    rw [← integral_add_right_eq_self (fun x => f x * (fderiv ℝ φ (x + -v)) (basisVec i)) v]
    simp [shiftField, v]
  have e2 : ∫ x, shiftField z Df x i * φ x = ∫ x, Df x i * φ (x + -v) := by
    rw [← integral_add_right_eq_self (fun x => Df x i * φ (x + -v)) v]
    simp [shiftField, v]
  simp only [Measure.restrict_univ]
  rw [e1, e2]
  exact h1

/-- Two locally integrable weak gradients of one function on `ℝ^d` agree a.e. -/
theorem hasWeakGradient_ae_unique_loc {u : Vec d → ℝ} {D D' : Vec d → Vec d}
    (hD : ∀ i, LocallyIntegrable (fun x => D x i) volume)
    (hD' : ∀ i, LocallyIntegrable (fun x => D' x i) volume)
    (h : HasWeakGradientOn Set.univ u D) (h' : HasWeakGradientOn Set.univ u D') :
    ∀ᵐ x ∂(volume : Measure (Vec d)), D x = D' x := by
  have hi : ∀ i, ∀ᵐ x ∂(volume : Measure (Vec d)), D x i = D' x i := by
    intro i
    refine ae_eq_of_integral_contDiff_smul_eq (hD i) (hD' i) fun g hg hgc => ?_
    have e1 := h i g hg hgc (subset_univ _)
    have e2 := h' i g hg hgc (subset_univ _)
    rw [Measure.restrict_univ] at e1 e2
    simp only [smul_eq_mul]
    have : ∫ x, D x i * g x = ∫ x, D' x i * g x := by linarith only [e1, e2]
    simpa only [mul_comm] using this
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

/-- A function in `L^{p}` of every bounded set, `1 ≤ p`, is locally integrable. -/
theorem locallyIntegrable_of_memLp_bounded {f : Vec d → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hf : ∀ K : Set (Vec d), Bornology.IsBounded K → MemLp f q (volume.restrict K)) :
    LocallyIntegrable f volume := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  have hm := hf (Metric.ball x 1) Metric.isBounded_ball
  have : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  exact hm.integrable hq

/-- Translation preserves membership in `L^q` of every bounded set. -/
theorem memLp_shiftField_bounded {f : Vec d → ℝ} {q : ℝ≥0∞} (z : Fin d → ℤ)
    (hf : ∀ K : Set (Vec d), Bornology.IsBounded K → MemLp f q (volume.restrict K)) :
    ∀ K : Set (Vec d), Bornology.IsBounded K → MemLp (shiftField z f) q (volume.restrict K) := by
  intro K hK
  let e := Homeomorph.addRight (latticePoint z)
  have hbd : Bornology.IsBounded (e '' K) := by
    have := hK.add (Bornology.isBounded_singleton (x := latticePoint z))
    simpa [e, Set.image_add_right, Set.add_singleton] using this
  have hmp := (measurePreserving_add_right volume (latticePoint z)).restrict_image_emb
    e.measurableEmbedding K
  exact (hf (e '' K) hbd).comp_measurePreserving hmp

end IsotropicDrift.Construction

end
