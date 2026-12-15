/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Lebesgue differentiation where the radius cutoff vanishes -/

public section

namespace IsotropicDrift.GoodLambda

open PDE MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private theorem average_hilbertBall {g : Vec d → ℝ} (x : Vec d) {t : ℝ} (ht : 0 < t) :
    (⨍ z in ball (Internal.toHilbert x) t, g (Internal.toHilbert.symm z) ∂volume) =
      ⨍ z in eBall x t, g z ∂volume := by
  let e : Vec d ≃L[ℝ] HilbertVec d := Internal.toHilbert
  let B := ball (e x) t
  have hB : e ⁻¹' B = eBall x t :=
    (Internal.preimage_ball_toHilbert x ht).trans (eBall_eq_roundBall x ht).symm
  have hvol : volume B = volume (eBall x t) := by
    rw [← hB]
    exact (Internal.measurePreserving_toHilbert.measure_preimage measurableSet_ball.nullMeasurableSet).symm
  have hint : (∫ z in B, g (e.symm z) ∂volume) = ∫ z in eBall x t, g z ∂volume := by
    have h := Internal.measurePreserving_toHilbert.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding (g ∘ e.symm) B
    change (∫ z in e ⁻¹' B, (g ∘ e.symm) (e z) ∂volume) =
      ∫ z in B, (g ∘ e.symm) z ∂volume at h
    rw [hB] at h
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h.symm
  change (⨍ z in B, g (e.symm z) ∂volume) = _
  simp only [average_eq, measureReal_def, Measure.restrict_apply_univ, hvol, hint]

private theorem closedBall_average_eq_open [Nontrivial (HilbertVec d)]
    (g : HilbertVec d → ℝ) (x : HilbertVec d) (t : ℝ) :
    (⨍ z in closedBall x t, g z ∂volume) = ⨍ z in ball x t, g z ∂volume := by
  have h := ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball volume x t).le
    measurableSet_ball.nullMeasurableSet (isCompact_closedBall x t).measure_ne_top
  rw [Measure.restrict_congr_set h]

/-- Lebesgue differentiation at points where the cutoff is zero,
Section 8. -/
theorem ae_energy_le_truncatedBallMaximal_of_cutoff_zero (hd : 3 ≤ d)
    (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    (hf : Integrable (fun x => vecNormSq (f x)) volume) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), l x = 0 →
      ENNReal.ofReal (vecNormSq (f x)) ≤ truncatedBallMaximal f l x := by
  let e : Vec d ≃L[ℝ] HilbertVec d := Internal.toHilbert
  let g : Vec d → ℝ := fun x => vecNormSq (f x)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (HilbertVec d) := e.symm.toEquiv.nontrivial
  have hg : Integrable (g ∘ e.symm) volume :=
    Internal.measurePreserving_toHilbert_symm.integrable_comp_of_integrable hf
  have hAE := IsUnifLocDoublingMeasure.ae_tendsto_average (volume : Measure (HilbertVec d)) hg.locallyIntegrable 1
  filter_upwards [Internal.measurePreserving_toHilbert.quasiMeasurePreserving.tendsto_ae.eventually hAE]
    with x hx hx0
  have hlim := hx (fun _ : ℝ => e x) id (tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0)) (by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    exact mem_closedBall_self (by simpa only [one_mul, id_eq] using ht.le))
  have hlim' : Tendsto (fun t => ENNReal.ofReal
      (⨍ z in closedBall (e x) t, g (e.symm z) ∂volume)) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (g x))) := by
    have he : Internal.toHilbert x = e x := rfl
    simpa only [Function.comp_def, id_eq, he, ContinuousLinearEquiv.symm_apply_apply] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  apply le_of_tendsto hlim'
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have ht' : 0 < t := ht
  have hlt : (l x : ℝ) < t := by simpa only [hx0, NNReal.coe_zero] using ht'
  rw [closedBall_average_eq_open, average_hilbertBall x ht',
    ofReal_setAverage hf.integrableOn (ae_of_all _ fun z => vecNormSq_nonneg (f z)),
    ENNReal.div_eq_inv_mul]
  exact ballEnergy_le_truncatedBallMaximal f l hlt

end IsotropicDrift.GoodLambda
