/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineCurrent

/-!
# Pairing weighted currents with test functions

The product integral retains the source, centre and segment
parameter, so time and source integration by parts can be used separately.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The product measure for the segment parameter, then source and centre. -/
@[expose] noncomputable def segmentMeasure (d : ℕ) :
    Measure (ℝ × (Vec d × Vec d)) :=
  (volume.restrict (Ioc 0 1)).prod (volume.prod volume)

/-- A bounded test of an affine blend is integrable against the
product of integrable weights. -/
theorem integrable_segmentProduct {d : ℕ} {a : ℝ → ℝ} {f θ G : Vec d → ℝ}
    (ha : IntegrableOn a (Ioc 0 1)) (hf : Integrable f) (hθ : Integrable θ)
    (hG : Continuous G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) :
    Integrable (fun w : ℝ × (Vec d × Vec d) =>
      a w.1 * (f w.2.1 * θ w.2.2) * G (w.2.1 + w.1 • (w.2.2 - w.2.1)))
      (segmentMeasure d) := by
  have hm : Continuous (fun w : ℝ × (Vec d × Vec d) =>
      G (w.2.1 + w.1 • (w.2.2 - w.2.1))) := by fun_prop
  exact (ha.mul_prod (hf.mul_prod hθ)).mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun _ => hGB _)

private theorem integral_affineAverage_mul_eq_segmentProduct {d : ℕ} {a : ℝ → ℝ}
    {f θ G : Vec d → ℝ} (ha : Measurable a) (hai : IntegrableOn a (Ioc 0 1))
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hG : Continuous G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) :
    (∫ x, affineAverage (Ioc 0 1) a f θ x * G x) =
      ∫ w : ℝ × (Vec d × Vec d),
        a w.1 * (f w.2.1 * θ w.2.2) * G (w.2.1 + w.1 • (w.2.2 - w.2.1))
          ∂segmentMeasure d := by
  have H := integral_affineAverage_smul hfm hf hθm hθ measurableSet_Ioc (fun _ hs => hs.1)
    ha hai hG.stronglyMeasurable hGB
  simp only [smul_eq_mul] at H
  rw [H, segmentMeasure, integral_prod _ (integrable_segmentProduct hai hf hθ hG hGB)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hm : Continuous (fun q : Vec d × Vec d => G (q.1 + s • (q.2 - q.1))) := by fun_prop
  have hsp : Integrable (fun q : Vec d × Vec d =>
      a s * (f q.1 * θ q.2) * G (q.1 + s • (q.2 - q.1))) (volume.prod volume) :=
    ((hf.mul_prod hθ).const_mul _).mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun _ => hGB _)
  dsimp only
  rw [integral_prod _ hsp]
  simp_rw [mul_assoc, integral_const_mul]

/-- In the pairing, the scalar component of the displacement is
the difference of the centre and source coordinates. -/
theorem integral_weightedAffineCurrent_mul_eq_segmentProduct {d : ℕ} {a : ℝ → ℝ}
    {f θ G : Vec d → ℝ} (ha : Measurable a) (hai : IntegrableOn a (Ioc 0 1))
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (i : Fin d) (hfi : Integrable (fun z => f z * z i)) (hθi : Integrable (fun y => θ y * y i))
    (hG : Continuous G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) :
    (∫ x, weightedAffineCurrent a f θ x i * G x) =
      ∫ w : ℝ × (Vec d × Vec d), a w.1 * (f w.2.1 * θ w.2.2) *
        (w.2.2 i - w.2.1 i) * G (w.2.1 + w.1 • (w.2.2 - w.2.1)) ∂segmentMeasure d := by
  have hfim : Measurable (fun z => f z * z i) := hfm.mul (measurable_pi_apply i)
  have hθim : Measurable (fun y => θ y * y i) := hθm.mul (measurable_pi_apply i)
  have h₁ := (integrable_affineAverage hfm hf hθim hθi measurableSet_Ioc (fun _ hs => hs.1) ha hai)
    |>.mul_bdd hG.aestronglyMeasurable (ae_of_all _ hGB)
  have h₂ := (integrable_affineAverage hfim hfi hθm hθ measurableSet_Ioc (fun _ hs => hs.1) ha hai)
    |>.mul_bdd hG.aestronglyMeasurable (ae_of_all _ hGB)
  simp_rw [weightedAffineCurrent, sub_mul]
  rw [integral_sub h₁ h₂,
    integral_affineAverage_mul_eq_segmentProduct ha hai hfm hf hθim hθi hG hGB,
    integral_affineAverage_mul_eq_segmentProduct ha hai hfim hfi hθm hθ hG hGB,
    ← integral_sub (integrable_segmentProduct hai hf hθi hG hGB)
      (integrable_segmentProduct hai hfi hθ hG hGB)]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

/-- The integrand of the displacement pairing is integrable on the
segment product measure. -/
theorem integrable_segmentDisplacement {d : ℕ} {a : ℝ → ℝ} {f θ G : Vec d → ℝ}
    (ha : IntegrableOn a (Ioc 0 1)) (hf : Integrable f) (hθ : Integrable θ)
    (i : Fin d) (hfi : Integrable (fun z => f z * z i)) (hθi : Integrable (fun y => θ y * y i))
    (hG : Continuous G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) :
    Integrable (fun w : ℝ × (Vec d × Vec d) => a w.1 * (f w.2.1 * θ w.2.2) *
        (w.2.2 i - w.2.1 i) * G (w.2.1 + w.1 • (w.2.2 - w.2.1))) (segmentMeasure d) := by
  apply ((integrable_segmentProduct ha hf hθi hG hGB).sub
    (integrable_segmentProduct ha hfi hθ hG hGB)).congr
  exact ae_of_all _ fun _ => by simp only [Pi.sub_apply]; ring

end IsotropicDrift.Foundations.Bogovskii
