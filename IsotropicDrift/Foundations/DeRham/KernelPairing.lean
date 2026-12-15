/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelL2Extension

/-!
# Dual pairings of bounded truncations

The transposed kernel is the adjoint in the integral pairing used to
transfer the strong estimate to exponents above two.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Interchanging the two variables gives the adjoint pairing for a bounded
truncation on integrable inputs. -/
theorem integral_kernelIntegral_mul_eq_transpose {d : ℕ} {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {B : ℝ} (hB : ∀ x y, |K x y| ≤ B)
    {f g : Vec d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, kernelIntegral K f x * g x) =
      ∫ y, f y * kernelIntegral (fun y x => K x y) g y := by
  let A := fun p : Vec d × Vec d => K p.1 p.2 * f p.2 * g p.1
  have hA : AEStronglyMeasurable A (volume.prod volume) :=
    (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).mul
      hg.aestronglyMeasurable.comp_fst
  have hI : Integrable A (volume.prod volume) := by
    apply ((hg.norm.mul_prod hf.norm).const_mul B).mono' hA
    filter_upwards [] with p
    simp only [A, norm_mul, Real.norm_eq_abs (K p.1 p.2)]
    calc
      _ ≤ B * ‖f p.2‖ * ‖g p.1‖ := by gcongr; exact hB _ _
      _ = _ := by ring
  rw [show (∫ x, kernelIntegral K f x * g x) = ∫ x, ∫ y, A (x, y) by
    simp only [kernelIntegral, A, integral_mul_const]]
  rw [integral_integral_swap (f := fun x y => A (x, y)) hI]
  apply integral_congr_ae
  filter_upwards [] with y
  have he (x : Vec d) : A (x, y) = f y * (K x y * g x) := by
    dsimp only [A]
    ring
  simp only [he, integral_const_mul, kernelIntegral]

/-- A bounded truncation sends (L^1) input into every finite local
(L^p) space on a finite-volume observation set. -/
theorem memLp_kernelIntegral_restrict {d : ℕ} {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {B : ℝ} (hB : ∀ x y, |K x y| ≤ B)
    {f : Vec d → ℝ} (hf : Integrable f) {D : Set (Vec d)} (hD : volume D < ⊤)
    (p : ℝ≥0∞) :
    MemLp (kernelIntegral K f) p (volume.restrict D) := by
  let μ := (volume : Measure (Vec d)).restrict D
  let M := ENNReal.ofReal B * eLpNorm f 1 volume
  have hM : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top
  let : IsFiniteMeasure μ := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hm : AEStronglyMeasurable (kernelIntegral K f) μ :=
    (measurable_kernelIntegral_of_integrable hK hf).aestronglyMeasurable
  have h := eLpNorm_mono_enorm (p := p) hm (g := fun _ => M)
    (fun x => by simpa only [enorm_eq_self] using abs_kernelIntegral_le_eLpNorm_one hB hf x)
  exact h.trans_lt (memLp_const_enorm (μ := μ) (p := p)
    (c := M) (by simpa only [enorm_eq_self] using hM.ne)).eLpNorm_lt_top

end IsotropicDrift.Foundations.DeRham
