/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Linearity of the smooth affine current

To extend the right inverse from compact smooth data to
the complete (L^2) and zero-boundary Sobolev carriers.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem integrableOn_one :
    IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 1) :=
  integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem integrable_mul_coord {d : ℕ} {f : Vec d → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (i : Fin d) :
    Integrable (fun x => f x * x i) volume :=
  (hf.mul (continuous_apply i)).integrable_of_hasCompactSupport hc.mul_right

/-- On smooth compactly supported data, the affine current is pointwise additive. -/
theorem weightedAffineCurrent_add {d : ℕ} {f g θ : Vec d → ℝ}
    {a : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a (Set.Ioc 0 1))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) :
    weightedAffineCurrent a (f + g) θ = weightedAffineCurrent a f θ + weightedAffineCurrent a g θ := by
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hgi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
  have hθi : Integrable θ volume := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hi (i : Fin d) :
      (fun x => weightedAffineCurrent a (f + g) θ x i) =
        (fun x => weightedAffineCurrent a f θ x i) + (fun x => weightedAffineCurrent a g θ x i) := by
    have hθim : Measurable (fun y => θ y * y i) :=
      hθ.continuous.measurable.mul (measurable_pi_apply i)
    have hfim : Measurable (fun y => f y * y i) :=
      hf.continuous.measurable.mul (measurable_pi_apply i)
    have hgim : Measurable (fun y => g y * y i) :=
      hg.continuous.measurable.mul (measurable_pi_apply i)
    have h₁ := affineAverage_add_ae hf.continuous.measurable hfi hg.continuous.measurable hgi
      hθim (integrable_mul_coord hθ.continuous hθc i) measurableSet_Ioc (fun _ hs => hs.1)
      ha hai
    have h₂ := affineAverage_add_ae hfim (integrable_mul_coord hf.continuous hfc i)
      hgim (integrable_mul_coord hg.continuous hgc i) hθ.continuous.measurable hθi measurableSet_Ioc
      (fun _ hs => hs.1) ha hai
    refine Measure.eq_of_ae_eq (μ := volume) ?_
      (contDiff_weightedAffineCurrent_apply ha hai (hf.add hg) (hfc.add hgc) hθ hθc i).continuous
      ((contDiff_weightedAffineCurrent_apply ha hai hf hfc hθ hθc i).continuous.add
        (contDiff_weightedAffineCurrent_apply ha hai hg hgc hθ hθc i).continuous)
    simp only [weightedAffineCurrent, Pi.add_apply]
    have he : (fun z => (f z + g z) * z i) =
        (fun z => f z * z i) + (fun z => g z * z i) := by
      funext z
      exact add_mul _ _ _
    rw [he]
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    rw [hx₁, hx₂]
    simp only [Pi.add_apply]
    ring
  ext x i
  exact congrFun (hi i) x

/-- On smooth compactly supported data, the affine current is pointwise additive. -/
theorem affineCurrent_add {d : ℕ} {f g θ : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) :
    affineCurrent (f + g) θ = affineCurrent f θ + affineCurrent g θ :=
  weightedAffineCurrent_add measurable_const integrableOn_one hf hfc hg hgc hθ hθc

/-- The affine current commutes with scalar multiplication of the datum. -/
theorem weightedAffineCurrent_smul {d : ℕ} (a : ℝ → ℝ) (k : ℝ) (f θ : Vec d → ℝ) :
    weightedAffineCurrent a (k • f) θ = k • weightedAffineCurrent a f θ := by
  have hmul (i : Fin d) : (fun z => (k • f) z * z i) = k • (fun z => f z * z i) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  ext x i
  change (affineAverage (Set.Ioc 0 1) a (k • f) (fun y => θ y * y i) x -
    affineAverage (Set.Ioc 0 1) a (fun z => (k • f) z * z i) θ x) =
    k * weightedAffineCurrent a f θ x i
  rw [hmul, affineAverage_smul, affineAverage_smul]
  simp only [weightedAffineCurrent, Pi.smul_apply, smul_eq_mul, mul_sub]

/-- The unweighted current commutes with scalar multiplication of the datum. -/
theorem affineCurrent_smul {d : ℕ} (k : ℝ) (f θ : Vec d → ℝ) :
    affineCurrent (k • f) θ = k • affineCurrent f θ :=
  weightedAffineCurrent_smul (fun _ => 1) k f θ

/-- On smooth compact support, a weighted affine current commutes with differences. -/
theorem weightedAffineCurrent_sub {d : ℕ} {f g θ : Vec d → ℝ}
    {a : ℝ → ℝ} (ha : Measurable a) (hai : IntegrableOn a (Set.Ioc 0 1))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) :
    weightedAffineCurrent a (f - g) θ = weightedAffineCurrent a f θ - weightedAffineCurrent a g θ := by
  calc
    _ = weightedAffineCurrent a (f + -g) θ := by rw [sub_eq_add_neg]
    _ = weightedAffineCurrent a f θ + weightedAffineCurrent a (-g) θ :=
      weightedAffineCurrent_add ha hai hf hfc hg.neg hgc.neg hθ hθc
    _ = _ := by
      rw [← neg_one_smul ℝ g, weightedAffineCurrent_smul, neg_one_smul, sub_eq_add_neg]

/-- On smooth compact support, the affine current commutes with differences. -/
theorem affineCurrent_sub {d : ℕ} {f g θ : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) :
    affineCurrent (f - g) θ = affineCurrent f θ - affineCurrent g θ := by
  calc
    _ = affineCurrent (f + -g) θ := by rw [sub_eq_add_neg]
    _ = affineCurrent f θ + affineCurrent (-g) θ :=
      affineCurrent_add hf hfc hg.neg hgc.neg hθ hθc
    _ = _ := by
      rw [← neg_one_smul ℝ g, affineCurrent_smul, neg_one_smul, sub_eq_add_neg]

end IsotropicDrift.Foundations.Bogovskii
