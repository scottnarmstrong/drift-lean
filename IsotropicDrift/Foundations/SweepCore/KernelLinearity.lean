/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.Riesz
public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
import IsotropicDrift.Foundations.SweepCore.SkewCorrection
import IsotropicDrift.Foundations.NeumannForms.InwardOperator

/-!
# Linearity of integrals with order-one kernels

For the data of Section 8 every kernel section is integrable against
the scalar or vector source in the solve ball. These facts allow the
linearity of the Bochner integral to be used pointwise.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham Bogovskii NeumannForms IsotropicDrift.Construction

variable {d : ℕ}

/-- On the solve ball, an order-one kernel section integrated against a
scalar `L^{2d}` source is integrable. -/
theorem integrable_sweepKernel_mul (hd : 2 ≤ d) {c x : Vec d} {R C : ℝ} (hR : 0 < R)
    (hx : x ∈ euclideanBall c R) {K f : Vec d → ℝ} (hK : Measurable K)
    (hKB : ∀ y ∈ euclideanBall c R, x ≠ y →
      |K y| ≤ C / vecEuclideanNorm (x - y) ^ (d - 1))
    (hf : MemLp f (2 * d : ℕ) (volumeOn (euclideanBall c R))) :
    IntegrableOn (fun y => K y * f y) (euclideanBall c R) := by
  let U := euclideanBall c R
  let F : Vec d → Vec d := fun y _ => f y
  have hF : VecMemLp (2 * d : ℕ) U F := fun _ => hf
  obtain ⟨_, _, he⟩ := exists_sweep_riesz_bound hd
  have hRiesz := (he c hR x hx hF).1
  refine (hRiesz.const_mul C).mono' (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  let : NeZero d := ⟨by omega⟩
  have hne₀ : ∀ᵐ y : Vec d ∂volume, y ≠ x := ae_iff.mpr (by
    simp only [not_ne_iff, ofPred_eq_eq_singleton, measure_singleton])
  have hne : ∀ᵐ y ∂volumeOn U, x ≠ y := (ae_restrict_of_ae hne₀).mono fun _ h => h.symm
  filter_upwards [hne, ae_restrict_mem (measurableSet_euclideanBall c R)] with y hxy hy
  have hd₀ : 0 < d := by omega
  let i : Fin d := ⟨0, hd₀⟩
  have hfF : |f y| ≤ vecEuclideanNorm (F y) := abs_apply_le_vecEuclideanNorm (F y) i
  have hpow : (vecEuclideanNorm (x - y) ^ (d - 1))⁻¹ =
      vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) := by
    rw [show (1 : ℝ) - (d : ℝ) = -((d - 1 : ℕ) : ℝ) from by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
      Real.rpow_neg (vecEuclideanNorm_nonneg _), Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_mul]
  have hbound := hKB y hy hxy
  rw [div_eq_mul_inv, hpow] at hbound
  exact (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hfF ((abs_nonneg _).trans hbound)).trans_eq (mul_assoc _ _ _))

private theorem integrable_round_or_inwardKernel_mul (k : ℕ) {c x : Vec (k + 2)} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ euclideanBall c R) {f : Vec (k + 2) → ℝ}
    (hf : MemLp f (2 * (k + 2) : ℕ) (volumeOn (euclideanBall c R))) (i : Fin (k + 2)) :
    let θ := scaledRoundDensity c R (NewtonGreen.radialMollifier (d := k + 2) (1 / 8))
    IntegrableOn (fun y => inwardKernel θ x y i * f y) (euclideanBall c R) ∧
      IntegrableOn (fun y => roundHomotopyKernel θ x y i * f y) (euclideanBall c R) := by
  have hd : 2 ≤ k + 2 := by omega
  intro θ
  let U := euclideanBall c R
  obtain ⟨hm, hc, hS, h1⟩ := sweep_radialDensity_spec (k + 2)
  have hS' : tsupport (NewtonGreen.radialMollifier (d := k + 2) (1 / 8)) ⊆ euclideanBall 0 1 :=
    hS.trans (euclideanBall_mono (by norm_num) (by norm_num))
  obtain ⟨hθ, hθc, hθS, _⟩ := scaledRoundDensity_properties c hR hm hc hS' h1
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have h0 : ∀ y ∉ U, θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hθS h))
  have hM' (y : Vec (k + 2)) : |θ y| ≤ (M * R ^ (k + 2)) / R ^ (k + 2) := by
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hR.ne'), ← Real.norm_eq_abs]
    exact hM y
  have hExp : k + 2 - 1 = k + 1 := by omega
  have hPair : Measurable (fun y : Vec (k + 2) => (x, y)) := measurable_const.prodMk measurable_id
  have hθm : Continuous θ := hθ.continuous
  constructor
  · let K : Vec (k + 2) × Vec (k + 2) → ℝ := fun q => inwardKernel θ q.1 q.2 i
    have hKjoint : Measurable K := measurable_inwardKernel_apply hθm i
    have hK : Measurable (fun y => inwardKernel θ x y i) :=
      show Measurable (K ∘ fun y => (x, y)) from hKjoint.comp hPair
    refine integrable_sweepKernel_mul hd hR hx (C := 2 * 4 ^ (k + 1) * (M * R ^ (k + 2))) hK ?_ hf
    intro y hy hxy
    rw [hExp]
    have h := vecEuclideanNorm_inwardKernel_le hθ.continuous hR h0 hM' hx hy hxy
    exact (abs_apply_le_vecEuclideanNorm (inwardKernel θ x y) i).trans h
  · let K : Vec (k + 2) × Vec (k + 2) → Vec (k + 2) := fun q => roundHomotopyKernel θ q.1 q.2
    have hKjoint : Measurable K := measurable_roundHomotopyKernel hθm
    have hKsec : Measurable (K ∘ fun y => (x, y)) := hKjoint.comp hPair
    have hK : Measurable (fun y => roundHomotopyKernel θ x y i) :=
      (measurable_pi_apply i).comp hKsec
    refine integrable_sweepKernel_mul hd hR hx (C := 2 * 4 ^ (k + 1) * (M * R ^ (k + 2))) hK ?_ hf
    intro y hy hxy
    rw [hExp]
    have h := vecEuclideanNorm_roundHomotopyKernel_le hθ.continuous hR h0 hM' hx hy hxy
    exact (abs_apply_le_vecEuclideanNorm (roundHomotopyKernel θ x y) i).trans h

/-- The selected inward and outward kernels both have integrable
sections against the scalar coordinates of the data. -/
theorem integrable_sweepHomotopyKernel_mul (hd : 2 ≤ d) {c x : Vec d} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ euclideanBall c R) {f : Vec d → ℝ}
    (hf : MemLp f (2 * d : ℕ) (volumeOn (euclideanBall c R))) (i : Fin d) :
    let θ := scaledRoundDensity c R (NewtonGreen.radialMollifier (d := d) (1 / 8))
    IntegrableOn (fun y => inwardKernel θ x y i * f y) (euclideanBall c R) ∧
      IntegrableOn (fun y => roundHomotopyKernel θ x y i * f y) (euclideanBall c R) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  exact integrable_round_or_inwardKernel_mul k hR hx hf i

/-- The skew integral is linear at any point for which all scalar
sections are integrable. -/
theorem integral_skew_add_smul {U : Set (Vec d)} (K : Vec d → Vec d)
    {F G : Vec d → Vec d}
    (hF : ∀ i j, IntegrableOn (fun y => K y i * F y j) U)
    (hG : ∀ i j, IntegrableOn (fun y => K y i * G y j) U)
    (a : ℝ) (i j : Fin d) :
    (∫ y in U, K y i * (F y + a • G y) j - K y j * (F y + a • G y) i) =
      (∫ y in U, K y i * F y j - K y j * F y i) +
        a * (∫ y in U, K y i * G y j - K y j * G y i) := by
  have h (y : Vec d) : K y i * (F y + a • G y) j - K y j * (F y + a • G y) i =
      (K y i * F y j - K y j * F y i) + a * (K y i * G y j - K y j * G y i) := by
    change K y i * (F y j + a * G y j) - K y j * (F y i + a * G y i) = _
    ring
  simp_rw [h]
  have hF' : IntegrableOn (fun y => K y i * F y j - K y j * F y i) U :=
    (hF i j).sub (hF j i)
  have hG' : IntegrableOn (fun y => a * (K y i * G y j - K y j * G y i)) U :=
    ((hG i j).sub (hG j i)).const_mul a
  rw [integral_add hF' hG', integral_const_mul]

end IsotropicDrift.Foundations.SweepCore
