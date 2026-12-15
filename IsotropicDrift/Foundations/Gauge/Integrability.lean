/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.LocalData
public import IsotropicDrift.Foundations.Gauge.Defs
import IsotropicDrift.Foundations.Gauge.Representative
import PDEFoundation.Ambient.Basis

/-! # Local integrability of the gauged coefficient and drift -/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Set Filter
open scoped ENNReal

theorem gauge_two_le_exp {d : ℕ} (hd : 3 ≤ d) :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
  have hr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hr])

theorem MemLpLocOn.mono_exponent {d : ℕ} {V : Set (Vec d)} {p q : ℝ≥0∞}
    {f : Vec d → ℝ} (hf : MemLpLocOn V p f) (hqp : q ≤ p) : MemLpLocOn V q f := by
  intro K hK hKV
  let : IsFiniteMeasure (volumeOn K) :=
    ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hf K hK hKV).mono_exponent hqp

theorem MemLpLocOn.mul {d : ℕ} {V : Set (Vec d)} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] {f g : Vec d → ℝ}
    (hf : MemLpLocOn V p f) (hg : MemLpLocOn V q g) :
    MemLpLocOn V r (fun x => f x * g x) :=
  fun K hK hKV => (hf K hK hKV).fun_mul (hg K hK hKV)

theorem MemLpLocOn.finsetSum {d : ℕ} {V : Set (Vec d)} {p : ℝ≥0∞}
    {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, MemLpLocOn V p (f i)) :
    MemLpLocOn V p (fun x => ∑ i ∈ s, f i x) :=
  fun K hK hKV => memLp_finsetSum s fun i hi => hf i hi K hK hKV

/-- Supercritical Sobolev functions are essentially bounded on each compact
subset of their domain. -/
theorem memLpLocOn_top_of_w1pLoc {d : ℕ} (hd : 2 ≤ d) {V : Set (Vec d)}
    (hV : IsOpen V) {p : ℝ} (hp : (d : ℝ) < p) {f : Vec d → ℝ}
    (hf : W1pLoc V (ENNReal.ofReal p) f) : MemLpLocOn V ∞ f := by
  obtain ⟨v, hv, hvc⟩ := exists_continuousOn_of_w1pLoc hd hV hp hf
  intro K hK hKV
  have hvK : v =ᵐ[volumeOn K] f := ae_restrict_of_ae_restrict_of_subset hKV hv
  have hc := (hvc.mono hKV).norm
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc
  apply (memLp_congr_ae hvK).mp
  apply memLp_top_of_bound ((hvc.mono hKV).aestronglyMeasurable hK.measurableSet) M
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hM (mem_image_of_mem _ hx)

private theorem matVecMul_basis_entry {d : ℕ} (A : Mat d) (i j : Fin d) :
    matVecMul A (basisVec j) i = A i j := by
  unfold matVecMul basisVec
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one]
  · intro k _ hk
    simp only [Pi.single_eq_of_ne hk, mul_zero]
  · simp

/-- Measurability and a Euclidean operator bound imply essential boundedness
of each entry, with the same bound. -/
theorem memLp_top_matrix_entry {d : ℕ} {V : Set (Vec d)} {a : Vec d → Mat d}
    {M : ℝ} (ha : ∀ i j, AEStronglyMeasurable (fun x => a x i j) (volumeOn V))
    (hM : ∀ᵐ x ∂volumeOn V, ∀ z, vecEuclideanNorm (matVecMul (a x) z) ≤
      M * vecEuclideanNorm z) (i j : Fin d) : MemLpOn V ∞ (fun x => a x i j) := by
  apply memLp_top_of_bound (ha i j) M
  filter_upwards [hM] with x hx
  rw [Real.norm_eq_abs, ← matVecMul_basis_entry (a x) i j]
  exact (abs_apply_le_vecEuclideanNorm _ _).trans
    (by simpa only [vecEuclideanNorm_basisVec, mul_one] using hx (basisVec j))

end IsotropicDrift.Foundations
