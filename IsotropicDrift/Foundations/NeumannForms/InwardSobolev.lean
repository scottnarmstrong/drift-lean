/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardScalarTerm
public import IsotropicDrift.Foundations.NeumannForms.WeakGradientDual

/-!
# The scalar inward operator is bounded `L^{2d} → W^{1,2d}` on the unit ball

Section 8 (`p.sweep`, homotopies): for a density `θ ∈ C_c^∞(B_1)`, `f ∈ L^{2d}(B_1)` and `i`, the function
`S_i f(x) = ∫_{B_1} K_i(x,z) f(z) dz` belongs to `W^{1,2d}(B_1)` with `‖∇ S_i f‖_{2d} ≤ C ‖f‖_{2d}`.
Duality (`InwardScalarTerm`) bounds `∫ S_i f ∂_k φ` by `C ‖f‖_{2d} ‖φ‖_{(2d)'}`, and
`WeakGradientDual` turns this into a weak gradient.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open PDE

variable {d : ℕ}

theorem exists_w1p_inwardScalar (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1)) →
      ∃ H : W1pFunction (euclideanBall (0 : Vec d) 1) (ENNReal.ofReal (2 * d)),
        H.toFun = inwardScalar 0 1 θ i f ∧ ∀ k : Fin d,
          eLpNorm (fun z => H.grad z k) (ENNReal.ofReal (2 * d))
            (volumeOn (euclideanBall (0 : Vec d) 1)) ≤
          ENNReal.ofReal (C * (eLpNorm f (ENNReal.ofReal (2 * d))
            (volumeOn (euclideanBall (0 : Vec d) 1))).toReal) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < 2 * (d : ℝ) := by linarith
  have hqd : (d : ℝ) < 2 * d := by linarith
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM' : ∀ y, |θ y| ≤ M := fun y => by simpa only [Real.norm_eq_abs] using hM y
  obtain ⟨A, hA, hmem⟩ := memLp_inwardScalar hd hθ.continuous hθs hM' hqd i
  choose C hC hCb using fun k : Fin d => abs_integral_inwardScalar_gradient_le hd hθ hθc hθs i k
  refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC k, fun {f} hf => ?_⟩
  have hCk : ∀ k, C k ≤ ∑ k, C k := fun k =>
    Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ k)
  have hb : ∀ φ ∈ testSpace (0 : Vec d) 1, ∀ k : Fin d,
      |∫ z in euclideanBall (0 : Vec d) 1, inwardScalar 0 1 θ i f z * pd k φ z| ≤
        ((∑ k, C k) * (eLpNorm f (ENNReal.ofReal (2 * d))
          (volumeOn (euclideanBall (0 : Vec d) 1))).toReal) *
        (eLpNorm φ (ENNReal.ofReal (2 * d / (2 * d - 1)))
          (volumeOn (euclideanBall (0 : Vec d) 1))).toReal := by
    intro φ hφ k
    have := hCb k hf hφ.1.smooth hφ.1.compact hφ.2
    refine this.trans ?_
    have hN : 0 ≤ (eLpNorm f (ENNReal.ofReal (2 * d))
        (volumeOn (euclideanBall (0 : Vec d) 1))).toReal := ENNReal.toReal_nonneg
    have hG : 0 ≤ (eLpNorm φ (ENNReal.ofReal (Real.conjExponent (2 * d)))
        (volumeOn (euclideanBall (0 : Vec d) 1))).toReal := ENNReal.toReal_nonneg
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCk k) hN) hG
    exact this
  obtain ⟨H, hH, hHn⟩ := exists_w1p_of_dual_bound (x₀ := (0 : Vec d)) (r := 1) one_pos (p := 2 * d)
    (M := (∑ k, C k) * (eLpNorm f (ENNReal.ofReal (2 * d))
      (volumeOn (euclideanBall (0 : Vec d) 1))).toReal) hq1
    (mul_nonneg (Finset.sum_nonneg fun k _ => hC k) ENNReal.toReal_nonneg)
    (hmem hf) hb
  exact ⟨H, hH, hHn⟩

/-- The skew potential `I F` on the unit ball: `W^{1,2d}` with a bound by the two components. -/
theorem exists_inwardHomotopy_sobolev_unit (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {J : Vec d → Vec d},
      (∀ i : Fin d, MemLp (fun x => J x i) (ENNReal.ofReal (2 * d))
        (volumeOn (euclideanBall (0 : Vec d) 1))) →
      ∃ H : Fin d → Fin d → W1pFunction (euclideanBall (0 : Vec d) 1) (ENNReal.ofReal (2 * d)),
        (∀ i j, (⇑(H i j) : Vec d → ℝ) =ᵐ[volumeOn (euclideanBall (0 : Vec d) 1)]
          fun x => inwardHomotopy 0 1 θ J x i j) ∧
        ∀ i j k, eLpNorm (fun x => (H i j).grad x k) (ENNReal.ofReal (2 * d))
            (volumeOn (euclideanBall (0 : Vec d) 1)) ≤
          C * (eLpNorm (fun x => J x i) (ENNReal.ofReal (2 * d))
              (volumeOn (euclideanBall (0 : Vec d) 1)) +
            eLpNorm (fun x => J x j) (ENNReal.ofReal (2 * d))
              (volumeOn (euclideanBall (0 : Vec d) 1))) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < 2 * (d : ℝ) := by linarith
  have hqd : (d : ℝ) < 2 * d := by linarith
  have : Fact (1 ≤ ENNReal.ofReal (2 * (d : ℝ))) := ⟨ENNReal.one_le_ofReal.mpr hq1.le⟩
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM' : ∀ y, |θ y| ≤ M := fun y => by simpa only [Real.norm_eq_abs] using hM y
  choose Cc hCc hCcb using fun i => exists_w1p_inwardScalar hd hθ hθc hθs i
  choose A hA hAb using fun i => inwardScalar_eval_bound hd hθ.continuous hθs hM' hqd i
  refine ⟨ENNReal.ofReal (∑ i, Cc i), ENNReal.ofReal_ne_top, fun {J} hJ => ?_⟩
  choose S hS hSn using fun i j => hCcb i (hJ j)
  refine ⟨fun i j => S i j - S j i, fun i j => ?_, fun i j k => ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_euclideanBall (0 : Vec d) 1)] with x hx
    change (S i j).toFun x - (S j i).toFun x = _
    rw [hS i j, hS j i]
    unfold inwardHomotopy inwardScalar
    rw [← integral_sub (hAb i x hx (hJ j)).1 (hAb j x hx (hJ i)).1]
  · have hfin : IsFiniteMeasure (volumeOn (euclideanBall (0 : Vec d) 1)) :=
      isFiniteMeasure_restrict.mpr
        (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
    have hsub := eLpNorm_sub_le (μ := volumeOn (euclideanBall (0 : Vec d) 1))
      (f := fun x => (S i j).grad x k) (g := fun x => (S j i).grad x k)
      (Fact.out : 1 ≤ ENNReal.ofReal (2 * (d : ℝ)))
    have e1 := hSn i j k
    have e2 := hSn j i k
    have hNi := (hJ i).eLpNorm_ne_top
    have hNj := (hJ j).eLpNorm_ne_top
    have hs : ∀ l, Cc l ≤ ∑ i, Cc i := fun l =>
      Finset.single_le_sum (f := Cc) (fun j _ => hCc j) (Finset.mem_univ l)
    have h1 : ENNReal.ofReal (Cc i * (eLpNorm (fun x => J x j) (ENNReal.ofReal (2 * d))
        (volumeOn (euclideanBall (0 : Vec d) 1))).toReal) ≤ ENNReal.ofReal (∑ i, Cc i) *
        eLpNorm (fun x => J x j) (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1)) := by
      rw [ENNReal.ofReal_mul (hCc i)]
      rw [ENNReal.ofReal_toReal hNj]
      gcongr
      exact hs i
    have h2 : ENNReal.ofReal (Cc j * (eLpNorm (fun x => J x i) (ENNReal.ofReal (2 * d))
        (volumeOn (euclideanBall (0 : Vec d) 1))).toReal) ≤ ENNReal.ofReal (∑ i, Cc i) *
        eLpNorm (fun x => J x i) (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1)) := by
      rw [ENNReal.ofReal_mul (hCc j)]
      rw [ENNReal.ofReal_toReal hNi]
      gcongr
      exact hs j
    calc _ ≤ _ := hsub
      _ ≤ _ := add_le_add (e1.trans h1) (e2.trans h2)
      _ = _ := by ring

end IsotropicDrift.Foundations.NeumannForms
