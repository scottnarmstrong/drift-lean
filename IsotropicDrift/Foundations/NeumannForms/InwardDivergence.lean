/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardCommute
public import IsotropicDrift.Foundations.NeumannForms.InwardDuality
public import IsotropicDrift.Foundations.NeumannForms.InwardSobolev
import IsotropicDrift.Foundations.Bogovskii.SegmentDivergence
import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The divergence of the inward homotopy

Section 8 (`p.sweep`): `∇ · I_{B*} F = F` in `B*` if `F` is solenoidal in `B*`. The proof is by duality.
With `a = (1-s)^{d-2}`, `a' = (1-s) a` and `C^a_i = weightedAffineCurrent a · θ · i` one has
`Σ_i ∂_i C^{a'}_i φ = φ - (d-1) A^a φ` for `∫ θ = 1` (the segment calculus below), hence
`Σ_i C^a_i (∂_i φ) = φ + A^a φ`; the term `A^a φ` cancels against the solenoidality of `F`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

/-- The segment calculus for the weight `(1-s)^{d-1}`. -/
theorem integral_segment_weight_gradient (hd : 2 ≤ d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (z y : Vec d) :
    (∫ s in (0 : ℝ)..1, (1 - s) ^ (d - 1) * ∑ i, (y i - z i) *
        classicalGradient φ (z + s • (y - z)) i) =
      -φ z + ((d : ℝ) - 1) * ∫ s in (0 : ℝ)..1, (1 - s) ^ (d - 2) * φ (z + s • (y - z)) := by
  let γ := fun s : ℝ => z + s • (y - z)
  let G := fun s => (fderiv ℝ φ (γ s)) (y - z)
  have hγ (s : ℝ) : HasDerivAt γ (y - z) s := by
    simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id s).smul_const (y - z)).const_add z
  have hφγ (s : ℝ) : HasDerivAt (φ ∘ γ) (G s) s :=
    (hφ.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hh : Continuous γ := by
    dsimp only [γ]
    fun_prop
  have h₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hG : Continuous G :=
    ((h₁.continuous_fderiv one_ne_zero).comp hh).clm_apply continuous_const
  have hu (s : ℝ) : HasDerivAt (fun t : ℝ => (1 - t) ^ (d - 1))
      (-((d - 1 : ℕ) : ℝ) * (1 - s) ^ (d - 2)) s := by
    have h : HasDerivAt (fun t : ℝ => (1 - t) ^ (d - 1))
        (((d - 1 : ℕ) : ℝ) * (1 - s) ^ (d - 1 - 1) * (-1)) s :=
      (hasDerivAt_pow (d - 1) (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)
    have : d - 1 - 1 = d - 2 := by omega
    rw [this] at h
    convert h using 1
    ring
  have hcu : Continuous (fun t : ℝ => (1 - t) ^ (d - 1)) := by fun_prop
  have hcu' : Continuous (fun t : ℝ => -((d - 1 : ℕ) : ℝ) * (1 - t) ^ (d - 2)) := by fun_prop
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u := fun t : ℝ => (1 - t) ^ (d - 1))
    (u' := fun t => -((d - 1 : ℕ) : ℝ) * (1 - t) ^ (d - 2))
    hcu.continuousOn (hφ.continuous.comp hh).continuousOn (fun s _ => hu s) (fun s _ => hφγ s)
    (hcu'.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
  have hG' (s : ℝ) : G s = ∑ i, (y i - z i) * classicalGradient φ (γ s) i := by
    rw [show G s = vecDot (classicalGradient φ (γ s)) (y - z) from
      fderiv_apply_eq_vecDot_classicalGradient _ _ _]
    rw [vecDot_comm]
    rfl
  simp only [Function.comp_apply, γ, sub_self, one_smul, add_sub_cancel, zero_smul, add_zero] at he
  simp_rw [hG'] at he
  have hd1 : d - 1 ≠ 0 := by omega
  rw [he]
  simp only [sub_zero, zero_pow hd1, zero_mul, zero_sub, neg_mul,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, intervalIntegral.integral_neg, mul_assoc]
  rw [one_pow, one_mul, intervalIntegral.integral_const_mul]
  ring

/-- The segment sum for the weighted current, in terms of `segInt`. -/
theorem sum_segInt_gradient (hd : 2 ≤ d) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (z y : Vec d) :
    (∑ i, (y i - z i) * segInt (fun s => (1 - s) * inwardTime d s)
        (fun x => classicalGradient ψ x i) z y) =
      -ψ z + ((d : ℝ) - 1) * segInt (inwardTime d) ψ z y := by
  have hψc : Continuous ψ := hψ.continuous
  have hgi (i : Fin d) : Continuous (fun x => classicalGradient ψ x i) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hw : Continuous (fun s : ℝ => z + s • (y - z)) := by fun_prop
  have h1 : (∑ i, (y i - z i) * segInt (fun s => (1 - s) * inwardTime d s)
        (fun x => classicalGradient ψ x i) z y) =
      ∫ s in (0 : ℝ)..1, (1 - s) ^ (d - 1) * ∑ i, (y i - z i) *
        classicalGradient ψ (z + s • (y - z)) i := by
    simp only [segInt, inwardTime]
    have e : ∀ s : ℝ, (1 - s) ^ (d - 1) * ∑ i, (y i - z i) *
        classicalGradient ψ (z + s • (y - z)) i =
        ∑ i, (y i - z i) * ((1 - s) * (1 - s) ^ (d - 2) *
          classicalGradient ψ (z + s • (y - z)) i) := by
      intro s
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (1 - s) ^ (d - 1) = (1 - s) * (1 - s) ^ (d - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (by
      have := hgi i
      fun_prop : Continuous (fun s : ℝ => (y i - z i) * ((1 - s) * (1 - s) ^ (d - 2) *
        classicalGradient ψ (z + s • (y - z)) i))).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
  rw [h1, integral_segment_weight_gradient hd hψ z y]
  rfl

/-- **Weak divergence of the weighted current.** For `∫ θ = 1`,
`Σ_i ∫ C^{a'}_i(φ) ∂_i ψ = - ∫ φ ψ + (d-1) ∫ A^a(φ) ψ`. -/
theorem integral_sum_weightedCurrent_gradient (hd : 2 ≤ d) {θ φ ψ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hθ₁ : (∫ y, θ y) = 1)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    (∑ i, ∫ x, weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ x i *
        classicalGradient ψ x i) =
      -(∫ x, φ x * ψ x) + ((d : ℝ) - 1) * ∫ x, affineAverage (Ioc 0 1) (inwardTime d) φ θ x * ψ x := by
  have hac := continuous_inwardTime d
  have ha1 := abs_inwardTime_le d
  have ha'c : Continuous (fun s : ℝ => (1 - s) * inwardTime d s) :=
    (continuous_const.sub continuous_id).mul hac
  have ha'1 : ∀ s ∈ Ioc (0 : ℝ) 1, |(1 - s) * inwardTime d s| ≤ 1 := fun s hs => by
    rw [abs_mul]
    have : |1 - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    calc |1 - s| * |inwardTime d s| ≤ 1 * 1 :=
          mul_le_mul this (ha1 s hs) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hθm := hθ.continuous.measurable
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθyi : ∀ j : Fin d, Integrable (fun y => θ y * y j) := fun j =>
    (hθ.continuous.mul (continuous_apply j)).integrable_of_hasCompactSupport hθc.mul_right
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hφzi : ∀ j : Fin d, Integrable (fun y => φ y * y j) := fun j =>
    (hφ.continuous.mul (continuous_apply j)).integrable_of_hasCompactSupport hφc.mul_right
  have hψd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => classicalGradient ψ x i) := fun i =>
    (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hψdc : ∀ i, HasCompactSupport (fun x => classicalGradient ψ x i) := fun i =>
    hψc.fderiv_apply ℝ (basisVec i)
  obtain ⟨Bψ, hBψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hBψ' : ∀ x, |ψ x| ≤ Bψ := fun x => by simpa only [Real.norm_eq_abs] using hBψ x
  have hbd : ∀ i, ∃ B, ∀ x, |classicalGradient ψ x i| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (hψd i).continuous.bounded_above_of_compact_support (hψdc i)
    exact ⟨B, fun x => by simpa only [Real.norm_eq_abs] using hB x⟩
  choose B hB using hbd
  have hpair (i : Fin d) := integral_weightedAffineCurrent_mul ha'c ha'1 hφ.continuous.measurable
    hφi hθm hθi i (hφzi i) (hθyi i) (hψd i).continuous (hB i)
  simp_rw [hpair]
  have hI (i : Fin d) := integrable_pairing_integrand ha'c ha'1 hφi hθm hθi i (hφzi i) (hθyi i)
    (hψd i).continuous (hB i)
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  have hz (z : Vec d) : (∑ i, φ z * ∫ y, θ y * ((y i - z i) *
      segInt (fun s => (1 - s) * inwardTime d s) (fun x => classicalGradient ψ x i) z y)) =
      φ z * (-ψ z + ((d : ℝ) - 1) * ∫ y, θ y * segInt (inwardTime d) ψ z y) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← integral_finsetSum _ (fun i _ => integrable_inner_moment ha'c ha'1
      (hψd i).continuous (hB i) hθi i (hθyi i) z)]
    have : ∀ y, (∑ i, θ y * ((y i - z i) * segInt (fun s => (1 - s) * inwardTime d s)
        (fun x => classicalGradient ψ x i) z y)) =
        θ y * (-ψ z + ((d : ℝ) - 1) * segInt (inwardTime d) ψ z y) := by
      intro y
      rw [← Finset.mul_sum, sum_segInt_gradient hd hψ z y]
    simp_rw [this]
    have e1 := integrable_inner_segInt hac ha1 hψ.continuous hBψ' hθi z
    have : ∀ y, θ y * (-ψ z + ((d : ℝ) - 1) * segInt (inwardTime d) ψ z y) =
        (-ψ z) * θ y + ((d : ℝ) - 1) * (θ y * segInt (inwardTime d) ψ z y) := by
      intro y; ring
    simp_rw [this]
    rw [integral_add (hθi.const_mul _) (e1.const_mul _), integral_const_mul, integral_const_mul,
      hθ₁, mul_one]
  simp_rw [hz]
  have iφψ : Integrable (fun z => φ z * ψ z) :=
    (hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hφc.mul_right
  have iφS : Integrable (fun z => φ z * ∫ y, θ y * segInt (inwardTime d) ψ z y) :=
    hφi.mul_bdd (stronglyMeasurable_integral_inner_segInt hac hψ.continuous hθm).aestronglyMeasurable
      (ae_of_all _ fun z => by
        simpa only [Real.norm_eq_abs] using
          abs_integral_inner_segInt_le hac ha1 hψ.continuous hBψ' hθi z)
  have hpA := integral_affineAverage_mul_segInt hac hφ.continuous.measurable hφi hθm hθi
    hψ.continuous hBψ'
  have : ∀ z, φ z * (-ψ z + ((d : ℝ) - 1) * ∫ y, θ y * segInt (inwardTime d) ψ z y) =
      -(φ z * ψ z) + ((d : ℝ) - 1) * (φ z * ∫ y, θ y * segInt (inwardTime d) ψ z y) := by
    intro z; ring
  simp_rw [this]
  have iφψ' : Integrable (fun z => -(φ z * ψ z)) := iφψ.neg
  rw [integral_add iφψ' (iφS.const_mul _), integral_neg, integral_const_mul, ← hpA]

/-- **The scalar identity** `Σ_i ∂_i C^{a'}_i φ = φ - (d-1) A^a φ`. -/
theorem sum_gradient_weightedCurrent_ae (hd : 2 ≤ d) {θ φ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hθ₁ : (∫ y, θ y) = 1)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (fun x => ∑ i, classicalGradient
        (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i) =ᵐ[volume]
      fun x => φ x - ((d : ℝ) - 1) * affineAverage (Ioc 0 1) (inwardTime d) φ θ x := by
  have hac := continuous_inwardTime d
  have hai : IntegrableOn (inwardTime d) (Ioc 0 1) := integrableOn_inwardTime d
  have ha'c : Continuous (fun s : ℝ => (1 - s) * inwardTime d s) :=
    (continuous_const.sub continuous_id).mul hac
  have hai' : IntegrableOn (fun s : ℝ => (1 - s) * inwardTime d s) (Ioc 0 1) :=
    (ha'c.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
  have hC' (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) :=
    contDiff_weightedAffineCurrent_apply ha'c.measurable hai' hφ hφc hθ hθc i
  have hdC' (i : Fin d) : Continuous (fun x => classicalGradient
      (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i) :=
    ((hC' i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hA : ContDiff ℝ (⊤ : ℕ∞) (affineAverage (Ioc 0 1) (inwardTime d) φ θ) :=
    contDiff_affineAverage_Ioc hac.measurable hai hφ hφc hθ hθc
  have hD : Continuous (fun x => (∑ i, classicalGradient
      (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i) -
      (φ x - ((d : ℝ) - 1) * affineAverage (Ioc 0 1) (inwardTime d) φ θ x)) :=
    (continuous_finsetSum _ fun i _ => hdC' i).sub
      (hφ.continuous.sub (continuous_const.mul hA.continuous))
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hD.locallyIntegrable
    (fun ψ hψ hψc => ?_)
  · filter_upwards [hz] with x hx
    simpa [sub_eq_zero] using hx
  · have hcp : ∀ {F : Vec d → ℝ}, Continuous F → Integrable (fun x => F x * ψ x) :=
      fun hF => (hF.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
    have hibp (i : Fin d) : ∫ x, classicalGradient
        (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i * ψ x =
        -∫ x, weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ x i *
          classicalGradient ψ x i := by
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i)
        (g := ψ) (v := basisVec i)
        ((hdC' i).mul hψ.continuous |>.integrable_of_hasCompactSupport hψc.mul_left)
        (((hC' i).continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
          |>.integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ (basisVec i) |>.mul_left))
        ((hC' i).continuous.mul hψ.continuous |>.integrable_of_hasCompactSupport hψc.mul_left)
        (fun x _ => (hC' i).differentiable (by simp) x) (fun x _ => hψ.differentiable (by simp) x)
      simp only [classicalGradient]
      linarith [this]
    have hsum := integral_sum_weightedCurrent_gradient hd hθ hθc hθ₁ hφ hφc hψ hψc
    have e : (∫ x, ψ x • ((∑ i, classicalGradient
        (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i) -
        (φ x - ((d : ℝ) - 1) * affineAverage (Ioc 0 1) (inwardTime d) φ θ x))) =
        (∫ x, (∑ i, classicalGradient
          (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i) * ψ x) -
        ((∫ x, φ x * ψ x) - ((d : ℝ) - 1) * ∫ x, affineAverage (Ioc 0 1) (inwardTime d) φ θ x * ψ x) := by
      have h1 := hcp (F := fun x => ∑ i, classicalGradient
        (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i)
        (continuous_finsetSum _ fun i _ => hdC' i)
      have h2 := hcp hφ.continuous
      have h3 := hcp (hA.continuous)
      have h4 : (∫ x, ψ x • ((∑ i, classicalGradient
          (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i) -
          (φ x - ((d : ℝ) - 1) * affineAverage (Ioc 0 1) (inwardTime d) φ θ x))) =
          ∫ x, ((∑ i, classicalGradient
            (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i) * ψ x -
            (φ x * ψ x - ((d : ℝ) - 1) * (affineAverage (Ioc 0 1) (inwardTime d) φ θ x * ψ x))) := by
        congr 1
        funext x
        simp only [smul_eq_mul]
        ring
      have h23 : Integrable (fun x => φ x * ψ x - ((d : ℝ) - 1) *
          (affineAverage (Ioc 0 1) (inwardTime d) φ θ x * ψ x)) := h2.sub (h3.const_mul _)
      rw [h4, integral_sub h1 h23, integral_sub h2 (h3.const_mul _), integral_const_mul]
    rw [e]
    have hsplit : (∫ x, (∑ i, classicalGradient
        (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i) * ψ x) =
        ∑ i, ∫ x, classicalGradient
          (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x i * ψ x := by
      simp_rw [Finset.sum_mul]
      exact integral_finsetSum _ fun i _ => hcp (hdC' i)
    rw [hsplit]
    simp_rw [hibp]
    rw [Finset.sum_neg_distrib, hsum]
    ring

/-- **Integration by parts for the scalar operator.** For `f ∈ L^{2d}(B_1)` and `g ∈ C_c^∞(B_1)`,
`∫_B S_i f ∂_k g = - ∫_B f (δ_{ik} A^a g + ∂_k C^{a'}_i g)`. -/
theorem integral_inwardScalar_gradient_eq (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (i k : Fin d) {f g : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1)))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ euclideanBall (0 : Vec d) 1) :
    (∫ x in euclideanBall (0 : Vec d) 1, inwardScalar 0 1 θ i f x * classicalGradient g x k) =
      -∫ z in euclideanBall (0 : Vec d) 1, f z * ((if i = k then
        affineAverage (Ioc 0 1) (inwardTime d) g θ z else 0) + classicalGradient
          (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) g θ y i) z k) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqd : (d : ℝ) < 2 * d := by linarith
  set B := euclideanBall (0 : Vec d) 1 with hB
  have hGsm : ContDiff ℝ (⊤ : ℕ∞) (fun z => classicalGradient g z k) :=
    (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hGc : HasCompactSupport (fun z => classicalGradient g z k) := hgc.fderiv_apply ℝ (basisVec k)
  have hGs : tsupport (fun z => classicalGradient g z k) ⊆ B :=
    (tsupport_fderiv_apply_subset ℝ (basisVec k)).trans hgs
  have hdual := integral_mul_inwardScalar hd hθ hθc hθs hqd i hGsm hGc hGs hf
  have hGzero : ∀ x, x ∉ B → classicalGradient g x k = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun z => classicalGradient g z k) (fun h => hx (hGs h))
  have h₀ : (∫ x in B, inwardScalar 0 1 θ i f x * classicalGradient g x k) =
      ∫ x, classicalGradient g x k * inwardScalar 0 1 θ i f x := by
    have := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B)
      (f := fun x => classicalGradient g x k * inwardScalar 0 1 θ i f x)
      (fun x hx => by rw [hGzero x hx, zero_mul])
    rw [← this]
    congr 1
    funext x
    ring
  have hae := weightedAffineCurrent_gradient_ae (continuous_inwardTime d) (abs_inwardTime_le d)
    hθ hθc hg hgc i k
  rw [h₀, hdual]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hae] with z hz
  rw [hz]

/-- On the ball the potential is `S_i F_j - S_j F_i`. -/
theorem inwardHomotopy_eq_scalar_sub (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) {M : ℝ} (hM : ∀ y, |θ y| ≤ M)
    {F : Vec d → Vec d}
    (hF : ∀ i : Fin d, MemLp (fun x => F x i) (ENNReal.ofReal (2 * d))
      (volumeOn (euclideanBall (0 : Vec d) 1))) {x : Vec d} (hx : x ∈ euclideanBall (0 : Vec d) 1)
    (i j : Fin d) :
    inwardHomotopy 0 1 θ F x i j =
      inwardScalar 0 1 θ i (fun z => F z j) x - inwardScalar 0 1 θ j (fun z => F z i) x := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqd : (d : ℝ) < 2 * d := by linarith
  obtain ⟨Ai, -, hAi⟩ := inwardScalar_eval_bound hd hθ hθs hM hqd i
  obtain ⟨Aj, -, hAj⟩ := inwardScalar_eval_bound hd hθ hθs hM hqd j
  unfold inwardHomotopy inwardScalar
  rw [← integral_sub (hAi x hx (hF j)).1 (hAj x hx (hF i)).1]

/-- **`∇ · I_{B*} F = F` on the unit ball** for solenoidal `F ∈ L^{2d}(B_1)`, in the weak sense. -/
theorem inwardHomotopy_divergence_unit (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (hθ₁ : (∫ y, θ y) = 1)
    {F : Vec d → Vec d}
    (hF : ∀ i : Fin d, MemLp (fun x => F x i) (ENNReal.ofReal (2 * d))
      (volumeOn (euclideanBall (0 : Vec d) 1)))
    (hsol : ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ euclideanBall (0 : Vec d) 1 →
      (∫ x in euclideanBall (0 : Vec d) 1, vecDot (F x) (classicalGradient ψ x)) = 0)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ euclideanBall (0 : Vec d) 1) (j : Fin d) :
    (∑ i, ∫ x in euclideanBall (0 : Vec d) 1, inwardHomotopy 0 1 θ F x i j *
        classicalGradient φ x i) = -∫ x in euclideanBall (0 : Vec d) 1, F x j * φ x := by
  classical
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < 2 * (d : ℝ) := by linarith
  have hqd : (d : ℝ) < 2 * d := by linarith
  set B := euclideanBall (0 : Vec d) 1 with hB
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hfin : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM' : ∀ y, |θ y| ≤ M := fun y => by simpa only [Real.norm_eq_abs] using hM y
  have hconj := Real.HolderConjugate.conjExponent hq1
  have : ENNReal.HolderConjugate (ENNReal.ofReal (2 * (d : ℝ)))
      (ENNReal.ofReal (Real.conjExponent (2 * d))) := hconj.ennrealOfReal
  have hint : ∀ {h : Vec d → ℝ}, Continuous h → HasCompactSupport h → ∀ i : Fin d,
      Integrable (fun z => F z i * h z) (volumeOn B) := fun {h} hc hcs i => by
    have hm : MemLp h (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B) :=
      hc.memLp_of_hasCompactSupport hcs
    exact (hF i).integrable_mul hm
  have hac := continuous_inwardTime d
  have hai : IntegrableOn (inwardTime d) (Ioc 0 1) := integrableOn_inwardTime d
  have ha'c : Continuous (fun s : ℝ => (1 - s) * inwardTime d s) :=
    (continuous_const.sub continuous_id).mul hac
  have hai' : IntegrableOn (fun s : ℝ => (1 - s) * inwardTime d s) (Ioc 0 1) :=
    (ha'c.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
  have hAsm : ContDiff ℝ (⊤ : ℕ∞) (affineAverage (Ioc 0 1) (inwardTime d) φ θ) :=
    contDiff_affineAverage_Ioc hac.measurable hai hφ hφc hθ hθc
  have hseg : ∀ y ∈ tsupport θ, ∀ z ∈ tsupport φ, segment ℝ y z ⊆ B := fun y hy z hz =>
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).convex.segment_subset
      (hθs hy) (hφs hz)
  have hAc := (hasCompactSupport_affineAverage_of_segments hφc hθc hseg (T := Ioc 0 1)
    Subset.rfl (inwardTime d)).1
  have hC' (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞)
      (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) :=
    contDiff_weightedAffineCurrent_apply ha'c.measurable hai' hφ hφc hθ hθc i
  have hC'c (i : Fin d) := (hasCompactSupport_weightedAffineCurrent_apply_of_segments
    (fun s => (1 - s) * inwardTime d s) hφc hθc hseg i)
  have hdC' (i k : Fin d) : Continuous (fun x => classicalGradient
      (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x k) :=
    ((hC' i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdC'c (i k : Fin d) : HasCompactSupport (fun x => classicalGradient
      (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) x k) :=
    (hC'c i).1.fderiv_apply ℝ (basisVec k)
  have hφd (k : Fin d) : Continuous (fun x => classicalGradient φ x k) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφdc (k : Fin d) : HasCompactSupport (fun x => classicalGradient φ x k) :=
    hφc.fderiv_apply ℝ (basisVec k)
  choose A₀ hA₀ hmem using fun m => memLp_inwardScalar hd hθ.continuous hθs hM' hqd m
  have hSint : ∀ m n k : Fin d, Integrable (fun x => inwardScalar 0 1 θ m (fun z => F z n) x *
      classicalGradient φ x k) (volumeOn B) := fun m n k => by
    have hm : MemLp (fun x => classicalGradient φ x k)
        (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B) :=
      (hφd k).memLp_of_hasCompactSupport (hφdc k)
    exact (hmem m (hF n)).integrable_mul hm
  have hi (i : Fin d) : (∫ x in B, inwardHomotopy 0 1 θ F x i j * classicalGradient φ x i) =
      -(∫ z in B, F z j * (affineAverage (Ioc 0 1) (inwardTime d) φ θ z +
        classicalGradient (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s)
          φ θ y i) z i)) +
      ∫ z in B, F z i * ((if j = i then affineAverage (Ioc 0 1) (inwardTime d) φ θ z else 0) +
        classicalGradient (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s)
          φ θ y j) z i) := by
    have e1 : (∫ x in B, inwardHomotopy 0 1 θ F x i j * classicalGradient φ x i) =
        (∫ x in B, inwardScalar 0 1 θ i (fun z => F z j) x * classicalGradient φ x i) -
        ∫ x in B, inwardScalar 0 1 θ j (fun z => F z i) x * classicalGradient φ x i := by
      rw [← integral_sub (hSint i j i) (hSint j i i)]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hBm] with x hx
      rw [inwardHomotopy_eq_scalar_sub hd hθ.continuous hθs hM' hF hx i j, sub_mul]
    rw [e1, integral_inwardScalar_gradient_eq hd hθ hθc hθs i i (hF j) hφ hφc hφs,
      integral_inwardScalar_gradient_eq hd hθ hθc hθs j i (hF i) hφ hφc hφs]
    simp only [ite_true]
    ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  set A := affineAverage (Ioc 0 1) (inwardTime d) φ θ with hAdef
  have hAcont : Continuous A := hAsm.continuous
  -- first sum
  have P1 : (∑ i, ∫ z in B, F z j * (A z + classicalGradient
      (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) z i)) =
      ∫ z in B, F z j * (φ z + A z) := by
    rw [← integral_finsetSum]
    · have hae := sum_gradient_weightedCurrent_ae hd hθ hθc hθ₁ hφ hφc
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae] with z hz
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hz]
      simp only [nsmul_eq_mul]
      ring
    · intro i _
      have := hint (h := fun z => A z + classicalGradient
        (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y i) z i)
        (hAcont.add (hdC' i i)) (hAc.add (hdC'c i i)) j
      refine this.congr (ae_of_all _ fun z => ?_)
      rfl
  -- second sum
  have P2 : (∑ i, ∫ z in B, F z i * ((if j = i then A z else 0) + classicalGradient
      (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y j) z i)) =
      ∫ z in B, F z j * A z := by
    have hsplit : ∀ z, (∑ i, F z i * ((if j = i then A z else 0) + classicalGradient
        (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y j) z i)) =
        F z j * A z + vecDot (F z) (classicalGradient
          (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y j) z) := by
      intro z
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, vecDot]
    rw [← integral_finsetSum]
    · simp_rw [hsplit]
      have hsolj := hsol (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y j)
        (hC' j) (hC'c j).1 (hC'c j).2
      rw [integral_add, hsolj, add_zero]
      · exact (hint hAcont hAc j)
      · have := integrable_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ =>
          hint (hdC' j i) (hdC'c j i) i)
        refine this.congr (ae_of_all _ fun z => ?_)
        simp only [vecDot]
    · intro i _
      by_cases hji : j = i
      · have := hint (h := fun z => A z + classicalGradient
          (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) φ θ y j) z i)
          (hAcont.add (hdC' j i)) (hAc.add (hdC'c j i)) i
        simpa [hji] using this
      · have := hint (hdC' j i) (hdC'c j i) i
        simpa [hji] using this
  rw [P1, P2]
  have : ∀ z, F z j * (φ z + A z) = F z j * φ z + F z j * A z := fun z => by ring
  simp_rw [this]
  rw [integral_add (hint hφ.continuous hφc j) (hint hAcont hAc j)]
  ring

end IsotropicDrift.Foundations.NeumannForms
