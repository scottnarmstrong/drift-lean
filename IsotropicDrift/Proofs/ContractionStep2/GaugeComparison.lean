/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Gauge specialization for gluing

When the coefficients agree outside the marked set, the gauge and coefficient-difference
terms vanish. This gives the volume-fraction error and its scale absorption (Section 10).
-/

public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isW1pLocOn_const (U : Set (PDE.Vec d)) (p : ℝ≥0∞) (c : ℝ) :
    IsW1pLocOn U p (fun _ => c) (fun _ => 0) := by
  constructor
  · convert PDE.HasWeakGradientOn.of_contDiff (U := U)
      (f := fun _ : PDE.Vec d => c) contDiff_const using 1
    funext x i
    change 0 = (fderiv ℝ (fun _ : PDE.Vec d => c) x) (PDE.basisVec i)
    rw [fderiv_const_apply, _root_.zero_apply]
  · intro K hK _
    let : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    exact ⟨memLp_const c, fun _ => memLp_const 0⟩

private theorem matOpNorm_zero : matOpNorm (0 : PDE.Mat d) = 0 := by
  unfold matOpNorm
  have hn : {ξ : PDE.Vec d | PDE.vecEuclideanNorm ξ ≤ 1}.Nonempty :=
    ⟨0, by simp [PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]⟩
  have he : (fun ξ : PDE.Vec d => PDE.vecEuclideanNorm (PDE.matVecMul (0 : PDE.Mat d) ξ)) =
      fun _ => 0 := by
    funext ξ
    change PDE.vecEuclideanNorm ((0 : PDE.Mat d) *ᵥ ξ) = 0
    rw [zero_mulVec]
    simp [PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]
  rw [he, hn.image_const, csSup_singleton]

/-- Specialize the last group of premises of the sensitivity estimate to the case of
identical coefficients off the marked set. -/
theorem gauge_comparison_of_eqOn {Q F : Set (PDE.Vec d)} {a b : PDE.Vec d → PDE.Mat d}
    {A B : Mat2 d} {σ D : ℝ} (ha : IsCGData Q a) (hb : IsCGData Q b)
    (hF : IsClosed F) (heq : EqOn a b (Q \ F)) (Iu : Finset (Label d))
    (hSens :
      ∀ lamStar : ℝ, 0 < lamStar → lamStar ≤ 1 →
      (∀ᵐ x ∂volume.restrict (Q \ F), ∀ ξ : PDE.Vec d,
        lamStar * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (a x)) ξ) ∧
        lamStar * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (b x)) ξ)) →
      ∀ (χ : PDE.Vec d → ℝ) (Dχ : PDE.Vec d → PDE.Vec d) (j : PDE.Vec d → PDE.Mat d)
        (Dj : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        IsW1pLocOn (Q \ F) (2 * d : ℕ) χ Dχ →
        (∀ i k, IsW1pLocOn (Q \ F) (2 * d : ℕ) (fun x => j x i k) (Dj i k)) →
        (∀ᵐ x ∂volume.restrict (Q \ F),
          0 < χ x ∧ (j x).transpose = -j x ∧ a x = χ x • b x - j x) →
      ∀ G : PDE.Vec d → PDE.Vec d,
        (G = fun x k => PDE.matVecMul (b x).transpose (Dχ x) k - ∑ i, Dj i k x i) →
        MemLp (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ) (volume.restrict (Q \ F)) →
        MemLp (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
          (volume.restrict (Q \ F)) →
      ∀ p q : PDE.Vec d,
        ENNReal.ofReal |dotProduct (vec2 p q) (Matrix.mulVec (A - B) (vec2 p q))| ≤
          ENNReal.ofReal (D * loadEnergy σ p q) *
            (ENNReal.ofReal (((volume F).toReal / (volume Q).toReal) ^ (1 - 1 / (2 * (d : ℝ)))) +
              avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
                (((Q \ F) \ ⋃ β ∈ Iu, closedEBall β.center (6 * (cRad d * β.radius))).indicator
                  fun x => matOpNorm (a x - b x)) +
              ENNReal.ofReal lamStar⁻¹ *
                (eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ) (volume.restrict (Q \ F)) +
                  eLpNorm (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
                    (volume.restrict (Q \ F))))) :
    ∀ p q : PDE.Vec d,
      ENNReal.ofReal |dotProduct (vec2 p q) (Matrix.mulVec (A - B) (vec2 p q))| ≤
        ENNReal.ofReal (D * loadEnergy σ p q) *
          ENNReal.ofReal (((volume F).toReal / (volume Q).toReal) ^ (1 - 1 / (2 * (d : ℝ)))) := by
  obtain ⟨μa, hμa, hellA⟩ := ha.2.2.2.2
  obtain ⟨μb, hμb, hellB⟩ := hb.2.2.2.2
  let lam := min 1 (min μa μb)
  have hlam : 0 < lam := lt_min zero_lt_one (lt_min hμa hμb)
  have hμ : volume.restrict (Q \ F) ≤ volume.restrict Q :=
    Measure.restrict_mono_set _ sdiff_subset
  have hell : ∀ᵐ x ∂volume.restrict (Q \ F), ∀ ξ : PDE.Vec d,
      lam * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (a x)) ξ) ∧
      lam * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (b x)) ξ) := by
    filter_upwards [ae_mono hμ hellA, ae_mono hμ hellB] with x hA hB
    intro ξ
    have hξ := PDE.vecNormSq_nonneg ξ
    exact ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hξ).trans (hA ξ),
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hξ).trans (hB ξ)⟩
  have hrelation : ∀ᵐ x ∂volume.restrict (Q \ F),
      0 < (1 : ℝ) ∧ (0 : PDE.Mat d)ᵀ = -0 ∧ a x = (1 : ℝ) • b x - 0 := by
    filter_upwards [ae_restrict_mem (ha.1.measurableSet.diff hF.measurableSet)] with x hx
    simpa only [transpose_zero, neg_zero, and_true, one_smul, sub_zero, zero_lt_one, true_and]
      using heq hx
  have hzero : (fun _ : PDE.Vec d => PDE.vecEuclideanNorm (0 : PDE.Vec d)) = 0 := by
    ext x
    simp [PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]
  have hG : (fun _ : PDE.Vec d => (0 : PDE.Vec d)) =
      fun x k => PDE.matVecMul (b x).transpose (0 : PDE.Vec d) k -
        ∑ _i : Fin d, (0 : PDE.Vec d) k := by
    funext x k
    simp [PDE.matVecMul]
  have hval : ((Q \ F) \ ⋃ β ∈ Iu, closedEBall β.center (6 * (cRad d * β.radius))).indicator
      (fun x => matOpNorm (a x - b x)) = 0 := by
    ext x
    by_cases hx : x ∈ (Q \ F) \ ⋃ β ∈ Iu, closedEBall β.center (6 * (cRad d * β.radius))
    · rw [indicator_of_mem hx, heq hx.1, sub_self, matOpNorm_zero, Pi.zero_apply]
    · rw [indicator_of_notMem hx, Pi.zero_apply]
  have hm : MemLp (fun _ : PDE.Vec d => PDE.vecEuclideanNorm (0 : PDE.Vec d))
      (d : ℕ) (volume.restrict (Q \ F)) := hzero ▸ MemLp.zero
  intro p q
  have h := hSens lam hlam (min_le_left _ _) hell (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ _ _ => 0) (isW1pLocOn_const _ _ _) (fun _ _ => isW1pLocOn_const _ _ _)
    hrelation (fun _ => 0) hG hm (by simpa only [div_one] using hm) p q
  simpa only [hval, avgLpNorm, eLpNorm_zero, hzero, div_one, add_zero, mul_zero] using h

private theorem gluing_power_mul_le {r τ e : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ τ)
    (he : (5 / 6 : ℝ) ≤ e) :
    r ^ (τ / 100) * r ^ (τ / 100) * (r ^ (-(1.95 * τ))) ^ e ≤ r ^ (-(1.6 * τ)) := by
  have hr' := zero_lt_one.trans_le hr
  rw [← Real.rpow_add hr', ← Real.rpow_mul hr'.le, ← Real.rpow_add hr']
  apply Real.rpow_le_rpow_of_exponent_le hr
  have hp := mul_le_mul_of_nonneg_right he ht
  calc
    τ / 100 + τ / 100 + -(1.95 * τ) * e = τ / 100 + τ / 100 - 1.95 * (e * τ) := by ring
    _ ≤ -(1.6 * τ) := by linarith only [hp, ht]

/-- Absorb the dimensional prefactor and the depth factor into the power of
the side length in (Section 10). Here `v` is the volume fraction of the marked set. -/
theorem eventually_gluing_volume_error (K : DimensionalConstants d) {α : ℝ}
    (hd : 3 ≤ d) (hα : 1 < α) (Cd M C : ℝ) (hCd : 1 ≤ Cd) (hC : 0 ≤ C) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      ∀ v : ℝ, 0 ≤ v → v ≤ C * S.r n ^ (-(1.95 * K.tau α)) →
      Cd ^ (n + 1) * M ^ 2 * v ^ (1 - 1 / (2 * (d : ℝ))) ≤ S.r n ^ (-(1.6 * K.tau α)) := by
  let τ := K.tau α
  have ht : 0 < τ := K.tau_pos hα
  obtain ⟨m₁, hm₁⟩ := ScaleParameters.eventually_stage_pow_le_r_rpow K hα Cd
    (show 0 < τ / 100 by positivity)
  obtain ⟨m₂, hm₂⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (M ^ 2 * max 1 C)
    (show 0 < τ / 100 by positivity)
  refine ⟨max m₁ m₂, fun S hS n v hv hv' => ?_⟩
  let r := S.r n
  let e := 1 - 1 / (2 * (d : ℝ))
  have hr : 1 ≤ r := by
    unfold r ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have hc : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (5 / 6 : ℝ) ≤ e := by
    have hi : 1 / (2 * (d : ℝ)) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hc])
    dsimp only [e]
    linarith only [hi]
  have he₀ : 0 ≤ e := (by norm_num : (0 : ℝ) ≤ 5 / 6).trans he
  have he₁ : e ≤ 1 := sub_le_self _ (div_nonneg zero_le_one (by positivity))
  have hCpow : C ^ e ≤ max 1 C := by
    calc
      C ^ e ≤ (max 1 C) ^ e := Real.rpow_le_rpow hC (le_max_right _ _) he₀
      _ ≤ (max 1 C) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) he₁
      _ = max 1 C := Real.rpow_one _
  have hrpow := Real.rpow_nonneg (zero_le_one.trans hr) (-(1.95 * τ))
  have hvpow := Real.rpow_le_rpow hv hv' he₀
  rw [Real.mul_rpow hC hrpow] at hvpow
  have hCd₀ := pow_nonneg (zero_le_one.trans hCd) (n + 1)
  have hfirst := hm₁ S ((le_max_left _ _).trans hS) n
  have hsecond := hm₂ S ((le_max_right _ _).trans hS) n
  calc
    _ ≤ (Cd ^ (n + 1) * M ^ 2) * (C ^ e * (r ^ (-(1.95 * τ))) ^ e) :=
      mul_le_mul_of_nonneg_left hvpow (mul_nonneg hCd₀ (sq_nonneg _))
    _ = (Cd ^ (n + 1) * (M ^ 2 * C ^ e)) * (r ^ (-(1.95 * τ))) ^ e := by ring
    _ ≤ (r ^ (τ / 100) * r ^ (τ / 100)) * (r ^ (-(1.95 * τ))) ^ e := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hrpow _)
      exact mul_le_mul hfirst ((mul_le_mul_of_nonneg_left hCpow (sq_nonneg _)).trans hsecond)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hC _))
        (Real.rpow_nonneg (zero_le_one.trans hr) _)
    _ ≤ _ := gluing_power_mul_le hr ht.le he

end IsotropicDrift.Construction
