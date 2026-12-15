/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.TermL2
import IsotropicDrift.Proofs.UpdateStage3.Overlap
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.UpdateStage3.AvgNorm

/-!
# Stage 3: the bound of `Σ_W t_W ∇π_W` in `L²` (Section 11)

Per cell, `t_W = (u_W - p_W·y) + B_{p_W}` has `∫_{W'} t_W² ≤ |W'| (τ H |p_W|)²` with
`τ = √2 (κ + 3 b_*/H)`, by `e.upd.H` and `|B_p| ≤ 3 b_* |p|`. With `|∇π_W| ≤ C₁/H`, `|p_W| ≤ K₁` and
the finite overlap `m` of the cubes `W'` in `U`,

`∫_S |Σ_W t_W ∇π_W|² ≤ m² C₁² τ² K₁² |U|`.
-/

public section

open MeasureTheory Set PDE
open scoped Classical
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- `∫_W (a + b)² ≤ |W| · (α + β)²`-type bound: `∫ a² ≤ |W| α²` and `|b| ≤ β` give
`∫ (a+b)² ≤ 2 |W| (α² + β²)`. -/
theorem stage3_sq_add_integral_le {W : Set (Vec d)} (hW : MeasurableSet W) (hfin : volume W ≠ ⊤)
    {a b : Vec d → ℝ} {α β : ℝ} (ha : IntegrableOn (fun x => a x ^ 2) W)
    (hab : IntegrableOn (fun x => (a x + b x) ^ 2) W)
    (hα : ∫ x in W, a x ^ 2 ≤ volume.real W * α ^ 2) (hb : ∀ x ∈ W, |b x| ≤ β) :
    ∫ x in W, (a x + b x) ^ 2 ≤ 2 * (volume.real W * (α ^ 2 + β ^ 2)) := by
  have hc : IntegrableOn (fun _ : Vec d => β ^ 2) W := integrableOn_const hfin
  have hpt : ∀ x ∈ W, (a x + b x) ^ 2 ≤ 2 * a x ^ 2 + 2 * β ^ 2 := by
    intro x hx
    have h1 : b x ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs (b x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2
    nlinarith only [h1, sq_nonneg (a x - b x)]
  have hint2 : IntegrableOn (fun x => 2 * a x ^ 2 + 2 * β ^ 2) W :=
    (ha.const_mul 2).add (hc.const_mul 2)
  calc ∫ x in W, (a x + b x) ^ 2 ≤ ∫ x in W, (2 * a x ^ 2 + 2 * β ^ 2) :=
        setIntegral_mono_on hab hint2 hW hpt
    _ = 2 * (∫ x in W, a x ^ 2) + 2 * (volume.real W * β ^ 2) := by
        rw [integral_add (ha.const_mul 2) (hc.const_mul 2), integral_const_mul, integral_const_mul,
          setIntegral_const, smul_eq_mul]
    _ ≤ _ := by nlinarith only [hα]

/-- **One cell:** `t = a + b` with `‖a‖_{L̲²(W)} ≤ α` (`e.upd.H`, first part) and `|b| ≤ β`
(`|B_p| ≤ 3 b_* |p|`) has `t² ∈ L¹(W)` and `∫_W t² ≤ 2 |W| (α² + β²)`. -/
theorem stage3_t_cell {W : Set (Vec d)} (hW : MeasurableSet W) (hfin : volume W ≠ ⊤)
    (h0 : volume W ≠ 0) {a b : Vec d → ℝ} {α β : ℝ} (hα : 0 ≤ α)
    (ha : MemLp a 2 (volume.restrict W)) (ham : AEStronglyMeasurable a (volume.restrict W))
    (hbm : AEStronglyMeasurable b (volume.restrict W)) (hb : ∀ x ∈ W, |b x| ≤ β)
    (havg : avgLpNorm 2 W (fun x => |a x|) ≤ ENNReal.ofReal α) :
    IntegrableOn (fun x => (a x + b x) ^ 2) W ∧
      ∫ x in W, (a x + b x) ^ 2 ≤ 2 * (volume.real W * (α ^ 2 + β ^ 2)) := by
  have hfm : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hfin
  have hb2 : MemLp b 2 (volume.restrict W) := by
    refine MemLp.of_bound hbm β ?_
    filter_upwards [ae_restrict_mem hW] with x hx
    rw [Real.norm_eq_abs]; exact hb x hx
  have hab : MemLp (fun x => a x + b x) 2 (volume.restrict W) := ha.add hb2
  have hia : IntegrableOn (fun x => a x ^ 2) W := ha.integrable_sq
  have hiab : IntegrableOn (fun x => (a x + b x) ^ 2) W := hab.integrable_sq
  refine ⟨hiab, stage3_sq_add_integral_le hW hfin hia hiab ?_ hb⟩
  have h := stage3_sq_integral_le_of_avgLpNorm hα h0 hfin ham.norm havg
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

/-- **The `L²` bound of `Σ_W t_W ∇π_W`.** -/
theorem stage3_T_bound {ι : Type*} (s : Finset ι) {S U : Set (Vec d)} {H C1 κ b K1 : ℝ}
    (hH : 0 < H) (xW : ι → Vec d)
    (t : ι → Vec d → ℝ) (dφ : ι → Vec d → Vec d) (P : ι → Vec d)
    (hsupp : ∀ k ∈ s, ∀ x, x ∉ cube (xW k) (7 / 4 * H) → dφ k x = 0)
    (hdb : ∀ k ∈ s, ∀ x, vecEuclideanNorm (dφ k x) ≤ C1 / H)
    (hW'm : ∀ k ∈ s, MeasurableSet (cube (xW k) (7 / 4 * H)))
    (hW'U : ∀ k ∈ s, cube (xW k) (7 / 4 * H) ⊆ U) (hUfin : volume U ≠ ⊤)
    (ht : ∀ k ∈ s, IntegrableOn (fun x => t k x ^ 2) (cube (xW k) (7 / 4 * H)))
    (ht2 : ∀ k ∈ s, ∫ x in cube (xW k) (7 / 4 * H), t k x ^ 2 ≤
      2 * (volume.real (cube (xW k) (7 / 4 * H)) *
        ((κ * H * vecEuclideanNorm (P k)) ^ 2 + (3 * b * vecEuclideanNorm (P k)) ^ 2)))
    (hP : ∀ k ∈ s, vecEuclideanNorm (P k) ≤ K1)
    {m : ℕ} (hm : ∀ y, (s.filter fun k => y ∈ cube (xW k) (7 / 4 * H)).card ≤ m)
    (hint : IntegrableOn (fun x => vecNormSq (∑ k ∈ s, t k x • dφ k x)) S) :
    ∫ x in S, vecNormSq (∑ k ∈ s, t k x • dφ k x) ≤
      2 * m ^ 2 * C1 ^ 2 * (κ ^ 2 + 9 * (b / H) ^ 2) * K1 ^ 2 * volume.real U := by
  have h1 := stage3_cellfield_l2 s (S := S) (H := H) (C1 := C1) xW t dφ hsupp hdb hW'm ht hm hint
  -- the sum of the cell integrals
  have hcell : ∀ k ∈ s, ∫ x in cube (xW k) (7 / 4 * H), t k x ^ 2 ≤
      2 * (κ ^ 2 + 9 * (b / H) ^ 2) * K1 ^ 2 * H ^ 2 * volume.real (cube (xW k) (7 / 4 * H)) := by
    intro k hk
    refine (ht2 k hk).trans ?_
    have hv : 0 ≤ volume.real (cube (xW k) (7 / 4 * H)) := ENNReal.toReal_nonneg
    have hp := hP k hk
    have hp0 := vecEuclideanNorm_nonneg (P k)
    have e : (κ * H * vecEuclideanNorm (P k)) ^ 2 + (3 * b * vecEuclideanNorm (P k)) ^ 2 =
        (κ ^ 2 + 9 * (b / H) ^ 2) * H ^ 2 * vecEuclideanNorm (P k) ^ 2 := by
      field_simp
      ring
    rw [e]
    have : vecEuclideanNorm (P k) ^ 2 ≤ K1 ^ 2 := pow_le_pow_left₀ hp0 hp 2
    have hc : 0 ≤ (κ ^ 2 + 9 * (b / H) ^ 2) * H ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this hc, hv, mul_nonneg hc hv, this]
  have hvol : ∑ k ∈ s, volume.real (cube (xW k) (7 / 4 * H)) ≤ m * volume.real U := by
    have hg := stage3_overlap_integral s (U := U) (fun k => cube (xW k) (7 / 4 * H)) hW'm hW'U
      (g := fun _ => (1 : ℝ)) (integrableOn_const hUfin) (fun _ => zero_le_one) hm
    simp only [setIntegral_const, smul_eq_mul, mul_one] at hg
    exact hg
  have hsum : ∑ k ∈ s, ∫ x in cube (xW k) (7 / 4 * H), t k x ^ 2 ≤
      2 * (κ ^ 2 + 9 * (b / H) ^ 2) * K1 ^ 2 * H ^ 2 * (m * volume.real U) := by
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hvol (by positivity)
  refine h1.trans ?_
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (m : ℝ) * (C1 / H) ^ 2 * ∑ k ∈ s, ∫ x in cube (xW k) (7 / 4 * H), t k x ^ 2
      ≤ m * (C1 / H) ^ 2 * (2 * (κ ^ 2 + 9 * (b / H) ^ 2) * K1 ^ 2 * H ^ 2 *
          (m * volume.real U)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

end IsotropicDrift.UpdateStage3
