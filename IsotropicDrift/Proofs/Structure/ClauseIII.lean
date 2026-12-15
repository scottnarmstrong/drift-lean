/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Structure.NegBound
public import IsotropicDrift.Proofs.Structure.L2Bound
public import IsotropicDrift.Proofs.Structure.StageScale
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.StructureBounds
import IsotropicDrift.Foundations.Params.Exponents

/-!
# `t.structure`(iii): the negative norm and the `L²` bound (Section 3)

Assembly of the estimates of `NegBound`, `L2Bound` and `StageScale` at one scale `3^m`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ}

/-- The exponent inequalities of Section 15. -/
private theorem exponent_arith {K : DimensionalConstants d} {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α) :
    0 < K.tau α ∧ K.tau α ≤ 1 / 128 ∧ K.delta1 α ≤ K.tau α / 4 ∧ 0 ≤ K.delta α ∧
      K.delta α + K.tau α / 2 - 1 ≤ -(K.tau α ^ 2 / 4) := by
  have ht := K.tau_pos hα
  have htm : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ1 : K.delta1 α ≤ K.tau α / 4 := by
    rw [K.delta1_eq]
    exact div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith only [hdr])
  have hδ : K.delta α = K.tau α ^ 2 / (32000 * d) := K.delta_eq
  have hδ0 : 0 ≤ K.delta α := by rw [hδ]; positivity
  have hδ2 : K.delta α ≤ K.tau α ^ 2 := by
    rw [hδ]
    exact div_le_self (by positivity) (by nlinarith only [hdr])
  refine ⟨ht, htm, hδ1, hδ0, ?_⟩
  nlinarith only [hδ2, ht, htm]

/-- `t.structure`(iii) at one scale: the negative norm and the `L²` bound, with a constant
depending only on `d`. -/
theorem clause_iii_at (hd : 3 ≤ d) : ∃ Cn : ℝ, 0 < Cn ∧
    ∀ {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α),
    (∀ n, S.r (n + 1) ≤ 3 * S.r n ^ (1 + K.tau α / 2)) → ∀ m : ℕ, 3 ≤ m →
    ∀ (ρ : PDE.Vec d → ℝ) (ρ₁ ρbar : ℝ) (l : ℕ), Continuous ρ → (∀ x, 0 < ρ x) →
    (∀ x ∈ cube 0 (2 * (3 : ℝ) ^ m) \ (∅ : Set (PDE.Vec d)),
      ρ x + (ρ x)⁻¹ ≤ (3 : ℝ) ^ (K.delta α * m)) →
    1 / 2 ≤ ρ₁ → ρ₁ ≤ 2 →
    |ρ₁ - ρbar| ≤ 2 * S.r (S.stage m) ^ (K.delta1 α - K.tau α) →
    (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ (K.tau α * m / 2) → l ≤ m →
    (∀ z : Fin d → ℤ, cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l) ⊆ triadicCube d m →
      |(⨍ x in cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l), ρ x) - ρ₁| ≤
          (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4)) ∧
        (⨍ x in cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l), ρ x ^ 2) ≤ 9) →
    ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * negNorm (triadicCube d m) (fun x => ρ x - ρbar) ≤
        ENNReal.ofReal (Cn * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4))) ∧
      avgLpNorm 2 (triadicCube d m) ρ ≤ 3 := by
  obtain ⟨CP, hCP, hneg⟩ := negNorm_cube_bound (d := d) (by omega)
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨3 * CP + 4 * (2 ^ d * Real.sqrt d), by positivity, ?_⟩
  intro K α S hgrow m hm ρ ρ₁ ρbar l hρc hρpos hbound hρ1 hρ2 hmean hl3 hlm htile
  obtain ⟨ht, htm, hδ1, hδ0, hexp⟩ := exponent_arith (K := K) hd S.one_lt_alpha
  refine ⟨?_, avgLpNorm_two_le m l hlm hρc fun z hz => (htile z hz).2⟩
  have hmN := stage_exponent_ge S hgrow m hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set τ := K.tau α with hτ
  set E : ℝ := (3 : ℝ) ^ (-(τ ^ 2 * m / 4)) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos (by norm_num) _
  -- the mean `ρ₁` is within `2 E` of `ρbar`
  have hdel : |ρ₁ - ρbar| ≤ 2 * E := by
    refine hmean.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hrN : S.r (S.stage m) = (3 : ℝ) ^ ((S.m (S.stage m) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; rfl
    rw [hrN, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hb : 0 ≤ τ - K.delta1 α := by linarith only [hδ1, ht]
    have h1 : (m : ℝ) / 2 * (τ - K.delta1 α) ≤ (S.m (S.stage m) : ℝ) * (τ - K.delta1 α) :=
      mul_le_mul_of_nonneg_right hmN hb
    have h2 : (m : ℝ) / 2 * (3 * τ / 4) ≤ (m : ℝ) / 2 * (τ - K.delta1 α) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ1]) (by positivity)
    have h3 := mul_nonneg (mul_nonneg ht.le hm0) (by linarith only [htm] : (0 : ℝ) ≤ 3 / 8 - τ / 4)
    nlinarith only [h1, h2, h3]
  set T : ℝ := (3 : ℝ) ^ (K.delta α * m) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (mul_nonneg hδ0 hm0)
  have hBd : ∀ x ∈ triadicCube d m, |ρ x - ρ₁| ≤ 2 * T := by
    intro x hx
    have hp3 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hsub : triadicCube d m ⊆ cube 0 (2 * (3 : ℝ) ^ m) :=
      DriftLimit.cube_subset_cube (0 : PDE.Vec d) (by linarith only [hp3])
    have hx' : x ∈ cube 0 (2 * (3 : ℝ) ^ m) \ (∅ : Set (PDE.Vec d)) := ⟨hsub hx, notMem_empty _⟩
    have hb := hbound x hx'
    have hρle : ρ x ≤ T := by have := inv_pos.mpr (hρpos x); linarith only [hb, this]
    rw [abs_le]
    constructor <;> linarith only [hρpos x, hρ1, hρ2, hρle, hT1]
  have hW : T * (3 : ℝ) ^ (τ * m / 2) / (3 : ℝ) ^ m ≤ E := by
    rw [hT, ← Real.rpow_add (by norm_num), show ((3 : ℝ) ^ m) = (3 : ℝ) ^ (m : ℝ) by
      rw [Real.rpow_natCast], ← Real.rpow_sub (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_left hexp hm0
    nlinarith only [this]
  have key := hneg m l hlm ρ ρ₁ ρbar (2 * T) E (2 * E) hρc hE0.le (by positivity)
    (by positivity) hBd (fun z hz => (htile z hz).1) hdel
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hX : 0 ≤ (2 : ℝ) ^ d * Real.sqrt d := by positivity
  have hl' : T * (3 : ℝ) ^ l / (3 : ℝ) ^ m ≤ 2 * E := by
    calc T * (3 : ℝ) ^ l / (3 : ℝ) ^ m ≤ T * (2 * (3 : ℝ) ^ (τ * m / 2)) / (3 : ℝ) ^ m := by
          gcongr
      _ = 2 * (T * (3 : ℝ) ^ (τ * m / 2) / (3 : ℝ) ^ m) := by ring
      _ ≤ 2 * E := by gcongr
  have hsec : 2 * T * (2 ^ d * (Real.sqrt d * 3 ^ l)) / 3 ^ m =
      2 * ((2 : ℝ) ^ d * Real.sqrt d) * (T * (3 : ℝ) ^ l / (3 : ℝ) ^ m) := by ring
  rw [hsec]
  have := mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ d * Real.sqrt d))
  nlinarith only [this, hE0]

/-- `StructureBounds` is monotone in the constant. -/
theorem structureBounds_mono_C {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {C C' : ℝ} (hC : C ≤ C') {a : PDE.Vec d → PDE.Mat d} {b : PDE.Vec d → PDE.Vec d} {n : ℕ}
    {σ : ℝ} {ρ : PDE.Vec d → ℝ} {Dρ : PDE.Vec d → PDE.Vec d} {h : PDE.Vec d → PDE.Mat d}
    {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d} {H : Set (Label d)} {m : ℕ}
    {Bs : Set (PDE.Vec d)} (hb : StructureBounds S C a b n σ ρ Dρ h Dh H m Bs) :
    StructureBounds S C' a b n σ ρ Dρ h Dh H m Bs := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨h1, h2, h3, h4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by norm_num) _)

/-- `StructureBoundsAt` is monotone in the constant. -/
theorem structureBoundsAt_mono_C {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {C C' : ℝ} (hC : C ≤ C') {a : PDE.Vec d → PDE.Mat d} {b : PDE.Vec d → PDE.Vec d}
    {σ : ℝ} {ρ : PDE.Vec d → ℝ} {Dρ : PDE.Vec d → PDE.Vec d} {h : PDE.Vec d → PDE.Mat d}
    {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d} {H : Set (Label d)} {m : ℕ}
    (hb : StructureBoundsAt S C a b σ ρ Dρ h Dh H m) :
    StructureBoundsAt S C' a b σ ρ Dρ h Dh H m := by
  obtain ⟨cs, hcs, hSB⟩ := hb
  exact ⟨cs, hcs.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)), structureBounds_mono_C hC hSB⟩

/-- `t.structure`(iii) at one scale, in the form of `StructureSourceBoundsAt`. -/
theorem exists_source_const (hd : 3 ≤ d) : ∃ Cn : ℝ, 0 < Cn ∧
    ∀ {C Cb : ℝ}, Cb ≤ C → Cn ≤ C →
    ∀ {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α),
    (∀ n, S.r (n + 1) ≤ 3 * S.r n ^ (1 + K.tau α / 2)) → ∀ m : ℕ, 3 ≤ m →
    ∀ (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (σ : ℝ) (ρ : PDE.Vec d → ℝ)
      (Dρ : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → PDE.Mat d)
      (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) (H : Set (Label d)) (ρ₁ ρbar : ℝ) (l : ℕ),
    Continuous ρ → (∀ x, 0 < ρ x) →
    StructureBounds S Cb a b (S.stage m) σ ρ Dρ h Dh H m ∅ →
    1 / 2 ≤ ρ₁ → ρ₁ ≤ 2 →
    |ρ₁ - ρbar| ≤ 2 * S.r (S.stage m) ^ (K.delta1 α - K.tau α) →
    (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ (K.tau α * m / 2) → l ≤ m →
    (∀ z : Fin d → ℤ, cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l) ⊆ triadicCube d m →
      |(⨍ x in cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l), ρ x) - ρ₁| ≤
          (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4)) ∧
        (⨍ x in cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l), ρ x ^ 2) ≤ 9) →
    StructureSourceBoundsAt S C a b σ ρ Dρ h Dh H ρbar m := by
  obtain ⟨Cn, hCn, hmain⟩ := clause_iii_at hd
  refine ⟨Cn, hCn, fun {C Cb} hCb hCnC {K α} S hgrow m hm a b σ ρ Dρ h Dh H ρ₁ ρbar l hρc hρpos hSB
    hρ1 hρ2 hmean hl3 hlm htile => ?_⟩
  obtain ⟨hneg, hL2⟩ := hmain S hgrow m hm ρ ρ₁ ρbar l hρc hρpos hSB.2.1 hρ1 hρ2 hmean hl3 hlm htile
  refine ⟨structureBounds_mono_C hCb hSB, hneg.trans (ENNReal.ofReal_le_ofReal ?_), hL2⟩
  exact mul_le_mul_of_nonneg_right hCnC (Real.rpow_nonneg (by norm_num) _)

end IsotropicDrift.Construction.StructureInternal

end
