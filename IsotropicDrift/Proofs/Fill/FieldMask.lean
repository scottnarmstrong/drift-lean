/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FieldUniqueness

/-!
# Restriction of fields to a measurable set

The zero extension of a field from a measurable set is linear, does not increase the norm, and
passes the uniqueness of extensions from square-integrable fields to a component transfer.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {Ω C : Set (Vec d)} {t : ℝ≥0∞}

theorem fill_indicator_apply (f : Vec d → Vec d) (x : Vec d) (i : Fin d) :
    C.indicator f x i = C.indicator (fun y => f y i) x := by
  by_cases h : x ∈ C <;> simp [h]

theorem fill_vecMemLp_indicator (hC : MeasurableSet C) {f : Vec d → Vec d}
    (hf : VecMemLp t Ω f) : VecMemLp t Ω (C.indicator f) := by
  intro i
  have := (hf i).indicator hC
  simpa only [fill_indicator_apply] using this

theorem fill_vecLpNorm_indicator_le (hC : MeasurableSet C) (f : Vec d → Vec d) :
    vecLpNorm t Ω (C.indicator f) ≤ vecLpNorm t Ω f := by
  have h : (fun x => vecEuclideanNorm (C.indicator f x)) =
      C.indicator (fun x => vecEuclideanNorm (f x)) := by
    funext x
    by_cases hx : x ∈ C
    · simp [hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      exact vecEuclideanNorm_eq_zero_iff.mpr rfl
  unfold vecLpNorm
  rw [h]
  exact eLpNorm_indicator_le _ hC

theorem fill_indicator_add_smul (f g : Vec d → Vec d) (c : ℝ) :
    C.indicator (f + c • g) = C.indicator f + c • C.indicator g := by
  classical
  funext x
  by_cases hx : x ∈ C <;> simp [hx]

/-- Linear operators with a common bound on the fields of exponent `t ≤ 2` that agree on the
square-integrable fields, after restriction to `C`, agree on all fields of exponent `t`. -/
theorem fill_mask_transfer [IsFiniteMeasure (volumeOn Ω)] [Fact (1 ≤ t)] (ht : t ≠ ⊤) (ht2 : t ≤ 2)
    (hC : MeasurableSet C) (hCΩ : C ⊆ Ω) (P Q : (Vec d → Vec d) → Vec d → Vec d) {K : ℝ}
    (hK : 0 ≤ K)
    (hlinP : ∀ Y Z, VecMemLp t Ω Y → VecMemLp t Ω Z → ∀ c : ℝ,
      P (Y + c • Z) =ᵐ[volumeOn Ω] P Y + c • P Z)
    (hlinQ : ∀ Y Z, VecMemLp t Ω Y → VecMemLp t Ω Z → ∀ c : ℝ,
      Q (Y + c • Z) =ᵐ[volumeOn Ω] Q Y + c • Q Z)
    (hbP : ∀ Y, VecMemLp t Ω Y →
      VecMemLp t Ω (P Y) ∧ vecLpNorm t Ω (P Y) ≤ ENNReal.ofReal K * vecLpNorm t Ω Y)
    (hbQ : ∀ Y, VecMemLp t Ω Y →
      VecMemLp t Ω (Q Y) ∧ vecLpNorm t Ω (Q Y) ≤ ENNReal.ofReal K * vecLpNorm t Ω Y)
    (hag : ∀ Y, VecMemLp 2 Ω Y → P Y =ᵐ[volumeOn C] Q (C.indicator Y))
    {Y : Vec d → Vec d} (hY : VecMemLp t Ω Y) : P Y =ᵐ[volumeOn C] Q (C.indicator Y) := by
  have hmask (Z : Vec d → Vec d) (hZ : VecMemLp t Ω Z) : VecMemLp t Ω (C.indicator Z) :=
    fill_vecMemLp_indicator hC hZ
  have hG := fill_op_unique (U := Ω) ht ht2 (fun Z => C.indicator (P Z))
    (fun Z => C.indicator (Q (C.indicator Z))) hK
    (fun Y Z hY hZ c => by
      filter_upwards [hlinP Y Z hY hZ c] with x hx
      classical
      by_cases h : x ∈ C <;> simp [h, hx])
    (fun Y Z hY hZ c => by
      classical
      rw [fill_indicator_add_smul]
      filter_upwards [hlinQ _ _ (hmask Y hY) (hmask Z hZ) c] with x hx
      by_cases h : x ∈ C <;> simp [h, hx])
    (fun Y hY => ⟨fill_vecMemLp_indicator hC (hbP Y hY).1,
      (fill_vecLpNorm_indicator_le hC _).trans (hbP Y hY).2⟩)
    (fun Y hY => ⟨fill_vecMemLp_indicator hC (hbQ _ (hmask Y hY)).1,
      (fill_vecLpNorm_indicator_le hC _).trans
        ((hbQ _ (hmask Y hY)).2.trans
          (mul_le_mul_right (fill_vecLpNorm_indicator_le hC Y) _))⟩)
    (fun Y hY2 => by
      have h := (ae_restrict_iff' hC).mp (hag Y hY2)
      refine ae_restrict_of_ae ?_
      filter_upwards [h] with x hx
      by_cases hxC : x ∈ C
      · simp only [indicator_of_mem hxC, hx hxC]
      · simp only [indicator_of_notMem hxC]) hY
  have hG' := ae_restrict_of_ae_restrict_of_subset hCΩ hG
  filter_upwards [hG', ae_restrict_mem hC] with x hx hxC
  simpa only [indicator_of_mem hxC] using hx

/-- A linear operator with a bound respects almost-everywhere equality of its inputs. -/
theorem fill_op_congr (ht : t ≠ 0) (P : (Vec d → Vec d) → Vec d → Vec d) {K : ℝ}
    (hlin : ∀ Y Z, VecMemLp t Ω Y → VecMemLp t Ω Z → ∀ c : ℝ,
      P (Y + c • Z) =ᵐ[volumeOn Ω] P Y + c • P Z)
    (hb : ∀ Y, VecMemLp t Ω Y →
      VecMemLp t Ω (P Y) ∧ vecLpNorm t Ω (P Y) ≤ ENNReal.ofReal K * vecLpNorm t Ω Y)
    {Y Z : Vec d → Vec d} (hY : VecMemLp t Ω Y) (hZ : VecMemLp t Ω Z)
    (h : Y =ᵐ[volumeOn Ω] Z) : P Y =ᵐ[volumeOn Ω] P Z := by
  have hD : VecMemLp t Ω (Y - Z) := fun i => (hY i).sub (hZ i)
  have hZ0 : vecLpNorm t Ω (Y - Z) = 0 := by
    have : (fun x => vecEuclideanNorm ((Y - Z) x)) =ᵐ[volumeOn Ω] 0 := by
      filter_upwards [h] with x hx
      simp only [Pi.sub_apply, hx, sub_self, Pi.zero_apply]
      exact vecEuclideanNorm_eq_zero_iff.mpr rfl
    unfold vecLpNorm
    rw [eLpNorm_congr_ae this]
    simp
  have hP0 : vecLpNorm t Ω (P (Y - Z)) = 0 :=
    le_antisymm (((hb _ hD).2).trans (by rw [hZ0, mul_zero])) bot_le
  have hz := fill_ae_zero_of_vecLpNorm_eq_zero ht hP0
  have hYeq : Z + (1 : ℝ) • (Y - Z) = Y := by funext x; simp
  have hl := hlin Z (Y - Z) hZ hD 1
  rw [hYeq] at hl
  filter_upwards [hl, hz] with x h₁ h₂
  rw [h₁, Pi.add_apply, Pi.smul_apply, h₂]
  simp

end IsotropicDrift.Construction

end
