/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.LpRepresentative
public import IsotropicDrift.Proofs.Fill.LpExtension

/-!
# Uniqueness of the extension from square-integrable fields

Two linear operators with a bound in the norm of the exponent `t ≤ 2` on a finite-volume set
that agree on all square-integrable fields agree on all fields of exponent `t`.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)} {t : ℝ≥0∞}

/-- The triangle inequality for the difference of two fields. -/
theorem fill_vecLpNorm_sub_le (ht : 1 ≤ t) {A B : Vec d → Vec d}
    (hA : VecMemLp t U A) (hB : VecMemLp t U B) :
    vecLpNorm t U (A - B) ≤ vecLpNorm t U A + vecLpNorm t U B := by
  have hAB : VecMemLp t U (A - B) := fun i => (hA i).sub (hB i)
  have mAB := (show GradMemLpOn U t (A - B) from hAB).memLp_vecEuclideanNorm.aestronglyMeasurable
  calc vecLpNorm t U (A - B)
      ≤ eLpNorm ((fun x => vecEuclideanNorm (A x)) + fun x => vecEuclideanNorm (B x)) t (volumeOn U) := by
        refine eLpNorm_mono_ae mAB ?_
        refine Eventually.of_forall fun x => ?_
        have h := vecEuclideanNorm_add_le (A x) (-B x)
        rw [vecEuclideanNorm_neg] at h
        simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (vecEuclideanNorm_nonneg _),
          abs_of_nonneg (add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _))]
        simpa [sub_eq_add_neg] using h
    _ ≤ _ := eLpNorm_add_le ht

/-- Square-integrable fields are dense in the fields of exponent `t ≤ 2`. -/
theorem exists_fill_l2_approx [IsFiniteMeasure (volumeOn U)] [Fact (1 ≤ t)] (ht : t ≠ ⊤)
    (ht2 : t ≤ 2) {Y : Vec d → Vec d} (hY : VecMemLp t U Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y' : Vec d → Vec d, VecMemLp 2 U Y' ∧ VecMemLp t U (Y - Y') ∧
      (vecLpNorm t U (Y - Y')).toReal < ε := by
  have hY' : GradMemLpOn U t Y := hY
  obtain ⟨v, hv⟩ := (fillLpInclusion_denseRange (U := U) (p := 2) ht ht2).exists_dist_lt
    hY'.toHilbertVectorLp hε
  have hv' : GradMemLpOn U t (fillNative v) := fun i =>
    ((fillNative_memLp v) i).mono_exponent ht2
  refine ⟨fillNative v, fillNative_memLp v, fun i => (hY i).sub (hv' i), ?_⟩
  have hae : fillNative (hY'.toHilbertVectorLp - fillLpInclusion ht2 v) =ᵐ[volumeOn U]
      Y - fillNative v := by
    filter_upwards [Lp.coeFn_sub hY'.toHilbertVectorLp (fillLpInclusion ht2 v),
      hY'.coeFn_toHilbertVectorLp, fillLpInclusion_coeFn ht2 v] with x h₁ h₂ h₃
    change (⇑(hY'.toHilbertVectorLp - fillLpInclusion ht2 v) x).toVec = Y x - (v x).toVec
    rw [h₁, Pi.sub_apply, h₂, h₃]
    rfl
  have hnorm := fillNative_norm_eq (hY'.toHilbertVectorLp - fillLpInclusion ht2 v)
  have he : vecLpNorm t U (fillNative (hY'.toHilbertVectorLp - fillLpInclusion ht2 v)) =
      vecLpNorm t U (Y - fillNative v) :=
    eLpNorm_congr_ae (hae.mono fun _ e => congrArg vecEuclideanNorm e)
  rw [← he, hnorm, ← dist_eq_norm]
  exact hv

/-- A field with vanishing `t`-norm is zero almost everywhere. -/
theorem fill_ae_zero_of_vecLpNorm_eq_zero (ht : t ≠ 0) {A : Vec d → Vec d}
    (h : vecLpNorm t U A = 0) : A =ᵐ[volumeOn U] 0 := by
  have h0 := (eLpNorm_eq_zero_iff ht).mp h
  filter_upwards [h0] with x hx
  exact vecEuclideanNorm_eq_zero_iff.mp hx

/-- Linear operators with a bound in the norm of exponent `t ≤ 2` that agree on all
square-integrable fields agree on all fields of exponent `t`. -/
theorem fill_op_unique [IsFiniteMeasure (volumeOn U)] [Fact (1 ≤ t)] (ht : t ≠ ⊤) (ht2 : t ≤ 2)
    (G₁ G₂ : (Vec d → Vec d) → Vec d → Vec d) {K : ℝ} (hK : 0 ≤ K)
    (hlin₁ : ∀ Y Z, VecMemLp t U Y → VecMemLp t U Z → ∀ c : ℝ,
      G₁ (Y + c • Z) =ᵐ[volumeOn U] G₁ Y + c • G₁ Z)
    (hlin₂ : ∀ Y Z, VecMemLp t U Y → VecMemLp t U Z → ∀ c : ℝ,
      G₂ (Y + c • Z) =ᵐ[volumeOn U] G₂ Y + c • G₂ Z)
    (hb₁ : ∀ Y, VecMemLp t U Y →
      VecMemLp t U (G₁ Y) ∧ vecLpNorm t U (G₁ Y) ≤ ENNReal.ofReal K * vecLpNorm t U Y)
    (hb₂ : ∀ Y, VecMemLp t U Y →
      VecMemLp t U (G₂ Y) ∧ vecLpNorm t U (G₂ Y) ≤ ENNReal.ofReal K * vecLpNorm t U Y)
    (hag : ∀ Y, VecMemLp 2 U Y → G₁ Y =ᵐ[volumeOn U] G₂ Y)
    {Y : Vec d → Vec d} (hY : VecMemLp t U Y) : G₁ Y =ᵐ[volumeOn U] G₂ Y := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hdiff : VecMemLp t U (G₁ Y - G₂ Y) := fun i => ((hb₁ Y hY).1 i).sub ((hb₂ Y hY).1 i)
  have hbound : ∀ ε : ℝ, 0 < ε → (vecLpNorm t U (G₁ Y - G₂ Y)).toReal ≤ 2 * K * ε := by
    intro ε hε
    obtain ⟨Y', hY2, hD, hDε⟩ := exists_fill_l2_approx ht ht2 hY hε
    have hY't : VecMemLp t U Y' := fun i => (hY2 i).mono_exponent ht2
    have hYeq : Y' + (1 : ℝ) • (Y - Y') = Y := by funext x; simp
    have h₁ := hlin₁ Y' (Y - Y') hY't hD 1
    have h₂ := hlin₂ Y' (Y - Y') hY't hD 1
    rw [hYeq] at h₁ h₂
    have hae : G₁ Y - G₂ Y =ᵐ[volumeOn U] G₁ (Y - Y') - G₂ (Y - Y') := by
      filter_upwards [h₁, h₂, hag Y' hY2] with x e₁ e₂ e₃
      simp only [Pi.sub_apply, e₁, e₂, Pi.add_apply, one_smul, e₃]
      abel
    have hn := eLpNorm_congr_ae (p := t) (hae.mono fun _ e => congrArg vecEuclideanNorm e)
    have hDfin : vecLpNorm t U (Y - Y') ≠ ⊤ :=
      (show GradMemLpOn U t (Y - Y') from hD).memLp_vecEuclideanNorm.eLpNorm_ne_top
    have hle : vecLpNorm t U (G₁ Y - G₂ Y) ≤
        ENNReal.ofReal K * vecLpNorm t U (Y - Y') + ENNReal.ofReal K * vecLpNorm t U (Y - Y') := by
      calc vecLpNorm t U (G₁ Y - G₂ Y) = vecLpNorm t U (G₁ (Y - Y') - G₂ (Y - Y')) := hn
        _ ≤ vecLpNorm t U (G₁ (Y - Y')) + vecLpNorm t U (G₂ (Y - Y')) :=
          fill_vecLpNorm_sub_le Fact.out (hb₁ _ hD).1 (hb₂ _ hD).1
        _ ≤ _ := add_le_add (hb₁ _ hD).2 (hb₂ _ hD).2
    have hfin : ENNReal.ofReal K * vecLpNorm t U (Y - Y') + ENNReal.ofReal K * vecLpNorm t U (Y - Y') ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDfin,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDfin⟩
    have := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDfin), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hK] at this
    nlinarith [ENNReal.toReal_nonneg (a := vecLpNorm t U (Y - Y'))]
  have hzero : (vecLpNorm t U (G₁ Y - G₂ Y)).toReal ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have := hbound (δ / (2 * K + 1)) (div_pos hδ (by positivity))
    calc _ ≤ 2 * K * (δ / (2 * K + 1)) := this
      _ ≤ 0 + δ := by
        rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have hN : vecLpNorm t U (G₁ Y - G₂ Y) = 0 := by
    have hfin : vecLpNorm t U (G₁ Y - G₂ Y) ≠ ⊤ :=
      (show GradMemLpOn U t (G₁ Y - G₂ Y) from hdiff).memLp_vecEuclideanNorm.eLpNorm_ne_top
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hzero ENNReal.toReal_nonneg) |>.resolve_right hfin
  filter_upwards [fill_ae_zero_of_vecLpNorm_eq_zero ht0 hN] with x hx
  exact sub_eq_zero.mp hx

end IsotropicDrift.Construction

end
