/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ExtensionPairing
import IsotropicDrift.Proofs.Fill.ConjugateNorm

/-!
# Paired interior field operators at all three exponents

High-exponent bounds on the two square-integrable operators give
conjugate bounds by duality. The unique continuous extensions keep
both formal pairings on the full Hölder domains.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

private theorem fillLpApply_ae_linear {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : HilbertVectorLp U p →L[ℝ] HilbertVectorLp U p)
    {Y Z : Vec d → Vec d} (hY : GradMemLpOn U p Y) (hZ : GradMemLpOn U p Z) (c : ℝ) :
    fillLpApply B (Y + c • Z) =ᵐ[volumeOn U] fillLpApply B Y + c • fillLpApply B Z := by
  have hW : GradMemLpOn U p (Y + c • Z) := fun i => (hY i).add ((hZ i).const_mul c)
  have he : hW.toHilbertVectorLp = hY.toHilbertVectorLp + c • hZ.toHilbertVectorLp := by
    apply Lp.ext
    filter_upwards [hW.coeFn_toHilbertVectorLp, hY.coeFn_toHilbertVectorLp, hZ.coeFn_toHilbertVectorLp,
      Lp.coeFn_add hY.toHilbertVectorLp (c • hZ.toHilbertVectorLp), Lp.coeFn_smul c hZ.toHilbertVectorLp]
      with x hw hy hz ha hs
    rw [hw, ha, Pi.add_apply, hy, hs, Pi.smul_apply, hz]
    rfl
  rw [fillLpApply, dite_eq_left hW, he, map_add, map_smul]
  have h₁ : fillLpApply B Y = fillNative (B hY.toHilbertVectorLp) := by
    rw [fillLpApply, dite_eq_left hY]
  have h₂ : fillLpApply B Z = fillNative (B hZ.toHilbertVectorLp) := by
    rw [fillLpApply, dite_eq_left hZ]
  rw [h₁, h₂]
  filter_upwards [Lp.coeFn_add (B hY.toHilbertVectorLp) (c • B hZ.toHilbertVectorLp),
    Lp.coeFn_smul c (B hZ.toHilbertVectorLp)] with x he hs
  change ((B hY.toHilbertVectorLp + c • B hZ.toHilbertVectorLp) x).toVec =
    (B hY.toHilbertVectorLp x).toVec + c • (B hZ.toHilbertVectorLp x).toVec
  rw [he, Pi.add_apply, hs, Pi.smul_apply]
  rfl

/-- Extend two adjoint square-integrable maps with simultaneous bounds,
linearity and the Hölder pairings. Their outputs agree with the given
representatives on the entire square-integrable domain. -/
theorem exists_fillPairedLpOperators (hfin : volume U ≠ ⊤)
    {p q : ℝ} (hpq : q.HolderConjugate p) (hq2 : q ≤ 2) (hp2 : 2 ≤ p)
    {L R : (Vec d → Vec d) → Vec d → Vec d}
    {CL CR C₂ : ℝ} (hCL : 0 ≤ CL) (hCR : 0 ≤ CR) (hC₂ : 0 ≤ C₂)
    (hCongr : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z → Y =ᵐ[volumeOn U] Z → L Y =ᵐ[volumeOn U] L Z)
    (hLinear : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z → ∀ c : ℝ,
      L (Y + c • Z) =ᵐ[volumeOn U] L Y + c • L Z)
    (hL₂ : ∀ Y, VecMemLp 2 U Y → VecMemLp 2 U (L Y) ∧
      vecLpNorm 2 U (L Y) ≤ ENNReal.ofReal C₂ * vecLpNorm 2 U Y)
    (hR₂ : ∀ Y, VecMemLp 2 U Y → VecMemLp 2 U (R Y))
    (hPair : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z →
      (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (R Z x))
    (hLp : ∀ Y, VecMemLp (ENNReal.ofReal p) U Y →
      VecMemLp (ENNReal.ofReal p) U (L Y) ∧
        vecLpNorm (ENNReal.ofReal p) U (L Y) ≤ ENNReal.ofReal CL * vecLpNorm (ENNReal.ofReal p) U Y)
    (hRp : ∀ Y, VecMemLp (ENNReal.ofReal p) U Y →
      VecMemLp (ENNReal.ofReal p) U (R Y) ∧
        vecLpNorm (ENNReal.ofReal p) U (R Y) ≤ ENNReal.ofReal CR * vecLpNorm (ENNReal.ofReal p) U Y) :
    let t := ENNReal.ofReal q
    let s := ENNReal.ofReal p
    ∃ (F A : (Vec d → Vec d) → Vec d → Vec d),
      (∀ Y, VecMemLp 2 U Y → F Y =ᵐ[volumeOn U] L Y ∧ A Y =ᵐ[volumeOn U] R Y) ∧
      (∀ Y, VecMemLp t U Y → VecMemLp t U (F Y) ∧ VecMemLp t U (A Y) ∧
        vecLpNorm t U (F Y) ≤ ENNReal.ofReal CR * vecLpNorm t U Y ∧
        vecLpNorm t U (A Y) ≤ ENNReal.ofReal CL * vecLpNorm t U Y) ∧
      (∀ Y Z, VecMemLp t U Y → VecMemLp s U Z →
        (∫ x in U, vecDot (F Y x) (Z x)) = ∫ x in U, vecDot (Y x) (A Z x)) ∧
      (∀ Y Z, VecMemLp t U Y → VecMemLp s U Z →
        (∫ x in U, vecDot (A Y x) (Z x)) = ∫ x in U, vecDot (Y x) (F Z x)) ∧
      ∀ Y Z, VecMemLp t U Y → VecMemLp t U Z → ∀ c : ℝ,
        F (Y + c • Z) =ᵐ[volumeOn U] F Y + c • F Z ∧
        A (Y + c • Z) =ᵐ[volumeOn U] A Y + c • A Z := by
  intro t s
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  let : Fact (1 ≤ t) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  let : Fact (1 ≤ s) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  let : ENNReal.HolderConjugate s t := hpq.symm.ennrealOfReal
  have ht2 : t ≤ 2 := by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq2
  have hs2 : (2 : ℝ≥0∞) ≤ s := by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2
  obtain ⟨T, _, hT⟩ := exists_fillHilbertOperator L hCongr hLinear hC₂ hL₂
  have hAdj := fillHilbertAdjoint_rep hT hPair hR₂
  have hSymm (Y Z : Vec d → Vec d) (hy : VecMemLp 2 U Y) (hz : VecMemLp 2 U Z) :
      (∫ x in U, vecDot (R Y x) (Z x)) = ∫ x in U, vecDot (Y x) (L Z x) := calc
    _ = ∫ x in U, vecDot (Z x) (R Y x) :=
      integral_congr_ae (Eventually.of_forall fun x => vecDot_comm _ _)
    _ = ∫ x in U, vecDot (L Z x) (Y x) := (hPair Z Y hz hy).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => vecDot_comm _ _)
  have hLo (Y : Vec d → Vec d) (hy : GradMemLpOn U 2 Y) :
      vecLpNorm t U (L Y) ≤ ENNReal.ofReal CR * vecLpNorm t U Y :=
    fill_vecLpNorm_conjugate_on_l2 hfin hpq hq2 hp2 hPair (fun V hv => (hL₂ V hv).1) hCR hRp hy
  have hRo (Y : Vec d → Vec d) (hy : GradMemLpOn U 2 Y) :
      vecLpNorm t U (R Y) ≤ ENNReal.ofReal CL * vecLpNorm t U Y :=
    fill_vecLpNorm_conjugate_on_l2 hfin hpq hq2 hp2 hSymm hR₂ hCL hLp hy
  obtain ⟨B, hB, hBe⟩ := exists_fillLpExtension ENNReal.ofReal_ne_top ht2 T hCR
    (fillLpInclusion_operator_bound ht2 T L hT hCR hLo)
  obtain ⟨D, hD, hDe⟩ := exists_fillLpExtension ENNReal.ofReal_ne_top ht2 T.adjoint hCL
    (fillLpInclusion_operator_bound ht2 T.adjoint R hAdj hCL hRo)
  have hF (Y : Vec d → Vec d) (hy : GradMemLpOn U 2 Y) : fillLpApply B Y =ᵐ[volumeOn U] L Y :=
    fillLpApply_ae_eq_of_extension ht2 T B hBe hy (hT Y hy)
  have hA (Y : Vec d → Vec d) (hy : GradMemLpOn U 2 Y) : fillLpApply D Y =ᵐ[volumeOn U] R Y :=
    fillLpApply_ae_eq_of_extension ht2 T.adjoint D hDe hy (hAdj Y hy)
  refine ⟨fillLpApply B, fillLpApply D, fun Y hy => ⟨hF Y hy, hA Y hy⟩, ?_, ?_, ?_, ?_⟩
  · intro Y hy
    obtain ⟨hYm, hYn⟩ := fillLpApply_bound B hB hy
    obtain ⟨hZm, hZn⟩ := fillLpApply_bound D hD hy
    exact ⟨hYm, hZm, hYn, hZn⟩
  · intro Y Z hy hz
    refine (fillLp_extension_pair ENNReal.ofReal_ne_top ht2 hs2 B hBe hT hPair hy hz (hRp Z hz).1).trans ?_
    apply integral_congr_ae
    exact (hA Z (fun i => (hz i).mono_exponent hs2)).symm.mono fun x hx => congrArg (vecDot (Y x)) hx
  · intro Y Z hy hz
    refine (fillLp_extension_pair ENNReal.ofReal_ne_top ht2 hs2 D hDe hAdj hSymm hy hz (hLp Z hz).1).trans ?_
    apply integral_congr_ae
    exact (hF Z (fun i => (hz i).mono_exponent hs2)).symm.mono fun x hx => congrArg (vecDot (Y x)) hx
  · exact fun _ _ hy hz c => ⟨fillLpApply_ae_linear B hy hz c, fillLpApply_ae_linear D hy hz c⟩

end IsotropicDrift.Construction

end
