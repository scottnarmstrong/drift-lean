/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Proofs.Fill.MovedHierarchy
public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.FieldPairs
public import IsotropicDrift.Proofs.Fill.ForwardCovariance
public import IsotropicDrift.Proofs.Fill.AdjointCovariance
public import IsotropicDrift.Proofs.Fill.PairingTransport
public import IsotropicDrift.Proofs.Fill.FieldAction
import IsotropicDrift.Proofs.Fill.SobolevCovariance
import IsotropicDrift.Proofs.Fill.HierarchySupport

/-!
# Covariance of `ℒ` and `ℒ*`

The signed-permutation and lattice action transports the operator of a label set to the operator
of the moved set, by uniqueness of the realizing pair on fields of the conjugate exponent.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d}
variable (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)

/-- The inverse of the field action. -/
@[expose] noncomputable def fillUnactVec (Z : Vec d → Vec d) : Vec d → Vec d :=
  fun x => matVecMul O.transpose (Z (fillAction hO z x))

include hO in
theorem actVec_fillUnactVec (Z : Vec d → Vec d) : actVec O z (fillUnactVec hO z Z) = Z := by
  funext y
  obtain ⟨x, rfl⟩ := (fillAction hO z).surjective y
  rw [fillAction_actVec]
  change O *ᵥ (Oᵀ *ᵥ Z (fillAction hO z x)) = _
  rw [Matrix.mulVec_mulVec, show O * Oᵀ = 1 from hO.mul_transpose_self, Matrix.one_mulVec]

include hO in
theorem fillUnactVec_actVec (Y : Vec d → Vec d) : fillUnactVec hO z (actVec O z Y) = Y := by
  funext x
  unfold fillUnactVec
  rw [fillAction_actVec]
  change Oᵀ *ᵥ (O *ᵥ Y x) = _
  rw [Matrix.mulVec_mulVec, show Oᵀ * O = 1 from hO.transpose_mul_self, Matrix.one_mulVec]

theorem fillUnactVec_add_smul (Y W : Vec d → Vec d) (c : ℝ) :
    fillUnactVec hO z (Y + c • W) = fillUnactVec hO z Y + c • fillUnactVec hO z W := by
  funext x
  unfold fillUnactVec
  change Oᵀ *ᵥ (Y (fillAction hO z x) + c • W (fillAction hO z x)) = _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rfl

theorem actVec_add_smul (Y W : Vec d → Vec d) (c : ℝ) :
    actVec O z (Y + c • W) = actVec O z Y + c • actVec O z W := by
  funext x
  change O *ᵥ (Y _ + c • W _) = _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rfl

theorem fillAction_vecLpNorm (U : Set (Vec d)) (p : ℝ≥0∞) (Y : Vec d → Vec d) :
    vecLpNorm p (fillAction hO z '' U) (actVec O z Y) = vecLpNorm p U Y := by
  unfold vecLpNorm
  have hmp := fillAction_measurePreservingOn hO z U
  have hme : MeasurableEmbedding (⇑(fillAction hO z)) :=
    (fillAction hO z).toMeasurableEquiv.measurableEmbedding
  rw [show volume.restrict (fillAction hO z '' U) = volumeOn (fillAction hO z '' U) from rfl,
    ← hmp.map_eq, hme.eLpNorm_map_measure]
  congr 1
  funext x
  change vecEuclideanNorm (actVec O z Y (fillAction hO z x)) = _
  rw [fillAction_actVec, fillAction_norm hO]

theorem fillUnactVec_memLp {U : Set (Vec d)} {p : ℝ≥0∞} {Z : Vec d → Vec d}
    (hZ : VecMemLp p (fillAction hO z '' U) Z) : VecMemLp p U (fillUnactVec hO z Z) := by
  obtain ⟨Y, hY, hYZ⟩ := exists_fillAction_field_symm hO z hZ
  rw [← hYZ, fillUnactVec_actVec hO z]
  exact hY

/-- The operators `ℒ`, `ℒ*` of a label set and the operators of the moved set correspond under the
action on fields. -/
theorem fillField_act (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (Ω : Set (Vec d)), IsOpen Ω → volume Ω ≠ ⊤ → fillBalls (↑I) 9 ⊆ Ω →
        ∀ (O : Mat d), Homogenization.IsSignedPermutationMatrix O → ∀ z : Fin d → ℤ,
          ∀ Y : Vec d → Vec d, VecMemLp (conjExp (4 * d)) Ω Y →
            fillL hd (Label.act O z '' (↑I : Set (Label d))) (actPoint O z '' Ω) (actVec O z Y)
                =ᵐ[volumeOn (actPoint O z '' Ω)] actVec O z (fillL hd (↑I) Ω Y) ∧
              fillLs hd (Label.act O z '' (↑I : Set (Label d))) (actPoint O z '' Ω) (actVec O z Y)
                =ᵐ[volumeOn (actPoint O z '' Ω)] actVec O z (fillLs hd (↑I) Ω Y) := by
  obtain ⟨C₀, hC₀, hPair⟩ := hierarchyFillInterior_pair hd
  apply forFillScales_fillSeparation
    (forFillScales_and (forFillScales_and hPair (fillCutoffSupported_of_scales hd))
      (forFillScales_and (hierarchyFillL2_act hd) (hierarchyFillAdjointL2_act hd)))
  intro _ _ S _ ⟨⟨hP, hSup⟩, hF, hR⟩ n H I hH hI Ω hΩ hfin hballs O hO z Y hY
  have hD' : actPoint O z '' Ω = fillAction hO z '' Ω := by
    congr 1
    funext x
    exact (fillAction_apply hO z x).symm
  have himg : Label.act O z '' (↑I : Set (Label d)) = ↑(I.map (fillLabelEmbedding hO z)) := by
    rw [Finset.coe_map]
    rfl
  rw [himg, hD']
  obtain ⟨L₁, A₁, p₁, _⟩ := hP n H I hH hI Ω hΩ hfin hballs
  obtain ⟨-, hag, ⟨K, hK, hb⟩, hl⟩ := fillFieldPair_choice hd hΩ.measurableSet hfin p₁
  have hnI : ∀ β ∈ I, β.generation ≤ n := fun β h => (hH.1.1 β (hI h)).2.2
  have hnJ : ∀ β ∈ I.map (fillLabelEmbedding hO z), β.generation ≤ n := by
    intro β hβ
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hβ
    exact hnI γ hγ
  have hfin' : volume (fillAction hO z '' Ω) ≠ ⊤ := by
    have he := (fillAction_measurePreserving hO z).measure_preimage_emb
      (fillAction hO z).toMeasurableEquiv.measurableEmbedding (fillAction hO z '' Ω)
    rw [Set.preimage_image_eq _ (fillAction hO z).injective] at he
    exact he ▸ hfin
  have hpair2 : FillFieldPair hd (↑(I.map (fillLabelEmbedding hO z)) : Set (Label d))
      (fillAction hO z '' Ω)
      (fun Y' => actVec O z (fillL hd (↑I) Ω (fillUnactVec hO z Y')))
      (fun Y' => actVec O z (fillLs hd (↑I) Ω (fillUnactVec hO z Y'))) := by
    have hnorm (Y' : Vec d → Vec d) (t : ℝ≥0∞) :
        vecLpNorm t (fillAction hO z '' Ω) Y' = vecLpNorm t Ω (fillUnactVec hO z Y') := by
      conv_lhs => rw [← actVec_fillUnactVec hO z Y']
      exact fillAction_vecLpNorm hO z Ω t _
    have hmoved : FillCutoffSupported
        (↑(I.map (fillLabelEmbedding hO z)) : Set (Label d)) 7 7.8 8 9 := by
      refine hSup n (Label.act O z '' (↑I : Set (Label d))) _
        (fillAction_admissible_finite hO z hH hI I.finite_toSet) ?_
        (Finset.finite_toSet _) 7 7.8 8 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Finset.coe_map]
      exact Subset.rfl
    refine ⟨hmoved, ?_, ⟨K, hK, ?_⟩, ?_⟩
    · intro Y' hY'
      have hu := fillUnactVec_memLp hO z hY'
      have hFa := hF n H I hH hI Ω hballs O hO z (fillUnactVec hO z Y') hu
      have hRa := hR n H I hH hI Ω hfin hballs O hO z (fillUnactVec hO z Y') hu
      rw [actVec_fillUnactVec hO z] at hFa hRa
      rw [fillForwardForm_coe hd _ hnJ, fillReverseForm_coe _ hnJ]
      rw [fillForwardForm_coe hd I hnI, fillReverseForm_coe I hnI] at hag
      refine ⟨EventuallyEq.trans (fillAction_field_ae_congr hO z (hag _ hu).1) (EventuallyEq.symm hFa),
        EventuallyEq.trans (fillAction_field_ae_congr hO z (hag _ hu).2) (EventuallyEq.symm hRa)⟩
    · intro Y' hY'
      have hu := fillUnactVec_memLp hO z hY'
      obtain ⟨⟨m₁, n₁⟩, ⟨m₂, n₂⟩⟩ := hb _ hu
      rw [hnorm Y' _]
      refine ⟨⟨fillAction_memLp_field hO z m₁, ?_⟩, ⟨fillAction_memLp_field hO z m₂, ?_⟩⟩
      · rw [fillAction_vecLpNorm]; exact n₁
      · rw [fillAction_vecLpNorm]; exact n₂
    · intro Y' W' hY' hW' c
      have hu := fillUnactVec_memLp hO z hY'
      have hw := fillUnactVec_memLp hO z hW'
      obtain ⟨l₁, l₂⟩ := hl _ _ hu hw c
      simp only [fillUnactVec_add_smul hO z]
      refine ⟨?_, ?_⟩
      · refine EventuallyEq.trans (fillAction_field_ae_congr hO z l₁) ?_
        rw [actVec_add_smul]
      · refine EventuallyEq.trans (fillAction_field_ae_congr hO z l₂) ?_
        rw [actVec_add_smul]
  have hY' : VecMemLp (conjExp (4 * d)) (fillAction hO z '' Ω) (actVec O z Y) :=
    fillAction_memLp_field hO z hY
  have key := fillFieldPair_unique hd hfin' (fillFieldPair_choice hd ((fillAction hO z).isOpenMap Ω hΩ).measurableSet hfin' hpair2) hpair2 hY'
  rw [fillUnactVec_actVec hO z] at key
  exact key

end IsotropicDrift.Construction

end
