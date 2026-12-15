/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ForwardCovariance
public import IsotropicDrift.Proofs.Fill.HierarchyAdjointLp
public import IsotropicDrift.Proofs.Fill.MovedHierarchy
import IsotropicDrift.Proofs.Fill.PairingTransport
import IsotropicDrift.Proofs.Fill.HierarchySupport

/-!
# Covariance of the reverse field composition

Changing variables in the forward pairing identifies the transformed
reverse composition on all square-integrable inputs.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fill_adjoint_pair_comm {U : Set (Vec d)} {L R : (Vec d → Vec d) → Vec d → Vec d}
    (h : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z →
      (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (R Z x))
    (Y Z : Vec d → Vec d) (hY : VecMemLp 2 U Y) (hZ : VecMemLp 2 U Z) :
    (∫ x in U, vecDot (R Y x) (Z x)) = ∫ x in U, vecDot (Y x) (L Z x) := calc
  _ = ∫ x in U, vecDot (Z x) (R Y x) :=
    integral_congr_ae (Eventually.of_forall fun _ => vecDot_comm _ _)
  _ = ∫ x in U, vecDot (L Z x) (Y x) := (h Z Y hZ hY).symm
  _ = _ := integral_congr_ae (Eventually.of_forall fun _ => vecDot_comm _ _)

/-- The square-integrable reverse fill commutes with signed permutations
and lattice translations. -/
theorem hierarchyFillAdjointL2_act (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (U : Set (Vec d)), volume U ≠ ⊤ → fillBalls (↑I) 9 ⊆ U →
      ∀ (O : Mat d) (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ),
        let e := fillAction hO z
        let J := I.map (fillLabelEmbedding hO z)
        let R := fun K : Finset (Label d) => fillAdjointThrough K
          (hierarchyFillAdjointStep K 7 7.8 8 9) (n + 1)
        ∀ Y : Vec d → Vec d, VecMemLp 2 U Y →
          R J (actVec O z Y) =ᵐ[volumeOn (e '' U)] actVec O z (R I Y) := by
  obtain ⟨_, _, hBoth⟩ := hierarchyFillAdjoint_through_high_norm hd (p := 2) le_rfl
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  apply forFillScales_fillSeparation (forFillScales_and (hierarchyFillL2_act hd) hBoth)
  intro _ _ _ _ ⟨hF, hA⟩ n H I hH hI U hfin hballs O hO z e J R Y hY
  have hJ : (↑J : Set (Label d)) = Label.act O z '' (↑I : Set (Label d)) := by
    rw [Finset.coe_map]
    rfl
  have hMove : IsAdmissibleHierarchy _ n (↑J : Set (Label d)) :=
    hJ.symm ▸ fillAction_admissible_finite hO z hH hI I.finite_toSet
  have hb' : fillBalls (↑J) 9 ⊆ e '' U := by
    rw [hJ, ← fillAction_fillBalls hO z]
    exact image_mono hballs
  have hf' : volume (e '' U) ≠ ⊤ := by
    have he := (fillAction_measurePreserving hO z).measure_preimage_emb
      (fillAction hO z).toMeasurableEquiv.measurableEmbedding (e '' U)
    rw [Set.preimage_image_eq _ e.injective] at he
    exact he ▸ hfin
  obtain ⟨hP, hM⟩ := hA n H I hH hI U hballs hfin
  obtain ⟨hP', hM'⟩ := hA n (↑J : Set (Label d)) J hMove subset_rfl (e '' U) hb' hf'
  have hy' := fillAction_memLp_field hO z hY
  have hm : VecMemLp 2 U (R I Y) := by
    simpa only [ENNReal.ofReal_ofNat] using (hM (n + 1) Y (by simpa only [ENNReal.ofReal_ofNat] using hY)).1
  have hm' : VecMemLp 2 (e '' U) (R J (actVec O z Y)) := by
    simpa only [ENNReal.ofReal_ofNat] using (hM' (n + 1) (actVec O z Y)
      (by simpa only [ENNReal.ofReal_ofNat] using hy')).1
  apply fill_l2_ae_eq_of_pairings hm' (fillAction_memLp_field hO z hm)
  intro W hW
  obtain ⟨Z, hZ, rfl⟩ := exists_fillAction_field_symm hO z hW
  let L := fun K : Finset (Label d) => hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) K
    (by norm_num) (by norm_num) 7.8 8 n (fun _ => none)
  have he : L J (actVec O z Z) =ᵐ[volumeOn (e '' U)] actVec O z (L I Z) :=
    hF n H I hH hI U hballs O hO z Z hZ
  calc
    _ = ∫ x in e '' U, vecDot (actVec O z Y x) (L J (actVec O z Z) x) :=
      fill_adjoint_pair_comm (hP' (n + 1)) _ _ hy' (fillAction_memLp_field hO z hZ)
    _ = ∫ x in e '' U, vecDot (actVec O z Y x) (actVec O z (L I Z) x) :=
      integral_congr_ae (he.mono fun x hx => congrArg (vecDot (actVec O z Y x)) hx)
    _ = ∫ x in U, vecDot (Y x) (L I Z x) := fillAction_pair hO z U Y (L I Z)
    _ = ∫ x in U, vecDot (R I Y x) (Z x) := (fill_adjoint_pair_comm (hP (n + 1)) _ _ hY hZ).symm
    _ = _ := (fillAction_pair hO z U (R I Y) Z).symm

end IsotropicDrift.Construction

end
