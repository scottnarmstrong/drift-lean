/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.TransposeSupport
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Interior support on the full Hölder domains

The interior support statements at the lower exponent follow from
square-integrable support and the two extended adjoint pairings.
-/

public section

open Set Filter MeasureTheory PDE PDE.DGNM
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U E G : Set (Vec d)}

/-- Both maps vanish on the small holes and kill data supported there.
The forward map preserves the input away from the update region. -/
theorem fillInterior_support_of_pairs (hfin : volume U ≠ ⊤)
    {p q : ℝ} (hpq : q.HolderConjugate p) (hp2 : 2 ≤ p)
    (hE : MeasurableSet E) (hG : MeasurableSet G)
    {L A : (Vec d → Vec d) → Vec d → Vec d}
    (hM₂ : ∀ Y, VecMemLp 2 U Y → VecMemLp 2 U (L Y) ∧ VecMemLp 2 U (A Y))
    (hMₚ : ∀ Y, VecMemLp (ENNReal.ofReal p) U Y →
      VecMemLp (ENNReal.ofReal p) U (L Y) ∧ VecMemLp (ENNReal.ofReal p) U (A Y))
    (hMᵩ : ∀ Y, VecMemLp (ENNReal.ofReal q) U Y →
      VecMemLp (ENNReal.ofReal q) U (L Y) ∧ VecMemLp (ENNReal.ofReal q) U (A Y))
    (hPair₂ : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z →
      (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (A Z x))
    (hPair : ∀ Y Z, VecMemLp (ENNReal.ofReal q) U Y → VecMemLp (ENNReal.ofReal p) U Z →
      (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (A Z x))
    (hPair' : ∀ Y Z, VecMemLp (ENNReal.ofReal q) U Y → VecMemLp (ENNReal.ofReal p) U Z →
      (∫ x in U, vecDot (A Y x) (Z x)) = ∫ x in U, vecDot (Y x) (L Z x))
    (hSupport : ∀ Y, VecMemLp 2 U Y →
      (∀ᵐ x ∂volumeOn U, x ∈ G → L Y x = Y x) ∧
      (∀ᵐ x ∂volumeOn U, x ∈ E → L Y x = 0) ∧
      ((∀ᵐ x ∂volumeOn U, x ∉ E → Y x = 0) → L Y =ᵐ[volumeOn U] 0)) :
    ∀ Y, VecMemLp (ENNReal.ofReal q) U Y →
      (∀ᵐ x ∂volumeOn U, x ∈ G → L Y x = Y x) ∧
      (∀ᵐ x ∂volumeOn U, x ∈ E → L Y x = 0 ∧ A Y x = 0) ∧
      ((∀ᵐ x ∂volumeOn U, x ∉ E → Y x = 0) →
        L Y =ᵐ[volumeOn U] 0 ∧ A Y =ᵐ[volumeOn U] 0) := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  have hp2' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp2
  have h2 {Z : Vec d → Vec d} (hz : VecMemLp (ENNReal.ofReal p) U Z) : VecMemLp 2 U Z :=
    fun i => (hz i).mono_exponent hp2'
  have h₂ : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have he2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hP (Y Z : Vec d → Vec d) :
      (∫ x in U, vecDot (Y x) (Z x)) = ∫ x in U, vecDot (Z x) (Y x) :=
    integral_congr_ae (Eventually.of_forall fun _ => vecDot_comm _ _)
  have hAG (Z : Vec d → Vec d) (hz : VecMemLp 2 U Z)
      (hs : ∀ᵐ x ∂volumeOn U, x ∉ G → Z x = 0) : A Z =ᵐ[volumeOn U] Z := by
    apply fill_l2_ae_eq_of_pairings (hM₂ Z hz).2 hz
    intro W hw
    rw [hP (A Z) W, ← hPair₂ W Z hw hz, hP Z W]
    apply integral_congr_ae
    filter_upwards [hs, (hSupport W hw).1] with x hx hW
    by_cases h : x ∈ G
    · rw [hW h]
    · rw [hx h, vecDot_zero_right, vecDot_zero_right]
  have hAk (Z : Vec d → Vec d) (hz : VecMemLp 2 U Z)
      (hs : ∀ᵐ x ∂volumeOn U, x ∉ E → Z x = 0) : A Z =ᵐ[volumeOn U] 0 := by
    have hz' : VecMemLp (ENNReal.ofReal 2) U Z := he2 ▸ hz
    have hAz' : VecMemLp (ENNReal.ofReal 2) U (A Z) := he2 ▸ (hM₂ Z hz).2
    have h := fill_ae_eq_smul_of_transpose_on h₂ (E := E) (L := A) (R := L) 0 hz' hAz'
      (fun W hw => by
        rw [he2] at hw
        rw [hP (A Z) W, ← hPair₂ W Z hw hz, hP (L W) Z])
      (fun W hw => by rw [he2] at hw ⊢; exact (hM₂ W hw).1)
      (fun W hw => by
        rw [he2] at hw
        simpa only [zero_smul] using (hSupport W hw).2.1) hs
    simpa only [zero_smul] using h
  have hAE (Z : Vec d → Vec d) (hz : VecMemLp 2 U Z) :
      ∀ᵐ x ∂volumeOn U, x ∈ E → A Z x = 0 := by
    have hz' : VecMemLp (ENNReal.ofReal 2) U Z := he2 ▸ hz
    have hAz' : VecMemLp (ENNReal.ofReal 2) U (A Z) := he2 ▸ (hM₂ Z hz).2
    have h := fill_ae_eq_smul_on_of_transpose h₂ hE (L := A) (R := L) 0 hz' hAz'
      (fun W hw => by
        rw [he2] at hw
        rw [hP (A Z) W, ← hPair₂ W Z hw hz, hP (L W) Z])
      (fun W hw hs => by
        rw [he2] at hw
        simpa only [zero_smul] using (hSupport W hw).2.2 hs)
    simpa only [zero_smul] using h
  intro Y hy
  obtain ⟨hl, ha⟩ := hMᵩ Y hy
  have hOff := fill_ae_eq_smul_on_of_transpose hpq hG 1 hy hl (fun Z hz => hPair Y Z hy hz)
    (fun Z hz hs => by simpa only [one_smul] using hAG Z (h2 hz) hs)
  have hL0 := fill_ae_eq_smul_on_of_transpose hpq hE 0 hy hl (fun Z hz => hPair Y Z hy hz)
    (fun Z hz hs => by simpa only [zero_smul] using hAk Z (h2 hz) hs)
  have hA0 := fill_ae_eq_smul_on_of_transpose hpq hE 0 hy ha (fun Z hz => hPair' Y Z hy hz)
    (fun Z hz hs => by simpa only [zero_smul] using (hSupport Z (h2 hz)).2.2 hs)
  refine ⟨by simpa only [one_smul] using hOff, ?_, ?_⟩
  · filter_upwards [hL0, hA0] with x hx hx' he
    simpa only [zero_smul] using And.intro (hx he) (hx' he)
  · intro hs
    have hKillL := fill_ae_eq_smul_of_transpose_on hpq 0 hy hl (fun Z hz => hPair Y Z hy hz)
      (fun Z hz => (hMₚ Z hz).2) (fun Z hz => by simpa only [zero_smul] using hAE Z (h2 hz)) hs
    have hKillA := fill_ae_eq_smul_of_transpose_on hpq 0 hy ha (fun Z hz => hPair' Y Z hy hz)
      (fun Z hz => (hMₚ Z hz).1) (fun Z hz => by simpa only [zero_smul] using (hSupport Z (h2 hz)).2.1) hs
    simpa only [zero_smul] using And.intro hKillL hKillA

end IsotropicDrift.Construction

end
