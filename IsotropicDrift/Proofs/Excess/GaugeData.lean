/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Foundations.Gauge.Change
import IsotropicDrift.Foundations.RunObligations.InstallSobolev

/-! # The change of gauge used on the unchanged material (Section 12) -/

public section

open MeasureTheory Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem w1pLoc_of_continuous {p : ℝ≥0∞} {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hw : HasWeakGradientOn univ f Df)
    (hD : ∀ K : Set (Vec d), Bornology.IsBounded K → ∀ i, MemLp (fun x => Df x i) p
      (volume.restrict K)) (V : Set (Vec d)) : W1pLoc V p f := by
  intro U hU hUc _
  have hUbd : Bornology.IsBounded U := hUc.isBounded.subset subset_closure
  let v : W1pFunction U p :=
    installSobolevOn hUc hf.continuousOn (hw.restrict hU (subset_univ _)) (hD U hUbd)
  exact ⟨v, Filter.Eventually.of_forall (congrFun (installSobolevOn_toFun ..))⟩

private theorem w1pLocOn_of_weakGradient {p : ℝ≥0∞} {V : Set (Vec d)} (hV : IsOpen V)
    {f : Vec d → ℝ} {Df : Vec d → Vec d} (hf : W1pLoc V p f)
    (hw : HasWeakGradientOn V f Df) (hD : ∀ i, MemLpLocOn V p (fun x => Df x i)) :
    IsW1pLocOn V p f Df :=
  ⟨hw, fun K hK hKV => ⟨W1pLoc.memLpLocOn hV hf K hK hKV, fun i => hD i K hK hKV⟩⟩

private theorem skew_coordinates {h : Mat d} (hk : hᵀ = -h) (i j : Fin d) :
    h i j = -h j i :=
  congr_fun (congr_fun hk j) i

/-- Section 12, with the representative-level fields of the run and the two cube coefficients
identified with their stage coefficients on (D_0). -/
theorem exists_gauge_derivatives_on_eqOn_coeff {V : Set (Vec d)} (hV : IsOpen V)
    (hd : 3 ≤ d) (stPlus stMinus : State d) (hrepPlus : stPlus.fields.IsRepresentative)
    (hrepMinus : stMinus.fields.IsRepresentative)
    (hposPlus : ∀ x ∈ V, 0 < stPlus.fields.rho x) (hposMinus : ∀ x ∈ V, 0 < stMinus.fields.rho x)
    (hskewPlus : ∀ x ∈ V, (stPlus.fields.h x)ᵀ = -stPlus.fields.h x)
    (hskewMinus : ∀ x ∈ V, (stMinus.fields.h x)ᵀ = -stMinus.fields.h x)
    (ω : Realization d) (mPlus mMinus : ℕ) {aplus aminus : Vec d → Mat d}
    (haPlus : EqOn aplus (stPlus.coeff ω) V) (haMinus : EqOn aminus (stMinus.coeff ω) V) :
    let χ : Vec d → ℝ := fun x => stPlus.fields.rho x / stMinus.fields.rho x
    let j : Vec d → Mat d := fun x => stPlus.fields.h x - χ x • stMinus.fields.h x
    ∃ (Dχ : Vec d → Vec d) (Dj : Fin d → Fin d → Vec d → Vec d),
      IsW1pLocOn V (2 * d : ℕ) χ Dχ ∧
      (∀ i k, IsW1pLocOn V (2 * d : ℕ) (fun x => j x i k) (Dj i k)) ∧
      (∀ᵐ x ∂volume.restrict V, 0 < χ x ∧ (j x)ᵀ = -j x ∧ aplus x = χ x • aminus x - j x) ∧
      ∀ᵐ x ∂volume.restrict V,
        (fun k => matVecMul (aminus x)ᵀ (Dχ x) k - ∑ i, Dj i k x i) =
          stPlus.residual ω mPlus x - χ x • stMinus.residual ω mMinus x -
            stPlus.fields.rho x • (ω.b mPlus x - ω.b mMinus x) := by
  intro χ j
  have hexp : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ENNReal.ofReal_natCast]
  have hρ (st : State d) (hrep : st.fields.IsRepresentative) :
      W1pLoc V (ENNReal.ofReal (2 * d)) st.fields.rho := by
    rw [hexp]
    exact w1pLoc_of_continuous hrep.1 hrep.2.2.1 (fun K hK => (hrep.2.2.2.2 K hK).1) V
  have hh (st : State d) (hrep : st.fields.IsRepresentative) (i k : Fin d) :
      W1pLoc V (ENNReal.ofReal (2 * d)) (fun x => st.fields.h x i k) := by
    rw [hexp]
    exact w1pLoc_of_continuous ((continuous_apply k).comp ((continuous_apply i).comp hrep.2.1))
      (hrep.2.2.2.1 i k) (fun K hK => (hrep.2.2.2.2 K hK).2 i k) V
  have hDr (st : State d) (hrep : st.fields.IsRepresentative) (i : Fin d) :
      MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => st.fields.drho x i) := by
    rw [hexp]
    exact fun K hK _ => (hrep.2.2.2.2 K hK.isBounded).1 i
  have hDh (st : State d) (hrep : st.fields.IsRepresentative) (i k l : Fin d) :
      MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => st.fields.dh i k x l) := by
    rw [hexp]
    exact fun K hK _ => (hrep.2.2.2.2 K hK.isBounded).2 i k l
  obtain ⟨Dχ, Dj, hχ, hwχ, hDχ, hj, hwj, hDj, hjs, hident⟩ :=
    gauge_change (a := ω.a) (bp := ω.b mPlus) (bm := ω.b mMinus) hd hV
      (hρ stPlus hrepPlus) (hρ stMinus hrepMinus)
      (hrepPlus.2.2.1.restrict hV (subset_univ _)) (hrepMinus.2.2.1.restrict hV (subset_univ _))
      (hDr stPlus hrepPlus) (hDr stMinus hrepMinus) hrepMinus.1.continuousOn hposMinus
      (hh stPlus hrepPlus) (hh stMinus hrepMinus)
      (fun i k => (hrepPlus.2.2.2.1 i k).restrict hV (subset_univ _))
      (fun i k => (hrepMinus.2.2.2.1 i k).restrict hV (subset_univ _))
      (hDh stPlus hrepPlus) (hDh stMinus hrepMinus)
      (fun x hx => skew_coordinates (hskewPlus x hx))
      (fun x hx => skew_coordinates (hskewMinus x hx))
  rw [hexp] at hχ hDχ hj hDj
  refine ⟨Dχ, Dj, w1pLocOn_of_weakGradient hV hχ hwχ hDχ,
    fun i k => w1pLocOn_of_weakGradient hV (hj i k) (hwj i k) (hDj i k), ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hV.measurableSet, hident] with x hx h
    refine ⟨div_pos (hposPlus x hx) (hposMinus x hx), ?_, ?_⟩
    · ext i k
      exact hjs x hx k i
    · rw [haPlus hx, haMinus hx]
      exact h.1
  · filter_upwards [ae_restrict_mem hV.measurableSet, hident] with x hx h
    ext k
    rw [haMinus hx]
    exact h.2 k

end IsotropicDrift.Construction

end
