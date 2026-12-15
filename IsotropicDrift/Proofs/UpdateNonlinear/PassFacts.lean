/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.MatNorm
public import IsotropicDrift.Proofs.UpdateNonlinear.PassConv

/-!
# The facts of `l.patch`(b) at a passing hole, from the norm bounds (Section 11)

`facts_of_norm_bounds`: the bounds `‖w‖_∞ ≤ ‖u - 1‖_∞ ≤ 2 C_d r^{2δ₁} R^{1/2} ‖v‖_{L^{2d}(D)}` and
`|P| ≤ 2^{C(n+10)²} r^{2δ₁} R^{1/2} ‖v‖_{L^{2d}(D)}` of `l.patch`(b), together with
`r^{2δ₁} R^{1/2} ‖v‖ ≤ ω_d^{1/(2d)} r^{-1.9τ} ε_n` and the scale absorption, give `|w| ≤ e` and
`|P| ≤ e` with `e = r^{-τ} M`. `pass_real` is the arithmetic.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The arithmetic of the absorption. With `T ≤ K Y ε`, `c = 2 C_d K`, and
`(2 + 2^E) c Y ε ≤ e < 1`: `C_d T < 1/2`, `2 C_d T ≤ e`, `2^E T ≤ e`. -/
theorem pass_real {cD K Y ε T E e : ℝ} (hcD : 1 ≤ cD) (hK : 0 ≤ K) (hY : 0 ≤ Y) (hε : 0 ≤ ε)
    (hT : T ≤ K * Y * ε) (hE : 0 ≤ E)
    (hnum : (2 + E) * (2 * cD * K) * Y * ε ≤ e) (he : e < 1) :
    cD * T < 1 / 2 ∧ 2 * cD * T ≤ e ∧ E * T ≤ e := by
  have hKYe : 0 ≤ K * Y * ε := by positivity
  have h1 : cD * T ≤ cD * (K * Y * ε) := mul_le_mul_of_nonneg_left hT (by linarith only [hcD])
  have hpos : 0 ≤ cD * (K * Y * ε) := by positivity
  have hnum' : (2 + E) * (2 * (cD * (K * Y * ε))) ≤ e := by
    calc (2 + E) * (2 * (cD * (K * Y * ε))) = (2 + E) * (2 * cD * K) * Y * ε := by ring
      _ ≤ e := hnum
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [h1, hpos, hnum', he, hE]
  · nlinarith only [h1, hpos, hnum', hE]
  · have : E * T ≤ E * (cD * (K * Y * ε)) :=
      mul_le_mul_of_nonneg_left (hT.trans (le_mul_of_one_le_left hKYe hcD)) hE
    nlinarith only [this, hpos, hnum', hE]

theorem facts_of_norm_bounds {W : PDE.Vec d → ℝ} {P : PDE.Vec d → PDE.Mat d}
    {μB : Measure (PDE.Vec d)} {u1 : PDE.Vec d → ℝ} {S : Set (PDE.Vec d)} {V : ℝ≥0∞}
    {R cD rr E e : ℝ} (hR : 0 < R) (hV : V ≠ ⊤) (he0 : 0 ≤ e)
    (hW : eLpNorm W ⊤ volume ≤ eLpNorm u1 ⊤ μB)
    (hU : ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm u1 ⊤ μB ≤
      ENNReal.ofReal (2 * cD * rr) * V)
    (hP : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ S →
      ENNReal.ofReal (matNorm (P x)) ≤ ENNReal.ofReal (E * rr * R ^ (1 / 2 : ℝ)) * V)
    (hcD : 0 ≤ cD) (hrr : 0 ≤ rr) (hE : 0 ≤ E)
    (hw : 2 * cD * (rr * R ^ (1 / 2 : ℝ) * V.toReal) ≤ e)
    (hp : E * (rr * R ^ (1 / 2 : ℝ) * V.toReal) ≤ e) :
    (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), |W x| ≤ e) ∧
      ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ S → OpNormLe (P x) e := by
  have hRp : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR _
  have hVr : V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hV).symm
  have hcancel : ENNReal.ofReal (R ^ (1 / 2 : ℝ)) * ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul hRp.le, ← Real.rpow_add hR]
    norm_num
  have hU' : eLpNorm u1 ⊤ μB ≤ ENNReal.ofReal (R ^ (1 / 2 : ℝ) * (2 * cD * rr)) * V := by
    calc eLpNorm u1 ⊤ μB
        = ENNReal.ofReal (R ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm u1 ⊤ μB) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ENNReal.ofReal (R ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (2 * cD * rr) * V) := by gcongr
      _ = ENNReal.ofReal (R ^ (1 / 2 : ℝ) * (2 * cD * rr)) * V := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hRp.le]
  refine ⟨?_, ?_⟩
  · have h1 : eLpNorm W ⊤ volume ≤ ENNReal.ofReal e := by
      refine hW.trans (hU'.trans ?_)
      rw [hVr, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith only [hw, hRp]
    replace h1 := eLpNormEssSup_le_eLpNorm_top.trans h1
    have h2 := enorm_ae_le_eLpNormEssSup W volume
    filter_upwards [h2] with x hx
    have := hx.trans h1
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff he0] at this
    simpa using this
  · filter_upwards [hP] with x hx hxS
    refine OpNormLe.of_matNorm_le ?_
    have := (hx hxS)
    rw [hVr, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    linarith only [this, hp]

end IsotropicDrift.Construction

end
