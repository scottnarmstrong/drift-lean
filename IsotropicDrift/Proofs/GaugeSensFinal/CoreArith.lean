/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The arithmetic of the conclusion of the gauge sensitivity lemma

The paper, Section 12: the powers `|Q|^{±1/2}` cancel in the residual term,
and the three families of terms are dominated by `C^{n+1} M² D_P` times the three factors of
`e.lemmaS`.
-/

public section

open scoped ENNReal NNReal

namespace IsotropicDrift.Construction

/-- Triangle inequality for the three parts of the cross identity. -/
theorem ofReal_abs_split (a I₁ I₂ V : ℝ) :
    ENNReal.ofReal |a + 2 * (I₁ + I₂) / V| ≤
      ENNReal.ofReal |a| + 2 * (ENNReal.ofReal |I₁ / V| + ENNReal.ofReal |I₂ / V|) := by
  have h : a + 2 * (I₁ + I₂) / V = a + 2 * (I₁ / V + I₂ / V) := by ring
  rw [h]
  have h1 : |a + 2 * (I₁ / V + I₂ / V)| ≤ |a| + 2 * (|I₁ / V| + |I₂ / V|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num))
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  simp

/-- The factors `|Q|^{±1/2}` of the residual term cancel (Section 12). -/
theorem resid_eq {V : ℝ} (hV : 0 < V) (Cs : ℝ≥0) {K Λ n₀ : ℝ} (hK : 0 ≤ K) (hΛ : 0 ≤ Λ)
    (hn : 0 ≤ n₀) (R : ℝ≥0∞) :
    (ENNReal.ofReal V)⁻¹ * (Cs : ℝ≥0∞) *
        (ENNReal.ofReal (n₀ * Real.sqrt V) + ENNReal.ofReal K * ENNReal.ofReal Λ *
          ENNReal.ofReal (V ^ (1 / 2 : ℝ))) * R * ENNReal.ofReal (n₀ * Real.sqrt V) =
      ENNReal.ofReal (Cs * (n₀ + K * Λ) * n₀) * R := by
  have hs : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hs2 : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV.le
  rw [← Real.sqrt_eq_rpow, ← ENNReal.ofReal_inv_of_pos hV, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (mul_nonneg hK hΛ),
    ← ENNReal.ofReal_add (mul_nonneg hn hs.le) (mul_nonneg (mul_nonneg hK hΛ) hs.le)]
  have : ENNReal.ofReal V⁻¹ * ENNReal.ofReal (Cs : ℝ) *
      ENNReal.ofReal (n₀ * Real.sqrt V + K * Λ * Real.sqrt V) * R *
        ENNReal.ofReal (n₀ * Real.sqrt V) =
      (ENNReal.ofReal V⁻¹ * ENNReal.ofReal (Cs : ℝ) *
      ENNReal.ofReal (n₀ * Real.sqrt V + K * Λ * Real.sqrt V) *
        ENNReal.ofReal (n₀ * Real.sqrt V)) * R := by ring
  rw [this, ← ENNReal.ofReal_mul (inv_nonneg.mpr hV.le), ← ENNReal.ofReal_mul
    (mul_nonneg (inv_nonneg.mpr hV.le) Cs.coe_nonneg),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (inv_nonneg.mpr hV.le) Cs.coe_nonneg)
      (add_nonneg (mul_nonneg hn hs.le) (mul_nonneg (mul_nonneg hK hΛ) hs.le)))]
  have key : V⁻¹ * (Cs : ℝ) * (n₀ * Real.sqrt V + K * Λ * Real.sqrt V) * (n₀ * Real.sqrt V) =
      Cs * (n₀ + K * Λ) * n₀ := by
    have h1 : V⁻¹ * (Real.sqrt V * Real.sqrt V) = 1 := by
      rw [hs2]
      exact inv_mul_cancel₀ hV.ne'
    calc _ = (V⁻¹ * (Real.sqrt V * Real.sqrt V)) * (Cs * (n₀ + K * Λ) * n₀) := by ring
      _ = _ := by rw [h1, one_mul]
  rw [key]

/-- The three families of terms of the conclusion are dominated by `C^{n+1} M² D_P` times the
three factors of `e.lemmaS`. -/
theorem core_arith {V : ℝ} (hV : 0 < V) (Cs : ℝ≥0) {K M lam DP Cn : ℝ} (hK : 1 ≤ K)
    (hM : 1 ≤ M) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hDP : 0 ≤ DP)
    (hCn : 48 * (1 + (Cs : ℝ)) * K ≤ Cn) (TF D1 D2 AB W RG RGχ : ℝ≥0∞)
    (hTF : TF ≤ ENNReal.ofReal (12 * (M * Real.sqrt DP)) *
      ENNReal.ofReal (4 * K * (M * Real.sqrt DP)) * W)
    (hD1 : D1 ≤ ENNReal.ofReal K * ENNReal.ofReal (M * Real.sqrt DP) *
        ENNReal.ofReal (M * Real.sqrt DP) * AB + (ENNReal.ofReal V)⁻¹ * (Cs : ℝ≥0∞) *
        (ENNReal.ofReal (Real.sqrt ((M / lam) * V * DP)) + ENNReal.ofReal K *
          ENNReal.ofReal (M * Real.sqrt DP) * ENNReal.ofReal (V ^ (1 / 2 : ℝ))) * RGχ *
          ENNReal.ofReal (Real.sqrt ((M / lam) * V * DP)))
    (hD2 : D2 ≤ ENNReal.ofReal K * ENNReal.ofReal (M * Real.sqrt DP) *
        ENNReal.ofReal (M * Real.sqrt DP) * AB + (ENNReal.ofReal V)⁻¹ * (Cs : ℝ≥0∞) *
        (ENNReal.ofReal (Real.sqrt ((M / lam) * V * DP)) + ENNReal.ofReal K *
          ENNReal.ofReal (M * Real.sqrt DP) * ENNReal.ofReal (V ^ (1 / 2 : ℝ))) * RG *
          ENNReal.ofReal (Real.sqrt ((M / lam) * V * DP))) :
    TF + 2 * (D1 + D2) ≤ ENNReal.ofReal (Cn * M ^ 2 * DP) *
      (W + AB + ENNReal.ofReal lam⁻¹ * (RG + RGχ)) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hCs0 : (0 : ℝ) ≤ Cs := Cs.coe_nonneg
  have hΛ0 : 0 ≤ M * Real.sqrt DP := mul_nonneg hM0 (Real.sqrt_nonneg _)
  have hΛ2 : (M * Real.sqrt DP) * (M * Real.sqrt DP) = M ^ 2 * DP := by
    rw [show (M * Real.sqrt DP) * (M * Real.sqrt DP) = M ^ 2 * (Real.sqrt DP * Real.sqrt DP) by ring,
      Real.mul_self_sqrt hDP]
  set Λ := M * Real.sqrt DP with hΛdef
  set n₀ := Real.sqrt ((M / lam) * DP) with hn₀
  have hn0 : 0 ≤ n₀ := Real.sqrt_nonneg _
  have hN : Real.sqrt ((M / lam) * V * DP) = n₀ * Real.sqrt V := by
    rw [show (M / lam) * V * DP = ((M / lam) * DP) * V by ring,
      Real.sqrt_mul (mul_nonneg (div_nonneg hM0 hlam.le) hDP)]
  rw [hN] at hD1 hD2
  rw [resid_eq hV Cs hK0 hΛ0 hn0] at hD1 hD2
  -- real inequalities
  have hq : 1 ≤ M / lam := by rw [le_div_iff₀ hlam]; linarith
  have hsq : Real.sqrt (M / lam) ≤ M / lam :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hq]⟩
  have hn₀le : n₀ ≤ (M / lam) * Real.sqrt DP := by
    rw [hn₀, Real.sqrt_mul (div_nonneg hM0 hlam.le)]
    exact mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
  have hnn : n₀ * n₀ = (M / lam) * DP := Real.mul_self_sqrt (mul_nonneg (div_nonneg hM0 hlam.le) hDP)
  have hsD : Real.sqrt DP * Real.sqrt DP = DP := Real.mul_self_sqrt hDP
  have hT1 : n₀ * n₀ ≤ M ^ 2 * DP / lam := by
    rw [hnn, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlam]
    nlinarith only [hM, hDP, mul_nonneg (mul_nonneg (sub_nonneg.2 hM) hM0) hDP]
  have hT2 : Λ * n₀ ≤ M ^ 2 * DP / lam := by
    calc Λ * n₀ ≤ (M * Real.sqrt DP) * ((M / lam) * Real.sqrt DP) :=
          mul_le_mul_of_nonneg_left hn₀le hΛ0
      _ = M ^ 2 * DP / lam := by
          rw [show (M * Real.sqrt DP) * ((M / lam) * Real.sqrt DP) =
            M ^ 2 / lam * (Real.sqrt DP * Real.sqrt DP) by ring, hsD]
          ring
  have hT0 : 0 ≤ M ^ 2 * DP / lam := by positivity
  have hCsK : 0 ≤ (Cs : ℝ) * K := mul_nonneg hCs0 hK0
  have h48 : 48 * K ≤ Cn := by nlinarith only [hCn, hCsK]
  have hres : 2 * (Cs * (n₀ + K * Λ) * n₀) ≤ Cn * M ^ 2 * DP * lam⁻¹ := by
    have h1 : (n₀ + K * Λ) * n₀ ≤ 2 * K * (M ^ 2 * DP / lam) := by
      have : (n₀ + K * Λ) * n₀ = n₀ * n₀ + K * (Λ * n₀) := by ring
      rw [this]
      nlinarith only [hT1, hT2, hK, hT0]
    have h2 : 2 * (Cs * (n₀ + K * Λ) * n₀) ≤ 2 * Cs * (2 * K * (M ^ 2 * DP / lam)) := by
      rw [show 2 * (Cs * (n₀ + K * Λ) * n₀) = 2 * Cs * ((n₀ + K * Λ) * n₀) by ring]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    rw [show 2 * (Cs : ℝ) * (2 * K * (M ^ 2 * DP / lam)) =
      (4 * Cs * K) * (M ^ 2 * DP * lam⁻¹) by ring, show Cn * M ^ 2 * DP * lam⁻¹ =
      Cn * (M ^ 2 * DP * lam⁻¹) by ring]
    have hT0' : 0 ≤ M ^ 2 * DP * lam⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hT0'
    nlinarith only [hCn, hCsK, hK0]
  have hZ1 : 12 * Λ * (4 * K * Λ) ≤ Cn * M ^ 2 * DP := by
    have : 12 * Λ * (4 * K * Λ) = 48 * K * (Λ * Λ) := by ring
    rw [this, hΛ2]
    have hMD : 0 ≤ M ^ 2 * DP := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.2 h48) hMD]
  have hZ2 : 4 * K * (Λ * Λ) ≤ Cn * M ^ 2 * DP := by
    rw [hΛ2]
    have hMD : 0 ≤ M ^ 2 * DP := by positivity
    have h4 : 4 * K ≤ Cn := by linarith only [h48, hK0]
    nlinarith only [mul_nonneg (sub_nonneg.2 h4) hMD]
  have hZ0 : 0 ≤ Cn * M ^ 2 * DP := by
    have : 0 ≤ Cn := by nlinarith only [h48, hK]
    positivity
  have hW : ENNReal.ofReal (12 * Λ) * ENNReal.ofReal (4 * K * Λ) ≤ ENNReal.ofReal (Cn * M ^ 2 * DP) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hZ1
  have hKΛΛ : 0 ≤ K * Λ * Λ := mul_nonneg (mul_nonneg hK0 hΛ0) hΛ0
  have hrepl : ENNReal.ofReal K * ENNReal.ofReal Λ * ENNReal.ofReal Λ = ENNReal.ofReal (K * Λ * Λ) := by
    rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (mul_nonneg hK0 hΛ0)]
  have ha : 2 * ENNReal.ofReal (K * Λ * Λ) + 2 * ENNReal.ofReal (K * Λ * Λ) ≤
      ENNReal.ofReal (Cn * M ^ 2 * DP) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith only [hZ2, hKΛΛ]
  have hc0 : 0 ≤ (Cs : ℝ) * (n₀ + K * Λ) * n₀ := by positivity
  have hr : 2 * ENNReal.ofReal ((Cs : ℝ) * (n₀ + K * Λ) * n₀) ≤
      ENNReal.ofReal (Cn * M ^ 2 * DP) * ENNReal.ofReal lam⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hZ0]
    exact ENNReal.ofReal_le_ofReal hres
  rw [hrepl] at hD1 hD2
  calc TF + 2 * (D1 + D2) ≤ ENNReal.ofReal (12 * Λ) * ENNReal.ofReal (4 * K * Λ) * W +
        2 * ((ENNReal.ofReal (K * Λ * Λ) * AB +
            ENNReal.ofReal ((Cs : ℝ) * (n₀ + K * Λ) * n₀) * RGχ) +
          (ENNReal.ofReal (K * Λ * Λ) * AB +
            ENNReal.ofReal ((Cs : ℝ) * (n₀ + K * Λ) * n₀) * RG)) :=
        add_le_add hTF (mul_le_mul_right (add_le_add hD1 hD2) 2)
    _ = ENNReal.ofReal (12 * Λ) * ENNReal.ofReal (4 * K * Λ) * W +
        (2 * ENNReal.ofReal (K * Λ * Λ) + 2 * ENNReal.ofReal (K * Λ * Λ)) * AB +
        2 * ENNReal.ofReal ((Cs : ℝ) * (n₀ + K * Λ) * n₀) * RGχ +
        2 * ENNReal.ofReal ((Cs : ℝ) * (n₀ + K * Λ) * n₀) * RG := by ring
    _ ≤ ENNReal.ofReal (Cn * M ^ 2 * DP) * W + ENNReal.ofReal (Cn * M ^ 2 * DP) * AB +
        ENNReal.ofReal (Cn * M ^ 2 * DP) * ENNReal.ofReal lam⁻¹ * RGχ +
        ENNReal.ofReal (Cn * M ^ 2 * DP) * ENNReal.ofReal lam⁻¹ * RG :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_left hW W) (mul_le_mul_left ha AB))
          (mul_le_mul_left hr RGχ)) (mul_le_mul_left hr RG)
    _ = _ := by ring

end IsotropicDrift.Construction

end
