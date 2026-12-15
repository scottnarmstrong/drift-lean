/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import IsotropicDrift.Proofs.Dirichlet.Assemble
import IsotropicDrift.Proofs.Dirichlet.Combine

/-!
# The real inequality behind `t.dirichlet`

The paper, Section 15: the comparison, drift and density
bounds combine into one inequality `‖u - w‖ ≤ |U|^{1/2} R θ (a₀ + R A₂ + R^{1+s} H)`.
All quantities are real numbers, so that this step is independent of the setting.
-/

public section

namespace IsotropicDrift.Proofs.Dirichlet

/-- The combination of the comparison bounds, for real data. -/
theorem total_real (d : ℕ) (hd : 3 ≤ d) (Cd Ce Cg Cas : ℝ) (hCd : 0 ≤ Cd) (hCe : 0 ≤ Ce)
    (hCg : 0 ≤ Cg) (hCas : 0 ≤ Cas) :
    ∃ Cad : ℝ, 0 ≤ Cad ∧ ∀ {N Dr R M k τ a0 Gn Fn Γ rs Y Ve Sf A2 Hr T1 μL μs Rp ρbar Θ : ℝ},
      1 ≤ R → 1 ≤ M → 0 < τ → τ ≤ 1 → 0 ≤ k → 0 ≤ a0 → 0 ≤ Gn → 0 ≤ Fn → 0 ≤ Γ → 0 ≤ Y →
      0 ≤ Ve → 0 ≤ A2 → 0 ≤ Hr → 0 ≤ T1 → 0 ≤ μL → 0 ≤ μs → 0 ≤ Rp → 0 ≤ ρbar → ρbar ≤ 2 →
      rs = 4 * Real.sqrt d * R ^ (1 - τ / 8) →
      Fn = ρbar * (R ^ ((d : ℝ) / 2) * A2) →
      Gn ≤ Cg * M * R ^ ((d : ℝ) / 2) * a0 → Γ ≤ Cg * R * a0 →
      Ve ≤ Ce * M * (Gn + R * Fn) →
      N ≤ Dr + Cas * M ^ 3 * R ^ ((d : ℝ) / 2) * R *
        (a0 + R * (Fn / R ^ ((d : ℝ) / 2))) * T1 →
      Dr ≤ Cd * M ^ 2 * R * Y * Ve + Cd * M * R * Sf +
        Cd * M * R * Real.sqrt k * rs ^ ((d : ℝ) / 2 - 1) * Γ →
      (Sf = 0 ∨ Sf = Cd * M * R * (μL * (R ^ ((d : ℝ) / 2) * A2) +
        μs * (Rp * Hr) * R ^ ((d : ℝ) / 2))) →
      M ^ 4 * (2 * Cas * T1 + 2 * Cad * Y + Cad * (Real.sqrt k * R ^ (-(τ / 16))) +
        Cd ^ 2 * μL + Cd ^ 2 * μs) ≤ Θ →
      N ≤ R ^ ((d : ℝ) / 2) * R * Θ * (a0 + R * A2 + Rp * R * Hr) := by
  obtain ⟨Cad, hCad, hAd⟩ := assemble_drift d hd Cd Ce Cg Cg hCd hCe hCg hCg
  refine ⟨Cad, hCad, ?_⟩
  intro N Dr R M k τ a0 Gn Fn Γ rs Y Ve Sf A2 Hr T1 μL μs Rp ρbar Θ hR hM hτ hτ1 hk ha0 hGn0 hFn0
    hΓ0 hY hVe0 hA2 hHr hT1 hμL hμs hRp hρ0 hρ2 hrs hFn hGn hΓ hVe hN hDr hSf hΘ
  have hVV : 0 < R ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _
  have haF0 : 0 ≤ Fn / R ^ ((d : ℝ) / 2) := div_nonneg hFn0 hVV.le
  have haF : Fn / R ^ ((d : ℝ) / 2) ≤ 2 * A2 := by
    have h2 : Fn / R ^ ((d : ℝ) / 2) = ρbar * A2 := by
      rw [hFn]; field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right hρ2 hA2
  have hAd' := hAd (R := R) (M := M) (k := k) (τ := τ) (a0 := a0)
    (aF := Fn / R ^ ((d : ℝ) / 2)) (Gn := Gn) (Fn := Fn) (D := Gn + R * Fn) (Γ := Γ) (rs := rs)
    (ϑ := Y) (Ve := Ve) (Dr := Dr) (Sf := Sf) hR hM hτ hτ1 hk ha0 haF0 hGn0 hFn0 rfl hrs hY hVe0
    hGn (by rw [mul_div_cancel₀ _ hVV.ne']) hΓ0 hΓ hVe hDr
  exact combine_final (Cas := Cas) (Cad := Cad) (Cd := Cd) (Θ := Θ) (T1 := T1) (Y := Y)
    (kt := Real.sqrt k * R ^ (-(τ / 16))) (μL := μL) (μs := μs) (Rp := Rp) (Hr := Hr)
    (A2 := A2) (aF := Fn / R ^ ((d : ℝ) / 2)) hM hR hVV ha0 haF0 hA2 hHr hCas hCad hT1 hY
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hR) _)) hμL hμs hRp
    haF hN (hAd'.trans_eq (by ring))
    (source_term_bound hVV.le hA2 hHr hμL hμs hRp hSf) hΘ

end IsotropicDrift.Proofs.Dirichlet
