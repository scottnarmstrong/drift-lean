/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.ConstitutiveCore.FilledPoincare
import PDEFoundation.Euler.L2Limit

/-!
# Estimating the source pairing

The test function's full gradient costs only a component radius, so the
source term has length (l + u_* lambda_*^{-1/2})
(Section 11).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

/-- The one-cube source estimate with unnormalized norms. The two gradient
bounds are the full and exterior minimizer estimates of Section 11. -/
theorem exists_source_pairing_le (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : KitConstants d} {p : ConstructionParams d} {N : ℕ}
        {H : Set (Label d)} {kit : Kit d},
        κ.Standing p → FillIISpec κ p kit.fillComp → IsAdmissibleHierarchy p.S N H →
        ∀ {g : ℝ}, 0 ≤ g → g ≤ 1 / 100 →
        (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
          cRad d * β.radius ≤ g * (cRad d * γ.radius)) →
        ∀ (x : Vec d) {l lam : ℝ}, 0 < l → 0 < lam →
        let Q := cube x l
        let u := uStar H Q
        u ≤ l →
        ∀ w : H10Function Q, ∀ {A : ℝ}, 0 ≤ A →
        (vecLpNorm 2 (Q \ fillBalls H 3.20) w.grad).toReal ≤ A →
        (vecLpNorm 2 Q w.grad).toReal ≤ lam ^ (-(1 / 2 : ℝ)) * A →
        ∀ F : Vec d → ℝ, MemLp F 2 (volume.restrict Q) →
        |∫ y in Q, F y * w.toFun y| ≤
          (2 * C) * (κ.C ^ (N + 1) + 1) * (l + u * lam ^ (-(1 / 2 : ℝ))) *
            A * (eLpNorm F 2 (volume.restrict Q)).toReal := by
  obtain ⟨C, hC, hP⟩ := exists_filled_poincare hd
  refine ⟨C, hC, ?_⟩
  intro κ p N H kit hstand hfill hH g hg hg' hgap x l lam hl hlam Q u hu w A hA hExt hFull F hF
  let K := κ.C ^ (N + 1) + 1
  let a := lam ^ (-(1 / 2 : ℝ))
  have hK : 1 ≤ K := le_add_of_nonneg_left (pow_nonneg (zero_le_one.trans κ.one_le_C) _)
  have ha : 0 ≤ a := Real.rpow_nonneg hlam.le _
  have hu₀ : 0 ≤ u := uStar_nonneg hH
  have h₁ : (l + u) * K * (vecLpNorm 2 (Q \ fillBalls H 3.20) w.grad).toReal ≤
      2 * K * l * A := by
    have hnn : 0 ≤ (l + u) * K := mul_nonneg (add_nonneg hl.le hu₀) (zero_le_one.trans hK)
    calc
      _ ≤ (l + u) * K * A := mul_le_mul_of_nonneg_left hExt hnn
      _ ≤ (2 * l) * K * A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hu]) (zero_le_one.trans hK)) hA
      _ = _ := by ring
  have h₂ : u * (vecLpNorm 2 Q w.grad).toReal ≤ 2 * K * (u * a) * A := by
    have hk : 1 ≤ 2 * K := by linarith only [hK]
    calc
      _ ≤ u * (a * A) := mul_le_mul_of_nonneg_left hFull hu₀
      _ ≤ (2 * K) * (u * (a * A)) := le_mul_of_one_le_left (mul_nonneg hu₀ (mul_nonneg ha hA)) hk
      _ = _ := by ring
  have hw := hP hstand hfill hH hg hg' hgap x hl w
  have htest : (eLpNorm w.toFun 2 (volume.restrict Q)).toReal ≤
      (2 * C) * K * (l + u * a) * A := by
    exact (hw.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le)).trans_eq (by ring)
  have hcs := abs_integral_mul_le_eLpNorm_two hF w.memL2
  exact hcs.trans <| calc
    _ ≤ (eLpNorm F 2 (volume.restrict Q)).toReal * ((2 * C) * K * (l + u * a) * A) :=
      mul_le_mul_of_nonneg_left htest ENNReal.toReal_nonneg
    _ = _ := mul_comm _ _

end IsotropicDrift.Foundations.ConstitutiveCore
