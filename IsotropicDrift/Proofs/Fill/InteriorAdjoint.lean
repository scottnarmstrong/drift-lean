/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.InteriorL2
public import IsotropicDrift.Proofs.Fill.AdjointSupport
public import IsotropicDrift.Proofs.Fill.AdjointOrthogonality
import IsotropicDrift.Proofs.Fill.HierarchyLinearity
import IsotropicDrift.Proofs.Fill.ComponentGeometry

/-!
# Interior square-integrable adjoint

On explicit admissible hierarchy data, the forward fill's Hilbert
adjoint has the dual support properties and preserves gradient
orthogonality for both choices of boundary conditions.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Square-integrable interior adjoint pairing, support, bounds and
gradient orthogonality, with the same forward operator as the scalar fill. -/
theorem hierarchyFillInterior_adjoint_l2 (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (Ω : Set (Vec d)), IsOpen Ω → volume Ω ≠ ⊤ → fillBalls (↑I) 9 ⊆ Ω →
        let L := hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) I
          (by norm_num) (by norm_num) 7.8 8 n (fun _ => none)
        ∃ T : HilbertVectorLp Ω 2 →L[ℝ] HilbertVectorLp Ω 2,
          let A := fillAdjointL2 T
          (∀ Y Z, VecMemLp 2 Ω Y → VecMemLp 2 Ω Z →
            ∫ x in Ω, vecDot (L Y x) (Z x) = ∫ x in Ω, vecDot (Y x) (A Z x)) ∧
          (∀ Y, VecMemLp 2 Ω Y →
            (∀ᵐ x ∂volumeOn Ω, x ∈ fillBalls (↑I) 6 → A Y x = 0) ∧
            ((∀ᵐ x ∂volumeOn Ω, x ∉ fillBalls (↑I) 6 → Y x = 0) → A Y =ᵐ[volumeOn Ω] 0)) ∧
          (∀ Y, VecMemLp 2 Ω Y → VecMemLp 2 Ω (A Y) ∧
            vecLpNorm 2 Ω (L Y) + vecLpNorm 2 Ω (A Y) ≤
              ENNReal.ofReal (C ^ (n + 1)) * vecLpNorm 2 Ω Y) ∧
          (∀ Y q, VecMemLp 2 Ω Y →
            (∀ w : H1Function Ω, ∫ x in Ω, vecDot (Y x - q) (w.grad x) = 0) →
            ∀ w : H1Function Ω, ∫ x in Ω, vecDot (A Y x - q) (w.grad x) = 0) ∧
          (∀ Y q, VecMemLp 2 Ω Y →
            (∀ w : H10Function Ω, ∫ x in Ω, vecDot (Y x - q) (w.toH1Function.grad x) = 0) →
            ∀ w : H10Function Ω, ∫ x in Ω, vecDot (A Y x - q) (w.toH1Function.grad x) = 0) := by
  obtain ⟨C, hC, hI2⟩ := hierarchyFillInterior_l2 hd
  have hlin := hierarchyFillL2_linearity hd (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9)
    (Q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
  have hgrad := hierarchyScalarFillThrough_gradient hd (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9)
    (Q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨2 * C, by linarith only [hC], ?_⟩
  apply forFillScales_fillSeparation (forFillScales_and hI2 (forFillScales_and hlin hgrad))
  intro _ _ _ _ ⟨hi, hl, hg⟩ n H I hH hI Ω hΩ hfin hb
  dsimp only
  let L := hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) I
    (by norm_num) (by norm_num) 7.8 8 n (fun _ => none)
  obtain ⟨hPhi, hSupport, hNorm⟩ := hi n H I hH hI Ω hΩ hfin hb
  have hNone (β : Label d) (Z : Set (Vec d))
      (h : (fun _ : Label d => (none : Option (Set (Vec d)))) β = some Z) : False := by
    cases h
  obtain ⟨hCongr, hLinear⟩ := hl n H I hH hI Ω hb (fun _ => none)
    (fun β _ Z h => (hNone β Z h).elim)
  obtain ⟨T, hT, hTae⟩ := exists_fillHilbertOperator L hCongr hLinear (pow_nonneg hC0 _) hNorm
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ hY hZ => fillAdjointL2_pairing hTae hY hZ
  · intro Y hY
    apply fillAdjointL2_support (isOpen_fillBalls _ _).measurableSet hTae ?_ ?_ hY
    · exact fun Z _ => Eventually.of_forall (hSupport Z).2.1
    · exact fun Z _ => (hSupport Z).2.2
  · intro Y hY
    have hL := (hNorm Y hY).2
    obtain ⟨hMem, hA⟩ := fillAdjointL2_norm T hT hY
    refine ⟨hMem, (add_le_add hL hA).trans ?_⟩
    have h2 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
      rw [pow_succ]
      have h := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)
      linarith only [h]
    have hp : 2 * C ^ (n + 1) ≤ (2 * C) ^ (n + 1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hC0 _)
    rw [← add_mul, ← ENNReal.ofReal_add (pow_nonneg hC0 _) (pow_nonneg hC0 _), ← two_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hp) _
  · have hTest (w : H1Function Ω) : ∃ v : H1Function Ω, ∃ u : H10Function Ω,
        v.grad =ᵐ[volumeOn Ω] L w.grad ∧
        u.toH1Function.grad =ᵐ[volumeOn Ω] fun x => v.grad x - w.grad x := by
      obtain ⟨v, _, hv⟩ := hg n H I hH hI Ω hΩ hfin hb (fun _ => none)
        (fun β _ Z h => (hNone β Z h).elim) w
        (fun _ β _ _ Z h => (hNone β Z h).elim)
      obtain ⟨u, hu, _, hdu⟩ := (hPhi w).2.1
      have ha : u.toH1Function.HasSupportedSmoothApproximation := by
        unfold H1Function.HasSupportedSmoothApproximation
        rwa [W1pFunction.toW1pFunction_toH1Function]
      obtain ⟨ha⟩ := ha
      refine ⟨v, u.toH1Function.toH10Function ha,
        Eventually.of_forall fun x => congrFun hv x, ?_⟩
      rw [H1Function.toH10Function_toH1Function, W1pFunction.toH1Function_grad, hv]
      exact hdu
    constructor
    · intro Y q hY hOrth w
      obtain ⟨v, u, hv, hu⟩ := hTest w
      exact (fillAdjointL2_shiftedPairing hfin hTae hY q w v u hv hu).trans (hOrth v)
    · intro Y q hY hOrth w
      obtain ⟨v, u, hv, hu⟩ := hTest w.toH1Function
      obtain ⟨v₀, hv₀⟩ := Foundations.exists_h10_add u w
      have hEq : v₀.toH1Function.grad =ᵐ[volumeOn Ω] v.grad := by
        rw [hv₀]
        filter_upwards [hu] with x hx
        rw [hx, sub_add_cancel]
      rw [fillAdjointL2_shiftedPairing hfin hTae hY q w.toH1Function v u hv hu]
      exact (integral_congr_ae (hEq.symm.mono fun x hx =>
        congrArg (vecDot (Y x - q)) hx)).trans (hOrth v₀)

end IsotropicDrift.Construction

end
