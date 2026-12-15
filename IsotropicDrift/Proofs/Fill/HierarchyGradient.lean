/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.HierarchyL2
public import IsotropicDrift.Proofs.Fill.GradientComposition
import Mathlib.Tactic.Positivity

/-!
# Sobolev gradient of the hierarchy fill

The weak gradient respects generation composition. Exterior anchors
choose zero as the replacement value and are used only when the incoming
scalar is zero there.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Annular averaging in the uncut step and zero replacement in the anchored step. -/
@[expose] noncomputable def annularFillMean (p₁ p₄ : ℝ)
    (anchor : Label d → Option (Set (Vec d))) (β : Label d) (u : Vec d → ℝ) : ℝ :=
  match anchor β with
  | none => integralAverage (eAnnulus β.center (p₁ * (cRad d * β.radius))
      (p₄ * (cRad d * β.radius))) u
  | some _ => 0

/-- The scalar fill through the first (j) generations, for the same
anchor choices as its vector step. -/
@[expose] noncomputable def hierarchyScalarFillThrough (I : Finset (Label d))
    (p₁ p₂ p₃ p₄ : ℝ) (anchor : Label d → Option (Set (Vec d))) (j : ℕ)
    (w : Vec d → ℝ) : Vec d → ℝ :=
  fillScalarThrough I (hierarchyFillCutoff (↑I) p₁ p₂ p₃ p₄) (annularFillMean p₁ p₄ anchor) j w

/-- The forward field fill is the weak gradient of scalar interpolation.
In the anchored case the zero data on the anchor are the input needed
for the local gradient formula. -/
theorem hierarchyScalarFillThrough_gradient (hd : 3 ≤ d)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄)
    (h₁₂ : p₁ < 0.99 * p₂) (h₂ : 1 ≤ p₂) (h₂₃ : p₂ < p₃) (h₃₄ : p₃ ≤ p₄) (h₄ : p₄ ≤ 9)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (U : Set (Vec d)), IsOpen U → volume U ≠ ⊤ → fillBalls (↑I) p₄ ⊆ U →
      ∀ (anchor : Label d → Option (Set (Vec d))),
        (∀ β ∈ I, ∀ Z, anchor β = some Z →
          let A := eAnnulus β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))
          Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧ volume A ≤ ENNReal.ofReal Q * volume Z) →
      ∀ (w : H1Function U),
        (∀ j, ∀ β ∈ I, β.generation = j → ∀ Z, anchor β = some Z →
          ∀ᵐ x ∂volumeOn Z, hierarchyScalarFillThrough I p₁ p₂ p₃ p₄ anchor j w x = 0) →
        ∃ v : H1Function U, v.toFun = hierarchyScalarFillThrough I p₁ p₂ p₃ p₄ anchor (n + 1) w ∧
          v.grad = hierarchyFillL2 (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃ n anchor w.grad := by
  have hd' : 2 ≤ d := by omega
  let K := (0.99 * p₂ - p₁)⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (sub_nonneg.mpr h₁₂.le)
  obtain ⟨_, _, hestimate⟩ := annularFillL2Step_norm hd' hp₁ hp₁₄ hK hQ
  apply forFillScales_fillSeparation (hierarchyFillCutoff_bounds hd)
  intro _ _ S _ hcut n H I hH hI U hU hvol hballs anchor hanchor w hVan
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hvol
  let ξ := hierarchyFillCutoff (↑I : Set (Label d)) p₁ p₂ p₃ p₄
  let M := annularFillMean p₁ p₄ anchor
  let L := hierarchyFillL2Step hd' I hp₁ hp₁₄ p₂ p₃ anchor
  let F := fun β z => fillScalarStep (ξ β) (M β z) z
  have h₂₄ := h₂₃.le.trans h₃₄
  have h₂₄' := h₂₃.trans_le h₃₄
  change ∃ v : H1Function U, v.toFun = fillThrough I F (n + 1) w ∧ v.grad = fillThrough I L (n + 1) w.grad
  apply fillThrough_gradient I F L w
  intro j β hβ hj u hu
  let r := cRad d * β.radius
  let A := roundAnnulus β.center (r * p₁) (r * p₄)
  have hr : 0 < r := mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hβ)).1
  have hA : A = eAnnulus β.center (p₁ * r) (p₄ * r) := by
    change roundAnnulus β.center (r * p₁) (r * p₄) = _
    rw [mul_comm r p₁, mul_comm r p₄]
    rfl
  have hAU : A ⊆ U := fun _ hx => hballs (mem_iUnion₂.mpr ⟨β, hβ, (hA ▸ hx).2⟩)
  obtain ⟨hLip, hRange, hOne, hSupp, hZero, hGrad, _⟩ :=
    hcut n H (↑I) hH hI I.finite_toSet p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃.le (h₃₄.trans h₄) β hβ
  change EucLip (0.99 * p₂ * r - p₁ * r)⁻¹ (ξ β) at hLip
  have hLip₀ : 0 ≤ (0.99 * p₂ * r - p₁ * r)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right h₁₂.le hr.le))
  have hg : ∀ x, vecEuclideanNorm (classicalGradient (ξ β) x) ≤ K / r := by
    intro x
    have hh := hGrad x
    change vecEuclideanNorm (classicalGradient (ξ β) x) ≤ (0.99 * p₂ * r - p₁ * r)⁻¹ at hh
    rw [← sub_mul, mul_inv, ← div_eq_mul_inv] at hh
    exact hh
  have hOffA : ∀ x ∉ A, classicalGradient (ξ β) x = 0 := by
    rw [hA]
    exact fillCutoff_gradient_eq_zero_off_annulus hr.le h₂₄ hRange hOne hZero
  have hξc : HasCompactSupport (ξ β) := by
    have hpos : 0 ≤ p₂ * r := mul_nonneg (zero_le_one.trans h₂) hr.le
    have he : closedEBall β.center (p₂ * r) = euclideanClosedBall β.center (p₂ * r) := by
      ext x
      exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hpos).symm
    have hcompact := isCompact_euclideanClosedBall β.center hpos
    exact hcompact.of_isClosed_subset isClosed_closure (hSupp.trans he.subset)
  have hξU : tsupport (ξ β) ⊆ U := fun x hx => hballs (mem_iUnion₂.mpr ⟨β, hβ,
    (show vecEuclideanNorm (x - β.center) ≤ p₂ * r from hSupp hx).trans_lt
      (mul_lt_mul_of_pos_right h₂₄' hr)⟩)
  have hanchor' (Z : Set (Vec d)) (hZ : anchor β = some Z) :
      Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧ volume A ≤ ENNReal.ofReal Q * volume Z := by
    rw [hA]
    exact hanchor β hβ Z hZ
  have hL : L β u.grad = annularFillL2Step hd' β.center (mul_pos hr hp₁)
      (mul_lt_mul_of_pos_left hp₁₄ hr) (ξ β) (anchor β) u.grad := by
    change hierarchyFillL2Step hd' I hp₁ hp₁₄ p₂ p₃ anchor β u.grad = _
    rw [hierarchyFillL2Step, dite_eq_left hr]
  have hmem : VecMemLp 2 U (L β u.grad) := by
    rw [hL]
    exact (hestimate β.center hr U hAU (ξ β) (hLip.continuous hLip₀).measurable
      hRange hg hOffA (anchor β) hanchor' u.grad u.gradMemL2).1
  have hweak : HasWeakGradientOn U (F β u) (L β u.grad) := by
    rw [hL]
    cases hZ : anchor β with
    | none =>
      change HasWeakGradientOn U (fillScalarStep (ξ β) (annularFillMean p₁ p₄ anchor β u) u) _
      rw [annularFillMean, hZ, ← hA]
      exact annularFillL2Step_uncut_gradient hd' β.center (mul_pos hr hp₁)
        (mul_lt_mul_of_pos_left hp₁₄ hr) hU hAU u hLip hLip₀ hRange hξc hξU hOffA
    | some Z =>
      obtain ⟨hZA, hZ₀, hZt, _⟩ := hanchor' Z hZ
      have hz : ∀ᵐ x ∂volumeOn Z, u x = 0 := by
        rw [hu]
        exact hVan j β hβ hj Z hZ
      change HasWeakGradientOn U (fillScalarStep (ξ β) (annularFillMean p₁ p₄ anchor β u) u) _
      rw [annularFillMean, hZ]
      exact annularFillL2Step_cut_gradient hd' β.center (mul_pos hr hp₁)
        (mul_lt_mul_of_pos_left hp₁₄ hr) hU hAU u hZA hZ₀ hZt hz hLip hLip₀ hRange hξc hξU hOffA
  obtain ⟨v, hv, _, _⟩ := fillScalarStep_h1 hU u (M β u) hLip hLip₀ hRange hξc hξU
  have hval : MemL2On U (F β u) := by
    change MemL2On U (fillScalarStep (ξ β) (M β u) u)
    rw [← hv]
    exact v.memL2
  exact ⟨⟨F β u, L β u.grad, hval, hmem, hweak⟩, rfl, rfl⟩

end IsotropicDrift.Construction

end
