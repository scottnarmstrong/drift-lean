/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.SamplingGeometry
public import IsotropicDrift.Proofs.Fill.ScalarPlateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scalar fill on a domain containing the sampling balls

This identifies the scalar map built from the quotient cutoffs and annular
means. It gives the supported zero-trace correction and the plateaus
on the inner balls in both radius choices.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The uncut scalar fill with the radii of Section 8 and the averages
of Section 8. The ambient domain enters the Sobolev regularity claim. -/
@[expose] noncomputable def hierarchyScalarFill (I : Finset (Label d))
    (p₁ p₂ p₃ p₄ : ℝ) (n : ℕ) (w : Vec d → ℝ) : Vec d → ℝ :=
  fillScalarThrough I (hierarchyFillCutoff (↑I) p₁ p₂ p₃ p₄)
    (fun β => integralAverage (eAnnulus β.center (p₁ * (cRad d * β.radius))
      (p₄ * (cRad d * β.radius)))) (n + 1) w

private theorem closedEBall_isCompact (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (closedEBall x r) := by
  have he : closedEBall x r = euclideanClosedBall x r := by
    ext y
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm
  rw [he]
  exact isCompact_euclideanClosedBall x hr

/-- On an open finite-volume set containing all sampling balls, the
scalar map is in `H¹`, has a zero-trace supported correction,
and is constant on every inner plateau. The assumptions on the four
radii cover both uncut choices in the source. -/
theorem hierarchyScalarThrough_sobolev (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (p₁ p₂ p₃ p₄ : ℝ), p₁ < 0.99 * p₂ → 1 ≤ p₂ → p₂ < p₃ → p₃ ≤ p₄ → p₄ ≤ 9 →
      ∀ (U : Set (Vec d)), IsOpen U → volume U ≠ ∞ → fillBalls (↑I) p₄ ⊆ U →
      ∀ (M : Label d → (Vec d → ℝ) → ℝ) (w : H1Function U), ∃ v : H1Function U,
        v.toFun = fillScalarThrough I (hierarchyFillCutoff (↑I) p₁ p₂ p₃ p₄) M (n + 1) w ∧
        IsW10pIn 2 U (fun x => v x - w x) (fun x => v.grad x - w.grad x) ∧
        (∀ x ∉ fillBalls (↑I) p₃, v x = w x) ∧
        ∀ β ∈ I, ∃ c : ℝ, ∀ x ∈ eBall β.center (p₁ * (cRad d * β.radius)), v x = c := by
  apply forFillScales_fillSeparation (hierarchyFillCutoff_bounds hd)
  intro K α S hsep hcut n H I hH hI p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃ h₃₄ h₄ U hU hvol hballs M w
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hvol
  let ξ := hierarchyFillCutoff (I : Set (Label d)) p₁ p₂ p₃ p₄
  let a := fun β : Label d => cRad d * β.radius
  let B := fun β => eBall β.center (p₄ * a β)
  let C := fun β => eBall β.center (p₁ * a β)
  have h₂₄ : p₂ ≤ p₄ := h₂₃.le.trans h₃₄
  have h₁₃ : p₁ ≤ p₃ := by linarith only [h₁₂, h₂, h₂₃]
  have hc : 0 < cRad d := by unfold cRad; positivity
  have ha (β : Label d) (hβ : β ∈ I) : 0 < a β := mul_pos hc (hH.1.1 _ (hI hβ)).1
  have hcut' (β : Label d) (hβ : β ∈ I) := hcut n H (↑I) hH hI I.finite_toSet
    p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃.le (h₃₄.trans h₄) β hβ
  have hsupport (β : Label d) (hβ : β ∈ I) :
      tsupport (ξ β) ⊆ eBall β.center (p₃ * a β) := by
    intro x hx
    have hh : vecEuclideanNorm (x - β.center) ≤ p₂ * a β := (hcut' β hβ).2.2.2.1 hx
    exact hh.trans_lt (mul_lt_mul_of_pos_right h₂₃ (ha β hβ))
  have hCompact (β : Label d) (hβ : β ∈ I) : HasCompactSupport (ξ β) := by
    have hr : 0 ≤ p₂ * a β := mul_nonneg (by linarith only [h₂]) (ha β hβ).le
    exact (closedEBall_isCompact β.center hr).of_isClosed_subset isClosed_closure
      (hcut' β hβ).2.2.2.1
  have hInside (β : Label d) (hβ : β ∈ I) : tsupport (ξ β) ⊆ U := by
    intro x hx
    have hx' : vecEuclideanNorm (x - β.center) < p₃ * a β := hsupport β hβ hx
    exact hballs (mem_iUnion₂.mpr ⟨β, hβ, hx'.trans_le (mul_le_mul_of_nonneg_right h₃₄ (ha β hβ).le)⟩)
  obtain ⟨v, hv, htrace, hoff⟩ := fillScalarThrough_h1 hU I ξ M (n + 1) w
    (fun β hβ => ⟨_, inv_nonneg.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right h₁₂.le
      (ha β hβ).le)), (hcut' β hβ).1⟩)
    (fun β hβ => (hcut' β hβ).2.1) hCompact hInside
  refine ⟨v, hv, htrace, fun x hx => hoff x (fun β hβ h => hx (mem_iUnion₂.mpr
    ⟨β, hβ, hsupport β hβ h⟩)), ?_⟩
  intro β hβ
  by_cases hC : (C β).Nonempty
  · obtain ⟨y, hy⟩ := hC
    refine ⟨v y, fun x hx => ?_⟩
    have hgen := (hH.1.1 _ (hI hβ)).2.2
    have hCB (b : Label d) (hb : b ∈ I) : C b ⊆ B b := by
      intro z hz
      change vecEuclideanNorm (z - b.center) < _ at hz ⊢
      exact hz.trans_le (mul_le_mul_of_nonneg_right (h₁₃.trans h₃₄) (ha b hb).le)
    have hzero (b : Label d) (hb : b ∈ I) (z : Vec d) (hz : z ∉ B b) : ξ b z = 0 := by
      apply (hcut' b hb).2.2.2.2.1 z
      exact fun h => hz ((show vecEuclideanNorm (z - b.center) < p₂ * a b from h).trans_le
        (mul_le_mul_of_nonneg_right h₂₄ (ha b hb).le))
    have hone (b : Label d) (hb : b ∈ I) (z : Vec d) (hz : z ∈ C b) : ξ b z = 1 :=
      (hcut' b hb).2.2.1 z (show vecEuclideanNorm (z - b.center) < p₁ * a b from hz).le
    have hdisj (b : Label d) (hb : b ∈ I) (c : Label d) (hcI : c ∈ I)
        (hne : b ≠ c) (hg : b.generation = c.generation) : Disjoint (B b) (B c) :=
      fillSamplingBalls_disjoint hH ((mul_le_mul_of_nonneg_right h₄ hc.le).trans hsep)
        (hI hb) (hI hcI) hne hg
    have hlater (b : Label d) (hb : b ∈ I) (c : Label d) (hcI : c ∈ I)
        (hg : b.generation < c.generation) (s : Vec d) (hs : s ∈ C b)
        (t : Vec d) (ht : t ∈ C b) : ξ c s = ξ c t := by
      obtain ⟨k, hk⟩ := fillCutoff_constant_on_earlier h₂₄ h₃₄ (by linarith only [h₂, h₂₄])
        (I := (↑I : Set (Label d))) hb hcI hg (ha b hb) (ha c hcI)
        ((hcut' c hcI).2.2.2.2.1) ((hcut' c hcI).2.2.2.2.2.2)
      have le₃ := mul_le_mul_of_nonneg_right h₁₃ (ha b hb).le
      exact (hk s ((show vecEuclideanNorm (s - b.center) < p₁ * a b from hs).trans_le le₃)).trans
        (hk t ((show vecEuclideanNorm (t - b.center) < p₁ * a b from ht).trans_le le₃)).symm
    have he := fillScalarThrough_constant I ξ M B C hCB hdisj hzero hone hlater w (n + 1)
      hβ (Nat.lt_succ_of_le hgen) x hx y hy
    exact (congrFun hv x).trans (he.trans (congrFun hv y).symm)
  · exact ⟨0, fun x hx => (hC ⟨x, hx⟩).elim⟩

/-- The scalar Sobolev and support properties of the fill with annular means. -/
theorem hierarchyScalarFill_sobolev (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (p₁ p₂ p₃ p₄ : ℝ), p₁ < 0.99 * p₂ → 1 ≤ p₂ → p₂ < p₃ → p₃ ≤ p₄ → p₄ ≤ 9 →
      ∀ (U : Set (Vec d)), IsOpen U → volume U ≠ ∞ → fillBalls (↑I) p₄ ⊆ U →
      ∀ w : H1Function U, ∃ v : H1Function U,
        v.toFun = hierarchyScalarFill I p₁ p₂ p₃ p₄ n w ∧
        IsW10pIn 2 U (fun x => v x - w x) (fun x => v.grad x - w.grad x) ∧
        (∀ x ∉ fillBalls (↑I) p₃, v x = w x) ∧
        ∀ β ∈ I, ∃ c : ℝ, ∀ x ∈ eBall β.center (p₁ * (cRad d * β.radius)), v x = c := by
  apply forFillScales_fillSeparation (hierarchyScalarThrough_sobolev hd)
  intro K α S _ h n H I hH hI p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃ h₃₄ h₄ U hU hvol hballs w
  exact h n H I hH hI p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃ h₃₄ h₄ U hU hvol hballs
    (fun β => integralAverage (eAnnulus β.center (p₁ * (cRad d * β.radius))
      (p₄ * (cRad d * β.radius)))) w

/-- The replacement value in the component fill. The test uses the
closed update ball, which is already contained in the uncut components. -/
@[expose] noncomputable def componentFillMean (D : Set (Vec d)) (β : Label d)
    (w : Vec d → ℝ) : ℝ :=
  open scoped Classical in
  let a := cRad d * β.radius
  if closedEBall β.center (3.50 * a) ⊆ D then
    integralAverage (eAnnulus β.center (3.30 * a) (3.58 * a)) w
  else 0

/-- The scalar map on components through the first `j` generations,
run on the zero extension of its input. -/
@[expose] noncomputable def hierarchyComponentFillThrough (I : Finset (Label d))
    (j : ℕ) (D : Set (Vec d)) (w : Vec d → ℝ) : Vec d → ℝ :=
  fillScalarThrough I (hierarchyFillCutoff (↑I) 3.30 3.46 3.50 3.58)
    (componentFillMean D) j (D.indicator w)

/-- The scalar map on components after all generations. -/
@[expose] noncomputable def hierarchyComponentFill (I : Finset (Label d))
    (n : ℕ) (D : Set (Vec d)) (w : Vec d → ℝ) : Vec d → ℝ :=
  hierarchyComponentFillThrough I (n + 1) D w

/-- The component fill preserves zero extension at every generation. -/
theorem hierarchyComponentFillThrough_eq_zero_outside (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (D : Set (Vec d)) (w : Vec d → ℝ) (j : ℕ),
        ∀ x ∉ D, hierarchyComponentFillThrough I j D w x = 0 := by
  classical
  apply forFillScales_fillSeparation (hierarchyFillCutoff_bounds hd)
  intro K α S _ hcut n H I hH hI D w j x hx
  let ξ := hierarchyFillCutoff (↑I : Set (Label d)) 3.30 3.46 3.50 3.58
  let step := fun (β : Label d) (u : Vec d → ℝ) => fillScalarStep (ξ β) (componentFillMean D β u) u
  have hstep (β : Label d) (hβ : β ∈ I) (u : Vec d → ℝ) (hu : u x = 0) : step β u x = 0 := by
    have h := hcut n H (↑I) hH hI I.finite_toSet 3.30 3.46 3.50 3.58
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) β hβ
    change fillScalarStep (ξ β) (componentFillMean D β u) u x = 0
    by_cases hD : closedEBall β.center (3.50 * (cRad d * β.radius)) ⊆ D
    · apply Eq.trans (fillScalarStep_eq_of_cutoff_eq_zero _) hu
      apply h.2.2.2.2.1
      intro hmem
      apply hx
      apply hD
      have ha : 0 ≤ cRad d * β.radius := mul_nonneg (by unfold cRad; positivity)
        (hH.1.1 β (hI hβ)).1.le
      exact (show vecEuclideanNorm (x - β.center) < 3.46 * (cRad d * β.radius) from hmem).le.trans
        (mul_le_mul_of_nonneg_right (by norm_num) ha)
    · simp only [fillScalarStep, componentFillMean, hD, ite_false, hu, mul_zero, add_zero]
  have hzero (j : ℕ) : fillThrough I step j (D.indicator w) x = 0 := by
    induction j with
    | zero => exact indicator_of_notMem hx w
    | succ j ih =>
      rw [fillThrough, fillGeneration_eq_self I step j _ x
        (fun β hβ _ => (hstep β hβ _ ih).trans ih.symm), ih]
  exact hzero j

/-- In particular the completed component fill vanishes off the data domain. -/
theorem hierarchyComponentFill_eq_zero_outside (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (D : Set (Vec d)) (w : Vec d → ℝ), ∀ x ∉ D, hierarchyComponentFill I n D w x = 0 := by
  apply forFillScales_fillSeparation (hierarchyComponentFillThrough_eq_zero_outside hd)
  intro _ _ _ _ h n H I hH hI D w
  exact h n H I hH hI D w (n + 1)

end IsotropicDrift.Construction

end
