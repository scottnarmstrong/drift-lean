/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.HierarchyL2
public import IsotropicDrift.Proofs.Fill.FieldSupport
import IsotropicDrift.Proofs.Fill.SupportPropagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Support of the forward hierarchy field fill

The plateaus persist through later generations. The geometric
radius budget prevents a field supported on the initial inner
balls from escaping the successive eliminations.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isOpen_eBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- Forward support, plateau, and annihilation for the hierarchy field
fill. The stated gap margin covers both sets of radii in Section 8. -/
theorem hierarchyFillL2_support (hd : 3 ≤ d)
    {p₀ p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄)
    (h₁₂ : p₁ < 0.99 * p₂) (h₂ : 1 ≤ p₂) (h₂₃ : p₂ < p₃) (h₃₄ : p₃ ≤ p₄) (h₄ : p₄ ≤ 9)
    (hmargin : 2 * p₄ * ((1 / 10000) / (1 - 1 / 10000)) ≤ p₁ - p₀) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (U : Set (Vec d)), fillBalls (↑I) p₄ ⊆ U →
      ∀ (anchor : Label d → Option (Set (Vec d))),
        (∀ β ∈ I, ∀ Z, anchor β = some Z →
          Z ⊆ eAnnulus β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))) →
      ∀ Y : Vec d → Vec d,
        let V := hierarchyFillL2 (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃ n anchor Y
        (∀ x ∉ fillBalls (↑I) p₃, V x = Y x) ∧
        (∀ x ∈ fillBalls (↑I) p₁, V x = 0) ∧
        ((∀ᵐ x ∂volumeOn U, x ∉ fillBalls (↑I) p₀ → Y x = 0) →
          ∀ᵐ x ∂volumeOn U, V x = 0) := by
  classical
  apply forFillScales_fillSeparation
    (forFillScales_and (hierarchyFillCutoff_bounds hd) (hierarchyFill_radius_gap hd))
  intro _ _ S hsep ⟨hcut, hgap⟩ n H I hH hI U hballs anchor hanchor Y
  let r := fun β : Label d => cRad d * β.radius
  let ξ := hierarchyFillCutoff (↑I : Set (Label d)) p₁ p₂ p₃ p₄
  let step := hierarchyFillL2Step (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃ anchor
  let B := fun β : Label d => eBall β.center (p₄ * r β)
  let C := fun β : Label d => eBall β.center (p₁ * r β)
  have h₂₄ := h₂₃.le.trans h₃₄
  have h₁₃ : p₁ ≤ p₃ := by linarith only [h₁₂, h₂, h₂₃]
  have hc : 0 < cRad d := by unfold cRad; positivity
  have hr (β : Label d) (hβ : β ∈ I) : 0 < r β := mul_pos hc (hH.1.1 _ (hI hβ)).1
  have hcB (β : Label d) (hβ : β ∈ I) : C β ⊆ B β :=
    fun x hx => (show vecEuclideanNorm (x - β.center) < p₁ * r β from hx).trans_le
      (mul_le_mul_of_nonneg_right hp₁₄.le (hr β hβ).le)
  have hbu (β : Label d) (hβ : β ∈ I) : B β ⊆ U :=
    fun _ hx => hballs (mem_iUnion₂.mpr ⟨β, hβ, hx⟩)
  have hdisj (β : Label d) (hβ : β ∈ I) (γ : Label d) (hγ : γ ∈ I)
      (hne : β ≠ γ) (hgen : β.generation = γ.generation) : Disjoint (B β) (B γ) :=
    fillSamplingBalls_disjoint hH ((mul_le_mul_of_nonneg_right h₄ hc.le).trans hsep)
      (hI hβ) (hI hγ) hne hgen
  have hcut' (β : Label d) (hβ : β ∈ I) := hcut n H (↑I) hH hI I.finite_toSet
    p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃.le (h₃₄.trans h₄) β hβ
  have hstep (β : Label d) (hβ : β ∈ I) (w : Vec d → Vec d) :
      step β w = annularFillL2Step (by omega : 2 ≤ d) β.center (mul_pos (hr β hβ) hp₁)
        (mul_lt_mul_of_pos_left hp₁₄ (hr β hβ)) (ξ β) (anchor β) w := by
    change hierarchyFillL2Step _ I hp₁ hp₁₄ p₂ p₃ anchor β w = _
    rw [hierarchyFillL2Step, dite_eq_left (hr β hβ)]
  have hoff₂ (β : Label d) (hβ : β ∈ I) (w : Vec d → Vec d) (x : Vec d)
      (hx : x ∉ eBall β.center (p₂ * r β)) : step β w x = w x := by
    rw [hstep β hβ w]
    exact fillFieldStep_eq_of_cutoff_eq_zero (fun y => ((hcut' β hβ).2.1 y).1)
      ((hcut' β hβ).2.2.2.2.1 x hx)
  have hoff (β : Label d) (hβ : β ∈ I) (w : Vec d → Vec d) (x : Vec d) (hx : x ∉ B β) :
      step β w x = w x :=
    hoff₂ β hβ w x fun he => hx ((show vecEuclideanNorm (x - β.center) < p₂ * r β from he).trans_le
      (mul_le_mul_of_nonneg_right h₂₄ (hr β hβ).le))
  have hone (β : Label d) (hβ : β ∈ I) (x : Vec d) (hx : x ∈ C β) : ξ β x = 1 :=
    (hcut' β hβ).2.2.1 x (show vecEuclideanNorm (x - β.center) < p₁ * r β from hx).le
  have hplat (β : Label d) (hβ : β ∈ I) (w : Vec d → Vec d) (x : Vec d) (hx : x ∈ C β) :
      step β w x = 0 := by
    rw [hstep β hβ w]
    exact fillFieldStep_eq_zero_of_cutoff_eq_one (fun y => ((hcut' β hβ).2.1 y).2) (hone β hβ x hx)
  have hpersist (β : Label d) (hβ : β ∈ I) (γ : Label d) (hγ : γ ∈ I)
      (hgen : β.generation < γ.generation) (w : Vec d → Vec d)
      (x : Vec d) (hx : x ∈ C β) (hw : w x = 0) : step γ w x = 0 := by
    obtain ⟨k, hk⟩ := fillCutoff_constant_on_earlier h₂₄ h₃₄ (hp₁.trans hp₁₄)
      (I := (↑I : Set (Label d))) hβ hγ hgen (hr β hβ) (hr γ hγ)
      ((hcut' γ hγ).2.2.2.2.1) ((hcut' γ hγ).2.2.2.2.2.2)
    have hmem : x ∈ eBall β.center (p₃ * r β) :=
      (show vecEuclideanNorm (x - β.center) < p₁ * r β from hx).trans_le
        (mul_le_mul_of_nonneg_right h₁₃ (hr β hβ).le)
    have hg := fillGradient_eq_zero_of_eqOn (isOpen_eBall _ _) hmem
      (fun y hy => (hk y hy).trans (hk x hmem).symm)
    rw [hstep γ hγ w]
    change (1 - ξ γ x) • w x + _ • classicalGradient (ξ γ) x = 0
    rw [hw, hg, smul_zero, smul_zero, add_zero]
  let a := fun β => (r β).toNNReal
  have ha (β : Label d) (hβ : β ∈ I) : (a β : ℝ) = r β := Real.coe_toNNReal _ (hr β hβ).le
  have hkill (β : Label d) (hβ : β ∈ I) (w : Vec d → Vec d)
      (hw : ∀ᵐ x ∂volumeOn (B β \ C β), w x = 0) :
      ∀ᵐ x ∂volumeOn (B β), step β w x = 0 := by
    let A := roundAnnulus β.center (r β * p₁) (r β * p₄)
    have hA : A = eAnnulus β.center (p₁ * r β) (p₄ * r β) := by
      change roundAnnulus β.center (r β * p₁) (r β * p₄) = _
      rw [mul_comm (r β) p₁, mul_comm (r β) p₄]
      rfl
    have hAB : A ⊆ B β \ C β := by
      rw [hA]
      intro x hx
      exact ⟨hx.2, fun he => (not_lt_of_ge hx.1.le) he⟩
    have hSZ (Z : Set (Vec d)) (hZ : anchor β = some Z) : Z ⊆ A := by
      rw [hA]
      exact hanchor β hβ Z hZ
    obtain ⟨_, hRange, hOne, _, hZero, _, _⟩ := hcut' β hβ
    have hOffA : ∀ x ∉ A, classicalGradient (ξ β) x = 0 := by
      rw [hA]
      exact fillCutoff_gradient_eq_zero_off_annulus (hr β hβ).le h₂₄ hRange hOne hZero
    simp only [hstep β hβ w]
    exact annularFillL2Step_ae_zero_of_zero_off_plateau _ _ _ _ (isOpen_eBall _ _).measurableSet
      hAB (fun y => (hRange y).2) (hone β hβ) hOffA (anchor β) hSZ hw
  have hn (β : Label d) (hβ : β ∈ I) : β.generation ≤ n := (hH.1.1 _ (hI hβ)).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply fillThrough_eq_self_off_samples I step (fun β => eBall β.center (p₃ * r β))
      (fun β hβ w y hy => hoff₂ β hβ w y (fun he => hy
        ((show vecEuclideanNorm (y - β.center) < p₂ * r β from he).trans_le
          (mul_le_mul_of_nonneg_right h₂₃.le (hr β hβ).le))))
    exact fun β hβ hxβ => hx (mem_iUnion₂.mpr ⟨β, hβ, hxβ⟩)
  · intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    exact fillThrough_zero_on_plateau I step B C hcB hdisj hoff hplat hpersist
      Y (n + 1) hβ (Nat.lt_succ_of_le (hn β hβ)) x hxβ
  · intro hw
    apply fillThrough_ae_zero_of_supported I a step (volumeOn U) p₀ p₁ p₄ hp₁₄.le
      (hp₁.trans hp₁₄).le (by norm_num : 0 ≤ (1 / 10000 : ℝ)) (by norm_num) hmargin
    · intro β hβ γ hγ hgen
      simpa only [ha β hβ, ha γ hγ] using hgap n H hH β (hI hβ) γ (hI hγ) hgen
    · intro β hβ γ hγ hne hgen
      simpa only [ha β hβ, ha γ hγ] using hdisj β hβ γ hγ hne hgen
    · intro β hβ
      simpa only [ha β hβ] using hoff β hβ
    · intro β hβ w hz
      rw [ha β hβ, Measure.restrict_restrict_of_subset (sdiff_subset.trans (hbu β hβ))] at hz
      rw [ha β hβ, Measure.restrict_restrict_of_subset (hbu β hβ)]
      exact hkill β hβ w hz
    · exact hn
    · filter_upwards [hw] with x hx hnot
      exact hx (fun he => by
        obtain ⟨β, hb, hxβ⟩ := mem_iUnion₂.mp he
        exact hnot β hb (by simpa only [ha β hb] using hxβ))

end IsotropicDrift.Construction

end
