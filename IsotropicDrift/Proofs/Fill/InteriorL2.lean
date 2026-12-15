/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.HierarchyGradient
public import IsotropicDrift.Proofs.Fill.HierarchySupport
import PDEFoundation.Sobolev.H1.RepresentativeCongruence

/-!
# Forward square-integrable interior fill

The interior radius choices give the scalar gradient identity and
zero-trace correction, as well as the forward support and energy
estimates, on explicit admissible hierarchy data.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The forward square-integrable clauses of the interior fill, with
the designated radii (6,7,7.8,8,9) and a dimensional constant. -/
theorem hierarchyFillInterior_l2 (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (Ω : Set (Vec d)), IsOpen Ω → volume Ω ≠ ⊤ → fillBalls (↑I) 9 ⊆ Ω →
        let Φ := hierarchyScalarFill I 7 7.8 8 9 n
        let L := hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) I
          (by norm_num) (by norm_num) 7.8 8 n (fun _ => none)
        (∀ w : H1Function Ω, HasWeakGradientOn Ω (Φ w) (L w.grad) ∧
          IsW10pIn 2 Ω (fun x => Φ w x - w x) (fun x => L w.grad x - w.grad x) ∧
          ∀ x ∉ fillBalls (↑I) 8, Φ w x = w x) ∧
        (∀ Y : Vec d → Vec d,
          (∀ x ∉ fillBalls (↑I) 8, L Y x = Y x) ∧
          (∀ x ∈ fillBalls (↑I) 6, L Y x = 0) ∧
          ((∀ᵐ x ∂volumeOn Ω, x ∉ fillBalls (↑I) 6 → Y x = 0) →
            ∀ᵐ x ∂volumeOn Ω, L Y x = 0)) ∧
        ∀ Y : Vec d → Vec d, VecMemLp 2 Ω Y →
          VecMemLp 2 Ω (L Y) ∧ vecLpNorm 2 Ω (L Y) ≤ ENNReal.ofReal (C ^ (n + 1)) * vecLpNorm 2 Ω Y := by
  obtain ⟨C, hC, hNorm⟩ := hierarchyFillL2_norm hd
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (Q := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hGrad := hierarchyScalarFillThrough_gradient hd
    (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9) (Q := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hSupport := hierarchyFillL2_support hd
    (p₀ := 6) (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation
    (forFillScales_and (forFillScales_and hNorm hGrad)
      (forFillScales_and hSupport (hierarchyScalarFill_sobolev hd)))
  intro _ _ _ _ ⟨⟨hn, hg⟩, ⟨hs, hf⟩⟩ n H I hH hI Ω hΩ hfin hballs
  dsimp only
  have hAnchor (β : Label d) (_ : β ∈ I) (Z : Set (Vec d))
      (h : (fun _ : Label d => (none : Option (Set (Vec d)))) β = some Z) : False := by
    cases h
  refine ⟨?_, ?_, ?_⟩
  · intro w
    obtain ⟨v, hv, hDv⟩ := hg n H I hH hI Ω hΩ hfin hballs (fun _ => none)
      (fun β hβ Z h => (hAnchor β hβ Z h).elim) w
      (fun _ β hβ _ Z h => (hAnchor β hβ Z h).elim)
    change v.toFun = hierarchyScalarFill I 7 7.8 8 9 n w at hv
    obtain ⟨u, hu, ⟨u₀, h₀, hval, hder⟩, hoff, _⟩ := hf n H I hH hI 7 7.8 8 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Ω hΩ hfin hballs w
    have hEq : u.toFun = v.toFun := hu.trans hv.symm
    have hEqD : u.grad =ᵐ[volumeOn Ω] v.grad := by
      have he (i : Fin d) := H1Function.grad_coord_ae_eq_of_toFun_eq hΩ u v hEq i
      filter_upwards [ae_all_iff.mpr he] with x hx
      exact funext hx
    refine ⟨?_, ⟨u₀, h₀, ?_, ?_⟩, ?_⟩
    · rw [← hv, ← hDv]
      exact v.hasWeakGradient
    · simpa only [hu] using hval
    · rw [← hDv]
      exact hder.trans (hEqD.mono fun x hx => congrArg (fun g => g - w.grad x) hx)
    · intro x hx
      rw [← hu]
      exact hoff x hx
  · intro Y
    obtain ⟨hoff, hplateau, hkill⟩ := hs n H I hH hI Ω hballs (fun _ => none)
      (fun β hβ Z h => (hAnchor β hβ Z h).elim) Y
    refine ⟨hoff, ?_, hkill⟩
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    have ha : 0 ≤ cRad d * β.radius := mul_nonneg (by unfold cRad; positivity)
      (hH.1.1 _ (hI hβ)).1.le
    exact hplateau x (mem_iUnion₂.mpr ⟨β, hβ,
      (show vecEuclideanNorm (x - β.center) < 6 * (cRad d * β.radius) from hxβ).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num) ha)⟩)
  · exact hn n H I hH hI Ω hballs (fun _ => none)
      (fun β hβ Z h => (hAnchor β hβ Z h).elim)

end IsotropicDrift.Construction

end
