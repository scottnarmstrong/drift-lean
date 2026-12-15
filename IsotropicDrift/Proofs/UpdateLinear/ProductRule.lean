/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.H10
public import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Product of a compactly supported Lipschitz cutoff with an `H¹` function, on `ℝ^d`

`η u` extended by zero is a weak gradient pair on `ℝ^d` with gradient `η ∇u + u ∇η`
(the product rule behind the formula for `∇v` at Section 11).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra

variable {d : ℕ}

/-- The product rule on `ℝ^d` for a cutoff `η` Lipschitz with compact support inside `B` and
`u ∈ H¹(B)`: `∇(η u) = η ∇u + u ∇η` with the classical gradient of `η`. -/
theorem hasWeakGradient_mul_lip_univ {B : Set (Vec d)} (hB : IsOpen B) (u : H1Function B)
    {L : ℝ} {η : Vec d → ℝ} (hη : EucLip L η) (hL : 0 ≤ L) (hηc : HasCompactSupport η)
    (hηB : tsupport η ⊆ B) :
    HasWeakGradientOn univ (fun x => η x * u.toFun x)
      (fun x => η x • u.grad x + u.toFun x • classicalGradient η x) := by
  obtain ⟨M, hM⟩ := (hη.continuous hL).bounded_above_of_compact_support hηc
  have hM' : ∀ x, |η x| ≤ M := fun x => by simpa only [Real.norm_eq_abs] using hM x
  let h := mulLipH10 hB u hη hL hM' hηc hηB
  let e := h.zeroExtend isOpen_univ hB (subset_univ _)
  have he := e.toH1Function.hasWeakGradient
  have hfun : e.toH1Function.toFun = fun x => η x * u.toFun x := by
    funext x
    change B.indicator (fun x => η x * u.toFun x) x = _
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hηB h)),
        zero_mul]
  have hgrad : e.toH1Function.grad = fun x => η x • u.grad x + u.toFun x • classicalGradient η x := by
    funext x
    change B.indicator (fun x => η x • u.grad x + u.toFun x • classicalGradient η x) x = _
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · have hx' : x ∉ tsupport η := fun h => hx (hηB h)
      have hz : η x = 0 := image_eq_zero_of_notMem_tsupport hx'
      have hev : η =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        (isClosed_tsupport η).isOpen_compl.eventually_mem hx' |>.mono fun y hy =>
          image_eq_zero_of_notMem_tsupport hy
      have hg : classicalGradient η x = 0 := by
        funext j
        change fderiv ℝ η x (basisVec j) = 0
        rw [hev.fderiv_eq]
        simp only [fderiv_fun_const, Pi.zero_apply, zero_apply]
      rw [indicator_of_notMem hx, hz, hg, zero_smul, smul_zero, add_zero]
  rw [hfun, hgrad] at he
  exact he

end IsotropicDrift.Construction

end
