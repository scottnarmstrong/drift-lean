/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FilledPair
import IsotropicDrift.Foundations.CoarseGrained.H10Linear

/-!
# The splitting of the adjoint potential over the unmarked labels

The paper, Section 12: with `V = Φ' v` and `w = v - V`, one has
`w ∈ H¹₀(Q)`, `∇w = ∇v - 𝓛'∇v`, and `w` vanishes outside `closure H'(8)`.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
  {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}

/-- `w = v - Φ'v` is an `H¹₀(Q)` function with gradient `∇v - 𝓛'∇v` vanishing outside
`closure H'(8)` (Section 12). -/
theorem exists_dual_split (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p) {n : ℕ}
    {I : Set (Label d)} {Q : Set (Vec d)} (hI : FillHypI p n I Q) (hQ : MeasurableSet Q) (v : H1Function Q) :
    ∃ w : H10Function Q,
      (∀ᵐ x ∂volume.restrict Q, w.grad x = v.grad x - L I Q v.grad x) ∧
      (∀ᵐ x ∂volume.restrict Q, w.toFun x = v.toFun x - Φ I Q v x) ∧
      (∀ᵐ x ∂volume.restrict Q, x ∉ closure (fillBalls I 8) → w.toFun x = 0) := by
  obtain ⟨ha, hb⟩ : (∀ w : H1Function Q, IsW10pIn 2 Q (fun x => Φ I Q w x - w x)
        (fun x => L I Q w.grad x - w.grad x)) ∧
      (∀ w : H1Function Q, ∀ x ∈ Q, x ∉ closure (fillBalls I 8) → Φ I Q w x = w x) := by
    obtain ⟨h, -⟩ := hspec hst n I Q hI
    exact ⟨fun w => (h w).2.2.2.1, fun w => (h w).2.2.2.2⟩
  obtain ⟨z, hz1, hz2⟩ := exists_h10_of_isW10pIn (ha v)
  obtain ⟨w, hw⟩ := Foundations.exists_h10_smul (-1) z
  have hwf : w.toFun = fun x => -z.toFun x := by
    funext x
    have := congrArg (fun m : H1Function Q => m.toFun x) hw
    simpa [H1Function.smul_toFun] using this
  have hwg : w.grad = fun x => -z.grad x := by
    funext x
    have := congrArg (fun m : H1Function Q => m.grad x) hw
    simpa [H1Function.smul_grad] using this
  refine ⟨w, ?_, ?_, ?_⟩
  · filter_upwards [hz2] with x hx
    rw [hwg]
    simp only [hx]
    abel
  · filter_upwards [hz1] with x hx
    rw [hwf]
    simp only [hx]
    abel
  · filter_upwards [hz1, ae_restrict_mem hQ] with x hx hxQ hx8
    rw [hwf]
    simp only [hx, hb v x hxQ hx8]
    simp

theorem isBounded_eBall (z : Vec d) (r : ℝ) : Bornology.IsBounded (eBall z r) := by
  refine (Metric.isBounded_closedBall (x := z) (r := r)).subset fun y hy => ?_
  have hy' : vecEuclideanNorm (y - z) < r := hy
  have hr : 0 ≤ r := (vecEuclideanNorm_nonneg _).trans hy'.le
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]
  intro i
  rw [Real.dist_eq]
  exact (abs_apply_le_vecEuclideanNorm (y - z) i).trans hy'.le

/-- The closure of the union of finitely many Euclidean balls is compact. -/
theorem isCompact_closure_fillBalls {I : Set (Label d)} (hI : I.Finite) (c : ℝ) :
    IsCompact (closure (fillBalls I c)) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
  refine Bornology.IsBounded.closure ?_
  exact (Bornology.isBounded_biUnion hI).mpr fun β _ => isBounded_eBall _ _

end IsotropicDrift.Construction

end
