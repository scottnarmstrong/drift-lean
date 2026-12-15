/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Proofs.Clearing.Poincare
import IsotropicDrift.Proofs.CloseExtension.Extension
import IsotropicDrift.Proofs.Harnack.Harnack

/-!
# `t.harnack`, closed

Theorem `t.harnack` (Section 4): the conditional assembly
`harnack_of_clearing_extension` is discharged by `p_clearing_poincare` and `p_extension`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Theorem `t.harnack` (Section 4). `U = B_{2s}(0)`,
`V^θ = ℝ^d \ closure(B_θ[ℋ])`; the essential oscillation bound is stated as an a.e. enclosure of
`log h` in an interval of that length, and the two norms of `b` through any upper bounds
`N₁, N₂`. The test functions of the weak equation are `C_c^∞(U)`. -/
theorem harnack (hd : 3 ≤ d) :
    ∃ CH : ℝ, EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    EventuallyScales (K := K) (α := α) fun S _ =>
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ s : ℝ, 0 < s →
      (∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall 0 (2 * s)).Nonempty →
        β.radius ≤ s / 10 ^ 3) →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
    ∀ (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → ℝ)
      (Dh : PDE.Vec d → PDE.Vec d),
      AEStronglyMeasurable a (volume.restrict (eBall 0 (2 * s))) →
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (2 * s)), matOpNorm (a x) ≤ M) →
      (∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (2 * s)), ∀ ξ : PDE.Vec d,
        lam * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (a x)) ξ)) →
      (∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (2 * s)),
        x ∈ (closure (ballUnion 1.60 H))ᶜ → matOpNorm (a x) ≤ 2 ∧ ∀ ξ : PDE.Vec d,
          1 / 2 * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (a x)) ξ)) →
      (∀ i, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict (eBall 0 (2 * s)))) →
      IsW1pLocOn (eBall 0 (2 * s)) 2 h Dh →
      (∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (2 * s)), 0 < h x) →
      (∀ φ : PDE.WeakTestFunction (eBall (0 : PDE.Vec d) (2 * s)),
        IntegrableOn (fun x => PDE.vecDot
            (PDE.matVecMul (a x).transpose (Dh x) + h x • b x)
            (fun i => φ.partialDeriv i x)) (eBall 0 (2 * s)) ∧
          ∫ x in eBall 0 (2 * s), PDE.vecDot
            (PDE.matVecMul (a x).transpose (Dh x) + h x • b x)
            (fun i => φ.partialDeriv i x) = 0) →
    ∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 ≤ N₂ →
      avgLpNorm (2 * d : ℕ) (eBall 0 (2 * s))
          ((closure (ballUnion 2.10 H))ᶜ.indicator fun x => PDE.vecEuclideanNorm (b x)) ≤
        ENNReal.ofReal N₁ →
      avgLpNorm (2 * d : ℕ) (eBall 0 (2 * s))
          ((eBall 0 (2 * s) \ (closure (ballUnion 2.10 H))ᶜ).indicator fun x =>
            Real.sqrt (PDE.vecDot (b x)
              (PDE.matVecMul (PDE.symmPart (a x))⁻¹ (b x)))) ≤ ENNReal.ofReal N₂ →
      ∃ lo hi : ℝ,
        hi - lo ≤ CH * (1 + s * N₁ +
          lam ^ (-((4 * (d : ℝ) - 3) / (8 * d - 12))) * s * N₂) ∧
        ∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (s / 2)),
          lo ≤ Real.log (h x) ∧ Real.log (h x) ≤ hi :=
  harnack_of_clearing_extension hd (p_clearing_poincare hd) (p_extension hd)

end IsotropicDrift.Construction

end
