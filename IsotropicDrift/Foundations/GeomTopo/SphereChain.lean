/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.BoxChain
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Chains on a sup-norm sphere (Section 14, "outer boundary")

"Join the extrema of `log v` on `∂V` by a path in `∂V` of length at most `C R`, and centre the
balls along it at spacing `s/2`", for `V = {x : |x - x_U|_∞ < R_*}`. The sup-norm sphere
`Metric.sphere x_U ρ` is the boundary of the box `Icc (x_U - ρ) (x_U + ρ)`; any two of its points
are joined by a `σ`-chain of at most `3 d ⌈2ρ/σ⌉₊` steps inside the sphere (`d ≥ 2`).
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations

variable {d : ℕ}

theorem sphere_eq_boxBoundary (xU : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.sphere xU ρ = boxBoundary (fun k => xU k - ρ) (fun k => xU k + ρ) := by
  ext x
  rw [mem_sphere_iff_norm]
  constructor
  · intro h
    have hk : ∀ k, |x k - xU k| ≤ ρ := fun k => by
      have := norm_le_pi_norm (x - xU) k
      simpa [h] using this
    have hex : ∃ k, |x k - xU k| = ρ := by
      by_contra hne
      push Not at hne
      have : ‖x - xU‖ < ρ := by
        rw [pi_norm_lt_iff hρ]
        intro k
        exact lt_of_le_of_ne (by simpa using hk k) (by simpa using hne k)
      exact absurd h this.ne
    obtain ⟨k, hk'⟩ := hex
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, k, ?_⟩
    · linarith [(abs_le.mp (hk j)).1]
    · linarith [(abs_le.mp (hk j)).2]
    · rcases abs_eq hρ.le |>.mp hk' with e | e
      · right; linarith
      · left; linarith
  · rintro ⟨⟨h1, h2⟩, k, hk⟩
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg hρ.le).mpr fun j => by
        simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h1 j, h2 j]
    · calc ρ = |x k - xU k| := by
            rcases hk with e | e
            · rw [e, abs_of_nonpos (by linarith)]; ring
            · rw [e, abs_of_nonneg (by linarith)]; ring
        _ = ‖(x - xU) k‖ := by simp
        _ ≤ ‖x - xU‖ := norm_le_pi_norm _ k

/-- **Chains on a sup-norm sphere** (Section 14, outer boundary): any two points of the sup-norm
sphere of radius `ρ` are joined by a `σ`-chain of at most `3 d ⌈2ρ/σ⌉₊` steps inside it. -/
theorem exists_stepChain_sphere {xU : Vec d} {ρ σ : ℝ} (hd : 2 ≤ d) (hρ : 0 < ρ) (hσ : 0 < σ)
    {p q : Vec d} (hp : p ∈ Metric.sphere xU ρ) (hq : q ∈ Metric.sphere xU ρ) :
    StepChain σ (Metric.sphere xU ρ) (3 * d * ⌈2 * ρ / σ⌉₊) p q := by
  rw [sphere_eq_boxBoundary xU hρ] at hp hq ⊢
  exact exists_stepChain_boxBoundary hσ hd (fun k => by linarith)
    (fun k => by linarith) hp hq

end IsotropicDrift.Foundations
