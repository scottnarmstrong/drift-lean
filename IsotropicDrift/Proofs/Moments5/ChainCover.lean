/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chaining over a connected cover (Section 14)

"The overlap graph is connected by (a)": if a preconnected set `P` is covered by finitely many open
sets `B ν`, then any two of its points are joined by a chain of at most `N = #ι` of them in which
consecutive sets meet inside `P`. Consequently, if a function `g` has oscillation at most `K` on
every `B ν`, then `|g x - g y| ≤ N K` for `x, y ∈ P`. This is the deterministic core of the
chaining of `e.mom.ratio` over balls `B_{s/2}(x_ν)` in Step 4 of the proof of `p.moments`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {X : Type*} {ι : Type*}

/-- The overlap graph of a family of sets, relative to `P`: two sets are adjacent if they meet
inside `P`. -/
private def overlapGraph (B : ι → Set X) (P : Set X) : SimpleGraph ι :=
  SimpleGraph.fromRel fun ν μ => (B ν ∩ B μ ∩ P).Nonempty

private theorem overlapGraph_walk_osc (B : ι → Set X) (P : Set X) (g : X → ℝ) (K : ℝ)
    (hK : ∀ ν, ∀ y ∈ B ν, ∀ z ∈ B ν, |g y - g z| ≤ K) {u v : ι}
    (p : (overlapGraph B P).Walk u v) :
    ∀ a ∈ B u, ∀ y ∈ B v, |g a - g y| ≤ (p.length + 1) * K := by
  induction p with
  | nil => intro a ha y hy; simpa using hK _ a ha y hy
  | @cons u u' v hadj p ih =>
    intro a ha y hy
    have hz : ∃ z, z ∈ B u ∩ B u' := by
      rcases hadj with ⟨-, h | h⟩
      · obtain ⟨z, hz, -⟩ := h; exact ⟨z, hz⟩
      · obtain ⟨z, hz, -⟩ := h; exact ⟨z, hz.2, hz.1⟩
    obtain ⟨z, hzu, hzu'⟩ := hz
    have h1 := hK u a ha z hzu
    have h2 := ih z hzu' y hy
    have e : g a - g y = (g a - g z) + (g z - g y) := by ring
    have hlen : ((p.cons hadj).length : ℝ) + 1 = 1 + ((p.length : ℝ) + 1) := by
      rw [SimpleGraph.Walk.length_cons]; push_cast; ring
    rw [e, hlen]
    nlinarith only [abs_add_le (g a - g z) (g z - g y), h1, h2]

/-- **Chaining over a connected cover.** A preconnected set `P` is covered by finitely many sets
`B ν`, each open, on each of which `g` has oscillation at most `K`. Then
`|g x - g y| ≤ #ι · K` for all `x, y ∈ P`. -/
theorem chain_connected_cover [TopologicalSpace X] [Fintype ι] (B : ι → Set X)
    (hB : ∀ ν, IsOpen (B ν)) {P : Set X} (hP : IsPreconnected P) (hcov : P ⊆ ⋃ ν, B ν)
    (g : X → ℝ) {K : ℝ} (hK : ∀ ν, ∀ y ∈ B ν, ∀ z ∈ B ν, |g y - g z| ≤ K) :
    ∀ x ∈ P, ∀ y ∈ P, |g x - g y| ≤ Fintype.card ι * K := by
  classical
  intro x hx y hy
  obtain ⟨ν₀, hν₀⟩ := mem_iUnion.mp (hcov hx)
  have hK0 : 0 ≤ K := by simpa using hK ν₀ x hν₀ x hν₀
  let G := overlapGraph B P
  -- every point of `P` lies in a set reachable from `ν₀`
  have hreach : ∀ y ∈ P, ∃ μ, G.Reachable ν₀ μ ∧ y ∈ B μ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y₀, hy₀P, hy₀⟩ := hcon
    let u : Set X := ⋃ μ ∈ {μ | G.Reachable ν₀ μ}, B μ
    let w : Set X := ⋃ μ ∈ {μ | ¬ G.Reachable ν₀ μ}, B μ
    have hu : IsOpen u := isOpen_biUnion fun μ _ => hB μ
    have hw : IsOpen w := isOpen_biUnion fun μ _ => hB μ
    have hPuw : P ⊆ u ∪ w := by
      intro z hz
      obtain ⟨μ, hμ⟩ := mem_iUnion.mp (hcov hz)
      by_cases h : G.Reachable ν₀ μ
      · exact Or.inl (mem_iUnion₂.mpr ⟨μ, h, hμ⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨μ, h, hμ⟩)
    have hxu : (P ∩ u).Nonempty := ⟨x, hx, mem_iUnion₂.mpr ⟨ν₀, SimpleGraph.Reachable.refl _, hν₀⟩⟩
    have hyw : (P ∩ w).Nonempty := by
      obtain ⟨μ, hμ⟩ := mem_iUnion.mp (hcov hy₀P)
      exact ⟨y₀, hy₀P, mem_iUnion₂.mpr ⟨μ, fun h => hy₀ μ h hμ, hμ⟩⟩
    obtain ⟨z, hzP, hzu, hzw⟩ := hP u w hu hw hPuw hxu hyw
    obtain ⟨μ, hμ, hzμ⟩ := mem_iUnion₂.mp hzu
    obtain ⟨μ', hμ', hzμ'⟩ := mem_iUnion₂.mp hzw
    have hne : μ ≠ μ' := fun h => hμ' (h ▸ hμ)
    have hadj : G.Adj μ μ' := ⟨hne, Or.inl ⟨z, ⟨hzμ, hzμ'⟩, hzP⟩⟩
    exact hμ' (hμ.trans hadj.reachable)
  obtain ⟨μ, hμr, hyμ⟩ := hreach y hy
  obtain ⟨p, hp⟩ := hμr.exists_isPath
  have hlen : p.length < Fintype.card ι := hp.length_lt
  have hosc := overlapGraph_walk_osc B P g K hK p x hν₀ y hyμ
  refine hosc.trans ?_
  have : (p.length : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hlen
  exact mul_le_mul_of_nonneg_right this hK0

end IsotropicDrift.Construction

end
