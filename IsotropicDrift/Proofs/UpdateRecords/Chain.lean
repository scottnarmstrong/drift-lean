/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Chains of overlapping balls about finitely many centers (Section 11)

A chain in a finite set of centers whose consecutive centers are at distance at most `2ρ` joins
its ends at distance at most `2ρ (card - 1)`.
-/

public section

open PDE

namespace IsotropicDrift.Construction.UpdateRecords

variable {d : ℕ} {ι : Type*}

/-- The graph on the centers in `V` joining two of them at distance at most `2ρ`. -/
private def centerGraph (V : Finset ι) (c : ι → Vec d) (ρ : ℝ) : SimpleGraph ι where
  Adj a b := a ≠ b ∧ a ∈ V ∧ b ∈ V ∧ vecEuclideanNorm (c a - c b) ≤ 2 * ρ
  symm := ⟨fun a b h => ⟨h.1.symm, h.2.2.1, h.2.1, by
    rw [vecEuclideanNorm_sub_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem walk_bound {V : Finset ι} {c : ι → Vec d} {ρ : ℝ} {a b : ι}
    (q : (centerGraph V c ρ).Walk a b) :
    vecEuclideanNorm (c a - c b) ≤ 2 * ρ * q.length := by
  induction q with
  | nil => simp [vecEuclideanNorm_eq_zero_iff.mpr]
  | @cons u v w h q ih =>
    have ht := norm_sub_triangle (c u) (c v) (c w)
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add_one]
    linarith only [ht, ih, h.2.2.2]

private theorem walk_support_mem {V : Finset ι} {c : ι → Vec d} {ρ : ℝ} {a b : ι}
    (q : (centerGraph V c ρ).Walk a b) (ha : a ∈ V) : ∀ x ∈ q.support, x ∈ V := by
  induction q with
  | nil =>
    intro x hx
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ ha
  | cons h q ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact ih h.2.2.1 x hx

/-- The ends of a chain in `V` are at distance at most `2ρ (|V| - 1)`. -/
theorem chain_dist_le {V : Finset ι} {c : ι → Vec d} {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ι} (ha : a ∈ V)
    (h : Relation.ReflTransGen
      (fun u v => u ∈ V ∧ v ∈ V ∧ vecEuclideanNorm (c u - c v) ≤ 2 * ρ) a b) :
    vecEuclideanNorm (c a - c b) ≤ 2 * ρ * ((V.card : ℝ) - 1) := by
  classical
  have hreach : (centerGraph V c ρ).Reachable a b := by
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail u v _ huv ih =>
      by_cases he : u = v
      · exact he ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨he, huv⟩)
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  have hlen : q.length + 1 ≤ V.card := by
    rw [← SimpleGraph.Walk.length_support, ← List.toFinset_card_of_nodup hq.support_nodup]
    exact Finset.card_le_card fun x hx =>
      walk_support_mem q ha x (List.mem_toFinset.mp hx)
  have hlen' : (q.length : ℝ) ≤ (V.card : ℝ) - 1 := by
    have h : (q.length : ℝ) + 1 ≤ V.card := by exact_mod_cast hlen
    linarith only [h]
  exact (walk_bound q).trans (mul_le_mul_of_nonneg_left hlen' (by positivity))

end IsotropicDrift.Construction.UpdateRecords
