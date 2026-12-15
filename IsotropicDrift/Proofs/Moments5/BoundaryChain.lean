/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments5.ChainCover
public import IsotropicDrift.Proofs.Moments5.Packing
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chaining over the boundary of a fill (Section 14, "Fill boundaries")

Center the balls `B_{s/2}(x_ν)` on a maximal `s/2`-separated subset of `∂Σ̂`, so that they cover it.
Since `∂Σ̂` is connected (property (a)), the overlap graph is connected, so the oscillation of
`g = log v` on `∂Σ̂` is at most `N_ball K`, with `K` the oscillation bound of `e.mom.ratio` on each
ball. If `∂Σ̂` lies in the union of the cubes `1.5q`, `q ∈ Q`, each of which holds at most
`(2ϱ√d/(s/2)+1)^d` centers, then `N_ball ≤ C #Q`.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem sparse_isOpen_eBall (x : Vec d) (ε : ℝ) : IsOpen (IsotropicDrift.eBall x ε) := by
  have : IsotropicDrift.eBall x ε = (fun y => vecEuclideanNorm (y - x)) ⁻¹' Set.Iio ε := rfl
  rw [this]
  exact isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

/-- **Chaining over a connected boundary.** `P` is compact and connected, `|g y - g w| ≤ K` on every
ball `B_{s/2}(z)`, `z ∈ P`, and `P ⊆ ⋃_{q ∈ Q} closedBall (c q) ϱ` (sup norm). Then there is a
natural number `N ≤ #Q (4ϱ√d/s + 1)^d` with `|g x - g y| ≤ N K` on `P`. -/
theorem boundary_osc_of_cover (hd : 0 < d) {P : Set (Vec d)} (hPc : IsCompact P)
    (hPconn : IsPreconnected P) {s : ℝ} (hs : 0 < s) (g : Vec d → ℝ) {K : ℝ}
    (hK : ∀ z ∈ P, ∀ y ∈ IsotropicDrift.eBall z (s / 2), ∀ w ∈ IsotropicDrift.eBall z (s / 2),
      |g y - g w| ≤ K)
    {ι : Type*} (Q : Finset ι) (c : ι → Vec d) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (hPQ : P ⊆ ⋃ q ∈ Q, Metric.closedBall (c q) ϱ) :
    ∃ N : ℕ, (N : ℝ) ≤ Q.card * (4 * ϱ * Real.sqrt d / s + 1) ^ d ∧
      ∀ x ∈ P, ∀ y ∈ P, |g x - g y| ≤ N * K := by
  classical
  obtain ⟨S, hSP, hsep, hcov⟩ := exists_separated_cover hd P hPc.isBounded (half_pos hs)
  refine ⟨S.card, ?_, ?_⟩
  · have hsub : S ⊆ Q.biUnion fun q => S.filter fun x => ‖x - c q‖ ≤ ϱ := by
      intro x hx
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hPQ (hSP hx))
      refine Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxq
    have hq : ∀ q ∈ Q, ((S.filter fun x => ‖x - c q‖ ≤ ϱ).card : ℝ) ≤
        (4 * ϱ * Real.sqrt d / s + 1) ^ d := by
      intro q _
      have := packing_card_le hd (S.filter fun x => ‖x - c q‖ ≤ ϱ) (half_pos hs) hϱ
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
      refine this.trans_eq ?_
      congr 1; field_simp; ring
    calc (S.card : ℝ) ≤ ((Q.biUnion fun q => S.filter fun x => ‖x - c q‖ ≤ ϱ).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Q, ((S.filter fun x => ‖x - c q‖ ≤ ϱ).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q, (4 * ϱ * Real.sqrt d / s + 1) ^ d := Finset.sum_le_sum hq
      _ = Q.card * (4 * ϱ * Real.sqrt d / s + 1) ^ d := by simp
  · have := chain_connected_cover (ι := S) (fun ν => IsotropicDrift.eBall (ν : Vec d) (s / 2))
      (fun ν => sparse_isOpen_eBall _ _) hPconn ?_ g (K := K) ?_
    · simpa using this
    · intro x hx
      obtain ⟨ν, hν, hxν⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨ν, hν⟩, hxν⟩
    · intro ν y hy z hz
      exact hK ν (hSP ν.2) y hy z hz

end IsotropicDrift.Construction

end
