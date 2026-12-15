/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Moments1.CoreHitContact
import Mathlib.Tactic.Linarith

/-! # `E_j ⊆ 𝒲_j(z)` at one realization (Section 14)

`core_hit_subset_contact` assumes the hierarchy clause (ii) for the new labels of every
realization; the construction proves (H2) only on the realization space. Its proof uses the
hypothesis at the one realization `ω` in question, which is what is proved here.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (Section 14) If `ω` meets the core hit event and the new labels at `ω` satisfy the hierarchy
clauses, then `ω` is in the contact event. -/
theorem core_hit_subset_contact_at {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    (hd : 0 < d) {j : ℕ} (z : Fin d → ℤ) {ω : Realization d}
    (hH : IsAdmissibleHierarchy p.S j
      ((RepairCtx.ofRun p (good p kit run) run ω).nextLabels (j - 1)))
    (hbase : 500 ≤ p.S.r (j - 1) ^ (0.2 * p.K.tau p.α))
    (hhat : p.S.r (j - 1) ^ (-(2.25 * p.K.tau p.α)) < p.S.bigL (j - 1) ^ (-(1 / 4 : ℝ))) :
    ω ∈ coreHitEvent p kit run j z → ω ∈ contactEvent p kit run j z := by
  intro hω
  obtain ⟨hj, γ, hγ, co, hco, q, hq, hq'⟩ := hω
  obtain ⟨ξ, hξ, hcoξ⟩ := mem_iUnion₂.mp hco
  have hpos : 0 < co.radius := by
    have h0 := vecEuclideanNorm_nonneg (q - co.center)
    have h1 : vecEuclideanNorm (q - co.center) < 3.65 * co.radius := hq'
    linarith only [h0, h1]
  have hjn : j - 1 + 1 = j := by omega
  have hH' := hH
  rw [← hjn] at hH'
  obtain ⟨hin, hout⟩ := core_hit_geometry hd (RepairCtx.ofRun p (good p kit run) run ω) (j - 1) hH'
    hbase hhat hγ hξ hcoξ hpos
  refine ⟨γ, hγ, q, hq, hout (hin ?_)⟩
  change vecEuclideanNorm (q - co.center) < 3.65 * co.radius at hq'
  change vecEuclideanNorm (q - co.center) ≤ 3.7 * co.radius
  linarith only [hq', hpos]

end IsotropicDrift.Construction

end
