/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Moments1.CoreHitGeometry
import IsotropicDrift.Foundations.RunObligations.InstallNeighborhood
import IsotropicDrift.Proofs.Probability.ContactGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The core hit event lies in the contact event (Section 14)

`core_hit_geometry` is the chain `B̄_{3.7 r_core}(y) ⊆ B_{r̃_ξ}(x_ξ) ⊆ W_γ` of Section 14;
`core_hit_subset_contact` is `E_j ⊆ 𝒲_j(z)`.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem norm_sub_triangle' (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  convert vecEuclideanNorm_add_le (x - y) (y - z) using 2
  abel

private theorem one_le_cRad' (d : ℕ) : 1 ≤ cRad d := by
  unfold cRad
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [hp]

/-- (Section 14) For a core `co` of a candidate `ξ` of an admitted group `γ` at output `n + 1`:
`B̄_{3.7 r_core}(y) ⊆ B_{r̃_ξ}(x_ξ) ⊆ W_γ`. The hypotheses are the hierarchy clause (ii) at
stage `n + 1` for the new labels (`hH`), the base-scale bound `r_n^{.2τ} ≥ 500` (`hbase`) and
`r_n^{-2.25τ} < L_n^{-1/4}` (`hhat`, Section 14). -/
theorem core_hit_geometry (hd : 0 < d) (c : RepairCtx d) (n : ℕ)
    (hH : IsAdmissibleHierarchy c.p.S (n + 1) (c.nextLabels n))
    (hbase : 500 ≤ c.p.S.r n ^ (0.2 * c.p.K.tau c.p.α))
    (hhat : c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) < c.p.S.bigL n ^ (-(1 / 4 : ℝ)))
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) {ξ : CandBall d} (hξ : ξ ∈ γ.ancestry)
    {co : CoreBall d} (hco : co ∈ ξ.ancestry) (hpos : 0 < co.radius) :
    closedEBall co.center (3.7 * co.radius) ⊆ eBall ξ.center ξ.radius ∧
      eBall ξ.center ξ.radius ⊆ repairBall γ := by
  have hξc := (contactGroup_candidate_data hγ).1 ξ hξ
  have hcand := c.candidate_core_ball hd hξc.1 hco hpos
  have hgr := c.group_candidate_ball hd hγ hξ
  have hrn : 0 < c.p.S.r n := by unfold ScaleParameters.r; positivity
  have hrn1 : 0 < c.p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hU1 : 0 < c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9) := by
    have : 0 < c.p.S.r (n + 1 - 9) := by unfold ScaleParameters.r; positivity
    positivity
  have hU2 : 500 * co.radius ≤ c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius :=
    mul_le_mul_of_nonneg_right (by norm_num at hbase ⊢; exact hbase) hpos.le
  have hUle := le_max_right (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9))
    (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius)
  have hUpos := lt_of_lt_of_le hU1 (le_max_left (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) *
    c.p.S.r (n + 1 - 9)) (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius))
  set U := max (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9))
    (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius) with hU
  have hxi_pos : 0 < ξ.radius := by
    have := vecEuclideanNorm_nonneg (co.center - ξ.center)
    linarith only [hcand, hUpos, this]
  constructor
  · intro q hq
    change vecEuclideanNorm (q - co.center) ≤ 3.7 * co.radius at hq
    change vecEuclideanNorm (q - ξ.center) < ξ.radius
    have h := norm_sub_triangle' q co.center ξ.center
    linarith only [h, hq, hcand, hU2, hUle, hUpos, hpos]
  · -- the label of `ξ` has the radius bound of the hierarchy (Section 14)
    have hlab : (⟨ξ.center, ξ.radius, n + 1⟩ : Label d) ∈ c.nextLabels n :=
      Or.inr ⟨γ, hγ, ξ, hξ, rfl⟩
    have hbd := (hH.2.2.1 _ hlab).2
    simp only [Nat.add_sub_cancel] at hbd
    have hξ1 : ξ.radius ≤ cRad d * ξ.radius :=
      le_mul_of_one_le_left hxi_pos.le (one_le_cRad' d)
    have hξL : ξ.radius < c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) := by
      calc ξ.radius ≤ c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r (n + 1) :=
            hξ1.trans hbd
        _ < _ := mul_lt_mul_of_pos_right hhat hrn1
    intro q hq
    change vecEuclideanNorm (q - ξ.center) < ξ.radius at hq
    change vecEuclideanNorm (q - γ.center) < 2 * γ.radius
    have h := norm_sub_triangle' q ξ.center γ.center
    have hLr : 0 < c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) := by
      unfold ScaleParameters.bigL ScaleParameters.r; positivity
    have hgpos : 0 < γ.radius := c.install_radius_pos n hd hγ
    linarith only [h, hq, hgr, hξL, hgpos, hLr]

/-- (Section 14) `E_j ⊆ 𝒲_j(z)`: the observation cube meeting `B_{3.65 r_core}(y)` for a core of a group
admitted at `j` means that it meets that group's repair ball. -/
theorem core_hit_subset_contact {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    (hd : 0 < d) {j : ℕ} (z : Fin d → ℤ)
    (hH : ∀ ω : Realization d, IsAdmissibleHierarchy p.S j
      ((RepairCtx.ofRun p (good p kit run) run ω).nextLabels (j - 1)))
    (hbase : 500 ≤ p.S.r (j - 1) ^ (0.2 * p.K.tau p.α))
    (hhat : p.S.r (j - 1) ^ (-(2.25 * p.K.tau p.α)) < p.S.bigL (j - 1) ^ (-(1 / 4 : ℝ)))
    :
    coreHitEvent p kit run j z ⊆ contactEvent p kit run j z := by
  intro ω hω
  obtain ⟨hj, γ, hγ, co, hco, q, hq, hq'⟩ := hω
  obtain ⟨ξ, hξ, hcoξ⟩ := mem_iUnion₂.mp hco
  have hpos : 0 < co.radius := by
    have h0 := vecEuclideanNorm_nonneg (q - co.center)
    have h1 : vecEuclideanNorm (q - co.center) < 3.65 * co.radius := hq'
    linarith only [h0, h1]
  have hjn : j - 1 + 1 = j := by omega
  have hH' := hH ω
  rw [← hjn] at hH'
  obtain ⟨hin, hout⟩ := core_hit_geometry hd (RepairCtx.ofRun p (good p kit run) run ω) (j - 1) hH'
    hbase hhat hγ hξ hcoξ hpos
  refine ⟨γ, hγ, q, hq, hout (hin ?_)⟩
  change vecEuclideanNorm (q - co.center) < 3.65 * co.radius at hq'
  change vecEuclideanNorm (q - co.center) ≤ 3.7 * co.radius
  linarith only [hq', hpos]

end IsotropicDrift.Construction

end
