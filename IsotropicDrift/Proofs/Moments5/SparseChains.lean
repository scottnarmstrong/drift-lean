/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments5.BoundaryChain
public import IsotropicDrift.Proofs.Moments5.ChainSphere
public import IsotropicDrift.Proofs.Moments5.BallDrift
public import IsotropicDrift.Proofs.Moments5.CellCount
public import IsotropicDrift.Proofs.Moments5.ZCover
public import IsotropicDrift.Proofs.Moments5.IntervalVol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two chains of the sparse comparison (Section 14)

The chaining of `e.mom.ratio` over balls `B_{s/2}(x_ν)` whose doubles lie in `4U` and meet only
unmarked cells, for the boundaries of the maximal fills (`s = .12 r`) and for the outer boundary
(`s = w/4`). Each ball contributes at most
`K(s) = C_R (1 + T₀³ √(s R √d) ‖Δ‖_{L̲^{2d}(4U)})`, by `‖Δ‖_{L̲^{2d}(B_{2s})} ≤ C (R/s)^{1/2}‖Δ‖`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The oscillation bound on a single ball of a chain: `e.mom.ratio` together with
`‖Δ‖_{L̲^{2d}(B_{2s})} ≤ C (R/s)^{1/2}‖Δ‖_{L̲^{2d}(4U)}`. -/
theorem sparse_ratio_K (hd : 0 < d) {xU : Vec d} {R s CR T0 : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hCR : 0 ≤ CR) (hT0 : 1 ≤ T0) (v Δn : Vec d → ℝ) (z : Vec d)
    (hsub : IsotropicDrift.eBall z (2 * s) ⊆ IsotropicDrift.cube xU (4 * R))
    (hΔm : AEStronglyMeasurable Δn (volume.restrict (IsotropicDrift.cube xU (4 * R))))
    (hΔfin : avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn ≠ ∞)
    (hrat : ∀ y ∈ IsotropicDrift.eBall z (s / 2), ∀ y' ∈ IsotropicDrift.eBall z (s / 2),
      |Real.log (v y) - Real.log (v y')| ≤
        CR * (1 + T0 ^ 3 * s * (avgLpNorm (2 * d : ℕ) (IsotropicDrift.eBall z (2 * s)) Δn).toReal)) :
    ∀ y ∈ IsotropicDrift.eBall z (s / 2), ∀ y' ∈ IsotropicDrift.eBall z (s / 2),
      |Real.log (v y) - Real.log (v y')| ≤
        CR * (1 + T0 ^ 3 * (Real.sqrt (s * R * Real.sqrt d) *
          (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn).toReal)) := by
  intro y hy y' hy'
  refine (hrat y hy y' hy').trans ?_
  have hb := sparse_ball_drift_le hd hR hs hsub hΔm hΔfin
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCR
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- **Fill boundaries** (Section 14). The boundary of each maximal fill is chained by balls
`B_{s/2}(x_ν)`, `s = .12 r`, centered on it: there are `N_j ≤ #Q_j (25√d + 1)^d` of them and
`|log v x - log v y| ≤ N_j K` on `∂H_j`. Needs `H_j ⊆ V`, `R_* ≤ 1.9 R`, the separation property (c),
the cover `∂H_j ⊆ ⋃_{q ∈ Q_j} 1.5q` and the connectedness (a) of `∂H_j`. -/
theorem sparse_fill_osc (hd : 0 < d) {xU : Vec d} {r R LU Lh Rs CR T0 : ℝ} (hr : 0 < r)
    (hR : R = LU * r) (hLU : 1000 ≤ LU) (hLh : LU ≤ Lh) (hRs : Rs ≤ 19 / 10 * R)
    (hCR : 0 ≤ CR) (hT0 : 1 ≤ T0) (v Δn : Vec d → ℝ)
    (marked : (Fin d → ℤ) → Prop) (M : Finset (Fin d → ℤ))
    (hM : ∀ q, marked q → (momCell r q ∩ IsotropicDrift.cube xU (4 * R)).Nonempty → q ∈ M)
    (hΔm : AEStronglyMeasurable Δn (volume.restrict (IsotropicDrift.cube xU (4 * R))))
    (hΔfin : avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn ≠ ∞)
    (hratio : ∀ (x₀ : Vec d) (s : ℝ), r / 100 ≤ s → s ≤ Lh * r →
      IsotropicDrift.eBall x₀ (2 * s) ⊆ IsotropicDrift.cube xU (4 * R) →
      (∀ j, marked j → Disjoint (momCell r j) (IsotropicDrift.eBall x₀ (2 * s))) →
      ∀ y ∈ IsotropicDrift.eBall x₀ (s / 2), ∀ y' ∈ IsotropicDrift.eBall x₀ (s / 2),
        |Real.log (v y) - Real.log (v y')| ≤
          CR * (1 + T0 ^ 3 * s *
            (avgLpNorm (2 * d : ℕ) (IsotropicDrift.eBall x₀ (2 * s)) Δn).toReal))
    {H : Set (Vec d)} (hHc : IsCompact H) (hHV : H ⊆ Metric.ball xU Rs)
    (hconn : IsPreconnected (frontier H))
    (hc : ∀ x ∈ frontier H, ∀ q ∈ M, ∀ y ∈ momCell r q, r / 4 ≤ ‖x - y‖)
    (Q : Finset (Fin d → ℤ))
    (hcover : frontier H ⊆ ⋃ q ∈ Q, Metric.closedBall (r • latticePoint q) (3 * r / 4)) :
    ∃ N : ℕ, (N : ℝ) ≤ Q.card * (25 * Real.sqrt d + 1) ^ d ∧
      ∀ x ∈ frontier H, ∀ y ∈ frontier H, |Real.log (v x) - Real.log (v y)| ≤
        N * (CR * (1 + T0 ^ 3 * (Real.sqrt (12 / 100 * r * R * Real.sqrt d) *
          (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn).toReal))) := by
  have hR0 : 0 < R := by rw [hR]; exact mul_pos (by linarith only [hLU]) hr
  have hs : (0 : ℝ) < 12 / 100 * r := by positivity
  have hfrH : frontier H ⊆ H := by
    simpa [hHc.isClosed.closure_eq] using (frontier_subset_closure (s := H))
  have hfc : IsCompact (frontier H) := hHc.of_isClosed_subset isClosed_frontier hfrH
  have hcube : IsotropicDrift.cube xU (4 * R) = Metric.ball xU (4 * R / 2) :=
    sparse_cube_eq_ball xU (by positivity)
  have hz' : ∀ z ∈ frontier H, ∀ y ∈ IsotropicDrift.eBall z (2 * (12 / 100 * r)),
      y ∈ IsotropicDrift.cube xU (4 * R) := by
    intro z hz y hy
    have hzV := hHV (hfrH hz)
    rw [Metric.mem_ball, dist_eq_norm] at hzV
    have hy' : ‖y - z‖ < 2 * (12 / 100 * r) :=
      lt_of_le_of_lt (norm_le_vecEuclideanNorm _) hy
    rw [hcube, Metric.mem_ball, dist_eq_norm]
    calc ‖y - xU‖ = ‖(y - z) + (z - xU)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - z‖ + ‖z - xU‖ := norm_add_le _ _
      _ < 4 * R / 2 := by
        have : 24 / 100 * r ≤ 1 / 10 * R := by rw [hR]; nlinarith only [hLU, hr]
        linarith only [hy', hzV, hRs, this]
  have hK : ∀ z ∈ frontier H, ∀ y ∈ IsotropicDrift.eBall z (12 / 100 * r / 2),
      ∀ y' ∈ IsotropicDrift.eBall z (12 / 100 * r / 2),
      |(fun x => Real.log (v x)) y - (fun x => Real.log (v x)) y'| ≤
        CR * (1 + T0 ^ 3 * (Real.sqrt (12 / 100 * r * R * Real.sqrt d) *
          (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn).toReal)) := by
    intro z hz y hy y' hy'
    have hsub : IsotropicDrift.eBall z (2 * (12 / 100 * r)) ⊆ IsotropicDrift.cube xU (4 * R) :=
      fun y hy => hz' z hz y hy
    refine sparse_ratio_K hd hR0 hs hCR hT0 v Δn z hsub hΔm hΔfin ?_ y hy y' hy'
    intro w hw w' hw'
    refine hratio z (12 / 100 * r) (by linarith only [hr]) ?_ hsub ?_ w hw w' hw'
    · exact mul_le_mul_of_nonneg_right (by linarith only [hLh, hLU]) hr.le
    · intro q hq
      rw [Set.disjoint_left]
      intro y hyq hyB
      have hqM : q ∈ M := hM q hq ⟨y, hyq, hz' z hz y hyB⟩
      have h1 := hc z hz q hqM y hyq
      have h2 : ‖y - z‖ < 2 * (12 / 100 * r) := lt_of_le_of_lt (norm_le_vecEuclideanNorm _) hyB
      rw [norm_sub_rev] at h1
      linarith only [h1, h2, hr]
  obtain ⟨N, hN1, hN2⟩ := boundary_osc_of_cover hd hfc hconn hs (fun x => Real.log (v x)) hK Q
    (fun q => r • latticePoint q) (by positivity : (0 : ℝ) ≤ 3 * r / 4) hcover
  refine ⟨N, ?_, hN2⟩
  have e : 4 * (3 * r / 4) * Real.sqrt d / (12 / 100 * r) = 25 * Real.sqrt d := by
    field_simp; norm_num
  rwa [e] at hN1

/-- **Outer boundary** (Section 14). `∂V` is chained by balls `B_{s/2}(x_ν)`, `s = w/4`, centered on it,
whose doubles lie in the shell `A_* ∩ 4U` and so meet only unmarked cells. -/
theorem sparse_outer_osc (hd : 2 ≤ d) {xU : Vec d} {r R LU Lh Rs w CR T0 : ℝ} (hr : 0 < r)
    (hR : R = LU * r) (hLU : 1000 ≤ LU) (hLh : LU ≤ Lh)
    (hRs1 : 155 / 100 * R ≤ Rs - w / 2) (hRs2 : Rs + w / 2 ≤ 19 / 10 * R)
    (hCR : 0 ≤ CR) (hT0 : 1 ≤ T0) (v Δn : Vec d → ℝ)
    (marked : (Fin d → ℤ) → Prop) (M : Finset (Fin d → ℤ))
    (hw : 33 / 100 * R / (1 + (M.card : ℝ)) ≤ w)
    (hsparse : (M.card : ℝ) ≤ LU / 100)
    (hM : ∀ q, marked q → (momCell r q ∩ IsotropicDrift.cube xU (4 * R)).Nonempty → q ∈ M)
    (hshell : ∀ q ∈ M, ∀ y ∈ Metric.closedBall (r • latticePoint q) (3 * r / 4),
      w / 2 ≤ |‖y - xU‖ - Rs|)
    (hΔm : AEStronglyMeasurable Δn (volume.restrict (IsotropicDrift.cube xU (4 * R))))
    (hΔfin : avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn ≠ ∞)
    (hratio : ∀ (x₀ : Vec d) (s : ℝ), r / 100 ≤ s → s ≤ Lh * r →
      IsotropicDrift.eBall x₀ (2 * s) ⊆ IsotropicDrift.cube xU (4 * R) →
      (∀ j, marked j → Disjoint (momCell r j) (IsotropicDrift.eBall x₀ (2 * s))) →
      ∀ y ∈ IsotropicDrift.eBall x₀ (s / 2), ∀ y' ∈ IsotropicDrift.eBall x₀ (s / 2),
        |Real.log (v y) - Real.log (v y')| ≤
          CR * (1 + T0 ^ 3 * s *
            (avgLpNorm (2 * d : ℕ) (IsotropicDrift.eBall x₀ (2 * s)) Δn).toReal)) :
    ∀ p q : Vec d, ‖p - xU‖ = Rs → ‖q - xU‖ = Rs →
      |Real.log (v p) - Real.log (v q)| ≤ 3 * (((⌊Real.sqrt d * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) *
        (CR * (1 + T0 ^ 3 * (Real.sqrt (w / 4 * R * Real.sqrt d) *
          (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn).toReal)))) := by
  intro p q hp hq
  have hLU0 : 0 < LU := by linarith only [hLU]
  have hR0 : 0 < R := by rw [hR]; exact mul_pos hLU0 hr
  have hm0 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  have hw0 : 0 < w := by
    refine lt_of_lt_of_le ?_ hw
    positivity
  -- lower and upper bounds on `w`
  have hwlow : 4 * r / 100 ≤ w := by
    have h1 : 1 + (M.card : ℝ) ≤ LU / 50 := by linarith only [hsparse, hLU]
    have h2 : 33 / 100 * R / (LU / 50) ≤ 33 / 100 * R / (1 + (M.card : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h1
    have h3 : 33 / 100 * R / (LU / 50) = 33 / 100 * 50 * r := by
      rw [hR]; field_simp
    nlinarith only [h2, h3, hw, hr]
  have hwhigh : w ≤ 35 / 100 * R := by linarith only [hRs1, hRs2]
  have hcube : IsotropicDrift.cube xU (4 * R) = Metric.ball xU (4 * R / 2) :=
    sparse_cube_eq_ball xU (by positivity)
  have hz' : ∀ z, ‖z - xU‖ = Rs → ∀ y ∈ IsotropicDrift.eBall z (2 * (w / 4)),
      y ∈ IsotropicDrift.cube xU (4 * R) := by
    intro z hz y hy
    have hy' : ‖y - z‖ < 2 * (w / 4) := lt_of_le_of_lt (norm_le_vecEuclideanNorm _) hy
    rw [hcube, Metric.mem_ball, dist_eq_norm]
    calc ‖y - xU‖ = ‖(y - z) + (z - xU)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - z‖ + ‖z - xU‖ := norm_add_le _ _
      _ < 4 * R / 2 := by linarith only [hy', hz, hRs2, hR0]
  have hK : ∀ z : Vec d, ‖z - xU‖ = Rs → ∀ w' : Vec d, vecEuclideanNorm (w' - z) < w / 8 →
      |Real.log (v z) - Real.log (v w')| ≤ CR * (1 + T0 ^ 3 * (Real.sqrt (w / 4 * R * Real.sqrt d) *
        (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn).toReal)) := by
    intro z hz w' hw'
    have hsub : IsotropicDrift.eBall z (2 * (w / 4)) ⊆ IsotropicDrift.cube xU (4 * R) :=
      fun y hy => hz' z hz y hy
    have hs : 0 < w / 4 := by positivity
    have hmem : ∀ y, vecEuclideanNorm (y - z) < w / 4 / 2 → y ∈ IsotropicDrift.eBall z (w / 4 / 2) :=
      fun y hy => hy
    refine sparse_ratio_K (by omega) hR0 hs hCR hT0 v Δn z hsub hΔm hΔfin ?_ z ?_ w' ?_
    · intro y hy y' hy'
      refine hratio z (w / 4) (by linarith only [hwlow]) ?_ hsub ?_ y hy y' hy'
      · rw [hR] at hwhigh
        nlinarith only [hwhigh, hLh, hLU, hr]
      · intro j hj
        rw [Set.disjoint_left]
        intro y hyq hyB
        have hjM : j ∈ M := hM j hj ⟨y, hyq, hz' z hz y hyB⟩
        have hcl : y ∈ Metric.closedBall (r • latticePoint j) (3 * r / 4) := by
          rw [sparse_momCell_eq_closedBall hr] at hyq
          exact Metric.closedBall_subset_closedBall (by linarith only [hr]) hyq
        have h1 := hshell j hjM y hcl
        have h2 : ‖y - z‖ < 2 * (w / 4) := lt_of_le_of_lt (norm_le_vecEuclideanNorm _) hyB
        have h3 : |‖y - xU‖ - Rs| ≤ ‖y - z‖ := by
          rw [← hz]
          calc |‖y - xU‖ - ‖z - xU‖| ≤ ‖(y - xU) - (z - xU)‖ := abs_norm_sub_norm_le _ _
            _ = ‖y - z‖ := by rw [sub_sub_sub_cancel_right]
        linarith only [h1, h2, h3]
    · exact hmem z (by rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; positivity)
    · exact hmem w' (by linarith only [hw'])
  have hρ : 0 < w / 8 := by positivity
  exact (chain_cube_sphere (fun x => Real.log (v x)) hd (by linarith only [hRs1, hw0, hR0] :
    0 < Rs) hρ hK hp hq)

end IsotropicDrift.Construction

end
