/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Proofs.RecordsBorelInstall.LocalFinite
import IsotropicDrift.Frozen.Defs.EBall
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Random balls: measurable graphs and the windows of a locally finite family (Section 13)

The repair balls `W_γ = B_{2R}(x_γ)` of the admitted groups form a locally finite random family.
For the exhausting windows `B_{k+1}(0)` the event that a random ball meets a window is measurable:
two open Euclidean balls meet iff both radii are positive and the centres are closer than the sum
of the radii.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Open Euclidean balls are open. -/
theorem recInst_isOpen_eBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- The graph of a random open Euclidean ball is measurable. -/
theorem recInst_measurableSet_graph_eBall {c : Ω → Vec d} {r : Ω → ℝ} (hc : Measurable c)
    (hr : Measurable r) : MeasurableSet {q : Ω × Vec d | q.2 ∈ eBall (c q.1) (r q.1)} :=
  measurableSet_lt (PDE.continuous_vecEuclideanNorm.measurable.comp
    (measurable_snd.sub (hc.comp measurable_fst))) (hr.comp measurable_fst)

/-- Two open Euclidean balls meet iff both radii are positive and the centres are closer than the
sum of the radii. -/
theorem recInst_eBall_inter_nonempty_iff (c c' : Vec d) (r r' : ℝ) :
    (eBall c r ∩ eBall c' r').Nonempty ↔
      0 < r ∧ 0 < r' ∧ vecEuclideanNorm (c - c') < r + r' := by
  constructor
  · rintro ⟨x, hx, hx'⟩
    have h1 : vecEuclideanNorm (x - c) < r := hx
    have h2 : vecEuclideanNorm (x - c') < r' := hx'
    refine ⟨(vecEuclideanNorm_nonneg _).trans_lt h1, (vecEuclideanNorm_nonneg _).trans_lt h2, ?_⟩
    have h3 := vecEuclideanNorm_add_le (c - x) (x - c')
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c x] at h3
    exact h3.trans_lt (add_lt_add h1 h2)
  · rintro ⟨hr, hr', h⟩
    have hs : 0 < r + r' := add_pos hr hr'
    refine ⟨c + (r / (r + r')) • (c' - c), ?_, ?_⟩
    · change vecEuclideanNorm (c + (r / (r + r')) • (c' - c) - c) < r
      rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos (div_pos hr hs),
        vecEuclideanNorm_sub_comm c' c, div_mul_eq_mul_div, div_lt_iff₀ hs]
      exact mul_lt_mul_of_pos_left h hr
    · change vecEuclideanNorm (c + (r / (r + r')) • (c' - c) - c') < r'
      have e : c + (r / (r + r')) • (c' - c) - c' = (r' / (r + r')) • (c - c') := by
        have h1 : r' / (r + r') = 1 - r / (r + r') := by
          rw [eq_sub_iff_add_eq, ← add_div, add_comm r' r, div_self hs.ne']
        rw [h1]
        module
      rw [e, vecEuclideanNorm_smul, abs_of_pos (div_pos hr' hs), div_mul_eq_mul_div,
        div_lt_iff₀ hs]
      exact mul_lt_mul_of_pos_left h hr'

/-- The exhausting windows `B_{k+1}(0)`. -/
def recInstWindow (d : ℕ) (k : ℕ) : Set (Vec d) := eBall 0 ((k : ℝ) + 1)

theorem recInst_window_measurable (k : ℕ) : MeasurableSet (recInstWindow d k) :=
  (isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

theorem recInst_window_cover : ⋃ k, recInstWindow d k = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (vecEuclideanNorm (x - 0))
  exact ⟨k, by change vecEuclideanNorm (x - 0) < (k : ℝ) + 1; linarith only [hk]⟩

/-- The event that a random ball meets the window `k` is measurable. -/
theorem recInst_measurableSet_ball_meets_window {c : Ω → Vec d} {r : Ω → ℝ}
    (hc : Measurable c) (hr : Measurable r) (k : ℕ) :
    MeasurableSet {ω | (eBall (c ω) (r ω) ∩ recInstWindow d k).Nonempty} := by
  unfold recInstWindow
  simp only [recInst_eBall_inter_nonempty_iff]
  exact (measurableSet_lt measurable_const hr).inter
    ((MeasurableSet.const _).inter (measurableSet_lt
      (PDE.continuous_vecEuclideanNorm.measurable.comp (hc.sub measurable_const)) (hr.add_const _)))

end IsotropicDrift.Proofs.RecordsBorelInstall

end
