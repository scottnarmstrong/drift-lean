/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.RecordCost
public import IsotropicDrift.Proofs.Moments9.Record
import Mathlib.Tactic.Linarith

/-!
# The counts of the realized record (Section 14)

For the record `Π_*` of the tree:

* `mom9_record_count`: `∑ n_i` is the number of cubes of the tree;
* `mom9_record_legTotal`: `N_leg` is the number of cells on all legs of the tree;
* `mom9_record_marks`, `mom9_record_markSum`: `B_h` is the number of marked cells of level `h`
  meeting `⋃_{U ∈ 𝒬_{h+1}} 4U`; `mom9_record_cubeMarks`: `m(U)`;
* `mom9_record_visits`: **e.mom.count**, `N_leg ≤ 2I + C₁ ∑_{h<I} B_h`;
* `mom9_record_dense`: a dense cube `U` of level `i` has `m(U) > L_{i-1}/(100√d)`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ} {E : Env d} {C : Choice d} {R : Root d} {k M : ℕ}
  {T : Finset ((Fin d → ℤ) × ℕ)}

theorem mom9_record_count (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) :
    mom7Count (mom9Record hR hA hk hM hT) = ∑ i ∈ range (R.I + 1), (E.Q C R i).card := by
  rw [mom7Count, hk]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k + 1 := by
    have := mem_range.mp hi
    omega
  rw [mom9_record_cubes hR hA hk hM hT hi', mom9_card_idxs hR (by omega)]

theorem mom9_record_legTotal (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) :
    mom7LegTotal (mom9Record hR hA hk hM hT) =
      ∑ h ∈ range R.I, ∑ U ∈ E.Q C R (h + 1), E.visCount C R h U := by
  have h : mom7LegTotal (mom9Record hR hA hk hM hT) = ∑ i ∈ range (k + 1),
      ∑ U ∈ mom7Cubes (mom9Record hR hA hk hM hT) (i + 1),
        ∑ a, mom7LegLength (mom7Leg (mom9Record hR hA hk hM hT) (i + 1) U a) := by
    rw [mom7LegTotal, range_eq_Ico, sum_Ico_add'
      (fun i => ∑ U ∈ mom7Cubes (mom9Record hR hA hk hM hT) i,
        ∑ a, mom7LegLength (mom7Leg (mom9Record hR hA hk hM hT) i U a))]
    rfl
  rw [h, hk]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i + 1 ≤ k + 1 := by
    have := mem_range.mp hi
    omega
  rw [mom9_record_cubes hR hA hk hM hT hi',
    ← mom9_sum_cubes (C := C) hR (by omega : i + 1 ≤ R.I) (E.visCount C R i)]
  refine sum_congr rfl fun j hj => ?_
  refine sum_congr rfl fun a _ => ?_
  rw [mom9_record_leg hR hA hk hM hT (Nat.le_add_left 1 i) hi' hj]
  exact mom9_legLength_encode (mom9_tree_steps hR (Nat.le_add_left 1 i) (by omega) hj a)

/-- `m(U)` of the record is `m(U)` of the tree. -/
theorem mom9_record_cubeMarks (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ k + 1)
    {j : Fin d → ℤ} (hj : j ∈ mom9Idxs E C R i) :
    mom7CubeMarks (mom9Record hR hA hk hM hT) E.marked i j = E.m (mom9Cube E R i j) := by
  classical
  obtain ⟨hc, hn⟩ := mom9_record_center_ratio hR hA hk hM hT h1 j
  have hlev := (Env.cube_lev_n hR (by omega : i ≤ R.I)
    (mom9_cube_mem (C := C) hR (by omega) hj)).1
  unfold mom7CubeMarks Env.m Env.marks
  rw [hc, hn, hlev]
  congr 1

/-- `B_h` of the record is `B_h` of the tree. -/
theorem mom9_record_marks (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) {h : ℕ} (hh : h ≤ k) :
    mom7Marks (mom9Record hR hA hk hM hT) E.marked h = E.Bset C R h := by
  classical
  have hmarks : ∀ j ∈ mom9Idxs E C R (h + 1),
      (mom7Window (mom7CubeCenter (mom9Record hR hA hk hM hT) (h + 1) j)
        (mom7Ratio (mom9Record hR hA hk hM hT) (h + 1))).filter (E.marked h) =
        E.marks (mom9Cube E R (h + 1) j) := by
    intro j hj
    obtain ⟨hc, hn⟩ := mom9_record_center_ratio hR hA hk hM hT (Nat.le_add_left 1 h) j
    have hlev := (Env.cube_lev_n hR (by omega : h + 1 ≤ R.I)
      (mom9_cube_mem (C := C) hR (by omega) hj)).1
    unfold Env.marks
    rw [hc, hn, hlev, Nat.add_sub_cancel]
    ext q
    simp only [Finset.mem_filter]
    exact Iff.rfl
  have hcub := mom9_record_cubes hR hA hk hM hT (i := h + 1) (by omega)
  ext q
  unfold mom7Marks mom7Region Env.Bset
  rw [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j, hj, hq⟩, hmk⟩
    have hj' : j ∈ mom9Idxs E C R (h + 1) := hcub ▸ hj
    refine ⟨_, mom9_cube_mem hR (by omega) hj', ?_⟩
    rw [← hmarks j hj', Finset.mem_filter]
    exact ⟨hq, hmk⟩
  · rintro ⟨U, hU, hq⟩
    obtain ⟨j, hj, rfl⟩ := mom9_exists_idx hR (by omega : h + 1 ≤ R.I) hU
    rw [← hmarks j hj, Finset.mem_filter] at hq
    exact ⟨⟨j, hcub.symm ▸ hj, hq.1⟩, hq.2⟩

theorem mom9_record_markSum (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) :
    mom7MarkSum (mom9Record hR hA hk hM hT) E.marked = ∑ h ∈ range R.I, (E.Bset C R h).card := by
  rw [mom7MarkSum, hk]
  refine sum_congr rfl fun h hh => ?_
  rw [mom9_record_marks hR hA hk hM hT (by have := mem_range.mp hh; omega)]

/-- **e.mom.count** for the record of the tree: `N_leg ≤ 2I + C₁ ∑_{h<I} B_h`. -/
theorem mom9_record_visits (hR : RootOK E R) (hA : Admissible E C R) (hΩ : Antitone E.Ω)
    (hk : R.I = k + 1) (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) :
    (mom7LegTotal (mom9Record hR hA hk hM hT) : ℝ) ≤
      2 * ((k + 1 : ℕ) : ℝ) +
        mom7C1 d * (mom7MarkSum (mom9Record hR hA hk hM hT) E.marked : ℝ) := by
  have h := (Env.count_bound hR hA hΩ).2
  rw [mom9_record_legTotal hR hA hk hM hT, mom9_record_markSum hR hA hk hM hT]
  rw [hk] at h ⊢
  unfold mom7C1
  push_cast at h ⊢
  exact h

/-- The dense cubes of the record have many marks (Section 14). -/
theorem mom9_record_dense (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) :
    ∀ i, 1 ≤ i → i ≤ k → ∀ V ∈ mom7Cubes (mom9Record hR hA hk hM hT) i,
      E.Dense (mom9Cube E R i V) →
        (E.fr.L (i - 1) : ℝ) / (100 * Real.sqrt d) <
          mom7CubeMarks (mom9Record hR hA hk hM hT) E.marked i V := by
  intro i h1 hik V hV hD
  rw [mom9_record_cubes hR hA hk hM hT (by omega)] at hV
  rw [mom9_record_cubeMarks hR hA hk hM hT h1 (by omega) hV]
  have e : (mom9Cube E R i V).n = E.fr.L (i - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    unfold mom9Cube
    rw [ite_eq_right (by omega), Frame.cellCube_succ, Nat.add_sub_cancel]
  unfold Env.Dense at hD
  rwa [e] at hD

end IsotropicDrift.Proofs.Moments9

end
