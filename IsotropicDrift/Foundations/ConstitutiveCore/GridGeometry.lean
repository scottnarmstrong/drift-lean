/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.LatticePoint
public import IsotropicDrift.Foundations.Strips.PoissonCollar
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# The retained cube grid

The paper, Section 11.
All distances to a cube face use the maximum norm.
-/

public section

open Filter Function MeasureTheory Set PDE

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

theorem closure_cube_eq_pi (z : Vec d) {R : ℝ} (hR : 0 < R) :
    closure (cube z R) = univ.pi (fun i => Icc (z i - R / 2) (z i + R / 2)) := by
  rw [cube, closure_pi_set]
  exact pi_congr rfl fun i _ => closure_Ioo (by linarith only [hR])

/-- A point of a cube frontier lies on one of the two supporting planes
in at least one coordinate. -/
theorem exists_coordinate_of_mem_frontier_cube {c b : Vec d} {l : ℝ} (hl : 0 < l)
    (hb : b ∈ frontier (cube c l)) :
    ∃ i, b i = c i - l / 2 ∨ b i = c i + l / 2 := by
  rw [(PoincareForms.isOpen_cube c l).frontier_eq, closure_cube_eq_pi c hl] at hb
  obtain ⟨hc, ho⟩ := hb
  by_contra! h
  apply ho
  intro i _
  obtain ⟨hlo, hhi⟩ := hc i (mem_univ i)
  exact ⟨hlo.lt_of_ne (h i).1.symm, hhi.lt_of_ne (h i).2⟩

/-- A closed ball of radius smaller than the distance to the frontier lies inside
the open set, for a point of that set. -/
theorem closedBall_subset_of_lt_dist_frontier {U : Set (Vec d)} {x : Vec d} {r : ℝ}
    (hx : x ∈ U) (hU : U ≠ univ) (hr : ∀ b ∈ frontier U, r < dist x b) :
    Metric.closedBall x r ⊆ U := by
  obtain ⟨b, hb, he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hU
  intro y hy
  by_contra hyn
  have hd := Metric.infDist_le_dist_of_mem (show y ∈ Uᶜ from hyn) (x := x)
  rw [he, dist_comm x y] at hd
  exact (not_lt_of_ge (hd.trans hy)) (hr b hb)

private theorem cube_ne_univ [Nonempty (Fin d)] (c : Vec d) (R : ℝ) :
    cube c R ≠ univ := by
  intro h
  let i := Classical.choice (inferInstance : Nonempty (Fin d))
  have hm : (fun j => c j + R / 2) ∈ cube c R := h.symm ▸ mem_univ _
  exact (lt_irrefl _) (hm i (mem_univ i)).2

/-- Distinct cubes of the same integer-origin grid are disjoint. -/
theorem pairwise_disjoint_lattice_grid (y₀ : Fin d → ℤ) {l : ℝ} (hl : 0 < l) :
    Pairwise (Disjoint on fun k : Fin d → ℤ =>
      cube (latticePoint y₀ + l • latticePoint k) l) := by
  intro k z hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine disjoint_left.mpr fun x hk hz => ?_
  obtain ⟨hka, hkb⟩ := hk i (mem_univ i)
  obtain ⟨hza, hzb⟩ := hz i (mem_univ i)
  change (y₀ i : ℝ) + l * (k i : ℝ) - l / 2 < x i at hka
  change x i < (y₀ i : ℝ) + l * (k i : ℝ) + l / 2 at hkb
  change (y₀ i : ℝ) + l * (z i : ℝ) - l / 2 < x i at hza
  change x i < (y₀ i : ℝ) + l * (z i : ℝ) + l / 2 at hzb
  rcases lt_or_gt_of_ne hi with h | h
  · have hh : (k i : ℝ) + 1 ≤ z i := by exact_mod_cast (show k i + 1 ≤ z i by omega)
    have hc := mul_le_mul_of_nonneg_left hh hl.le
    linarith only [hkb, hza, hc]
  · have hh : (z i : ℝ) + 1 ≤ k i := by exact_mod_cast (show z i + 1 ≤ k i by omega)
    have hc := mul_le_mul_of_nonneg_left hh hl.le
    linarith only [hzb, hka, hc]

/-- The open cubes of the integer-origin grid cover almost every point. -/
theorem ae_mem_lattice_grid (y₀ : Fin d → ℤ) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ x : Vec d ∂volume, ∃ k : Fin d → ℤ,
      x ∈ cube (latticePoint y₀ + l • latticePoint k) l := by
  have hplanes : ∀ᵐ x : Vec d ∂volume, ∀ (i : Fin d) (j : ℤ),
      x i ≠ (y₀ i : ℝ) + l * j - l / 2 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i _
  filter_upwards [hplanes] with x hx
  let k : Fin d → ℤ := fun i => ⌊(x i - (y₀ i : ℝ) + l / 2) / l⌋
  refine ⟨k, fun i _ => ?_⟩
  have hlo := (le_div_iff₀ hl).mp (Int.floor_le ((x i - (y₀ i : ℝ) + l / 2) / l))
  have hhi := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one ((x i - (y₀ i : ℝ) + l / 2) / l))
  change (k i : ℝ) * l ≤ x i - (y₀ i : ℝ) + l / 2 at hlo
  change x i - (y₀ i : ℝ) + l / 2 < ((k i : ℝ) + 1) * l at hhi
  change (y₀ i : ℝ) + l * (k i : ℝ) - l / 2 < x i ∧
    x i < (y₀ i : ℝ) + l * (k i : ℝ) + l / 2
  exact ⟨(show (y₀ i : ℝ) + l * (k i : ℝ) - l / 2 ≤ x i by linarith only [hlo]).lt_of_ne
    (hx i (k i)).symm, by linarith only [hhi]⟩

/-- A bounded set contains only finitely many cubes of this grid. -/
theorem finite_lattice_grid_subset (y₀ : Fin d → ℤ) {l : ℝ} (hl : 0 < l)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    {k : Fin d → ℤ | cube (latticePoint y₀ + l • latticePoint k) l ⊆ U}.Finite := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hU
  let B (i : Fin d) : ℤ := ⌈(M + |(y₀ i : ℝ)|) / l⌉
  refine (Set.Finite.pi' (fun i => (Set.finite_Icc (-B i) (B i)))).subset ?_
  intro k hk i
  let c := latticePoint y₀ + l • latticePoint k
  have hc : c ∈ U := hk (PoincareForms.center_mem_cube c hl)
  have hnorm := (norm_le_pi_norm c i).trans (hM c hc)
  rw [Real.norm_eq_abs] at hnorm
  change |(y₀ i : ℝ) + l * (k i : ℝ)| ≤ M at hnorm
  have hK : |(k i : ℝ)| ≤ (M + |(y₀ i : ℝ)|) / l := by
    apply (le_div_iff₀ hl).mpr
    rw [mul_comm, ← abs_of_pos hl, ← abs_mul]
    have hh := abs_sub ((y₀ i : ℝ) + l * (k i : ℝ)) (y₀ i : ℝ)
    rw [add_sub_cancel_left] at hh
    exact hh.trans (add_le_add_left hnorm _)
  have hL : |(k i : ℝ)| ≤ (B i : ℝ) := hK.trans (Int.le_ceil _)
  have hInt : |k i| ≤ B i := by exact_mod_cast hL
  exact abs_le.mp hInt

/-- A grid cube containing a point at depth at least `3l` is a retained cube
when `Z = ∅` (Section 11). -/
theorem cube_retained_of_mem_of_far [Nonempty (Fin d)]
    {xU c x : Vec d} {LU l : ℝ} (hl : 0 < l)
    (hxU : x ∈ cube xU LU) (hx : x ∈ cube c l)
    (hDepth : 3 * l ≤ Metric.infDist x (frontier (cube xU LU))) :
    cube c l ⊆ cube xU LU ∧
      ∀ q ∈ cube c l, ∀ b ∈ frontier (cube xU LU), 2 * l ≤ dist q b := by
  have hn := cube_ne_univ xU LU
  have hDist (b : Vec d) (hb : b ∈ frontier (cube xU LU)) : 3 * l ≤ dist x b :=
    hDepth.trans (Metric.infDist_le_dist_of_mem hb)
  have hCl := closedBall_subset_of_lt_dist_frontier hxU hn (r := l)
    (fun b hb => (show l < 3 * l by linarith only [hl]).trans_le (hDist b hb))
  have hqDist (q : Vec d) (hq : q ∈ cube c l) : dist q x < l := by
    rw [PoincareForms.cube_eq_metric_ball c hl, Metric.mem_ball] at hq hx
    exact (dist_triangle_right q x c).trans_lt (by linarith only [hq, hx])
  refine ⟨fun q hq => hCl (hqDist q hq).le, ?_⟩
  intro q hq b hb
  have ht := dist_triangle_left x b q
  linarith only [hDist b hb, hqDist q hq, ht]

/-- Outside the strip of width `3l`, retained cubes with `Z = ∅` cover the
comparison cube up to a null set (Section 11). -/
theorem ae_mem_retained_of_not_boundaryStrip [Nonempty (Fin d)]
    (y₀ : Fin d → ℤ) (xU : Vec d) (LU : ℝ) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ x ∂volume, x ∈ cube xU LU \ Strips.cubeBoundaryStrip xU LU (3 * l) →
      ∃ k : Fin d → ℤ, let Q := cube (latticePoint y₀ + l • latticePoint k) l
        x ∈ Q ∧ Q ⊆ cube xU LU ∧
          ∀ q ∈ Q, ∀ b ∈ frontier (cube xU LU), 2 * l ≤ dist q b := by
  filter_upwards [ae_mem_lattice_grid y₀ hl] with x hx hxU
  obtain ⟨k, hk⟩ := hx
  have hDepth : 3 * l ≤ Metric.infDist x (frontier (cube xU LU)) :=
    le_of_not_gt fun ht => hxU.2 ⟨hxU.1, ht⟩
  exact ⟨k, hk, cube_retained_of_mem_of_far hl hxU.1 hk hDepth⟩

end IsotropicDrift.Foundations.ConstitutiveCore
