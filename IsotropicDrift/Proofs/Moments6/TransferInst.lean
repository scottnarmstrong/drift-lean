/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.WalkInj
public import IsotropicDrift.Proofs.Moments6.CountLegs
public import IsotropicDrift.Proofs.Moments6.Incoming
public import IsotropicDrift.Foundations.MomentComb.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Transfer (Section 14, `e.mom.transfer`) for the tree of Step 5

"We claim that for `U ∈ 𝒬_i`, `i ≥ 1`, with the children counted with multiplicity,
`∑_{u child of U} ψ_U(u) ≤ C_T ∑_{j=h}^{b-1} R_U ‖Δ_j‖_{L^{2d}(4U)}`." The minimum over targets is at
most the average, legs are parts of walks, and the walks from a start cell to the targets are
controlled by `comparison_transfer` (`Foundations/MomentComb/Transfer`).

`transfer_step`: the constant `C_T = C_T(d)` is quantified before everything else. The data enter
through `nrm j h u = ‖Δ_j‖_{L^{2d}(4u)}` (the normalized norm over the cube `4u` of the cell `u` of
level `h`), `G j U = ‖Δ_j‖_{L^{2d}(4U)}`, and the two printed hypotheses
* `hψ`: `ψ_U(u) = ∑_{j ∈ J} r_h ‖Δ_j‖_{L^{2d}(4u)}` at the level `h = i` (the definition of `ψ_U`,
  `J = {h, …, b-1}`);
* `hnorm`: "the `ℓ^{2d}` norm of `u ↦ r ‖Δ_j‖_{L^{2d}(4u)}` is at most `2 r L_U^{1/2} ‖Δ_j‖_{L^{2d}(4U)}`"
  (the overlap of the cubes `4u`, `u ⊆ 2.6U`, in `4U`, Section 14), as a hypothesis on the norms.
The proof is conditional on `RootOK` and `Admissible` as in `cover_bound`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Foundations.MomentComb

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

theorem transfer_step (hd : 1 ≤ d) :
    ∃ CT : ℝ, 1 ≤ CT ∧ ∀ (E : Env d) (C : Choice d) (R : Root d) (J : Finset ℕ)
      (nrm : ℕ → ℕ → (Fin d → ℤ) → ℝ) (G : ℕ → LCube d → ℝ),
      RootOK E R → Admissible E C R →
      (∀ j h u, 0 ≤ nrm j h u) → (∀ j U, 0 ≤ G j U) →
      ∀ i < R.I, (∀ u, E.ψ i u = ∑ j ∈ J, E.fr.r i * nrm j i u) →
      ∀ U ∈ E.Q C R (i + 1),
        (∀ j ∈ J, (∑ u ∈ cellsIn (5 / 2) U, nrm j i u ^ (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
          2 * (U.n : ℝ) ^ (1 / 2 : ℝ) * G j U) →
        ∑ a : Fin 2, ∑ m ∈ range (E.legs U (E.inc C R (i + 1) U) a).len,
            E.ψ i ((E.legs U (E.inc C R (i + 1) U) a).cell m) ≤
          CT * ∑ j ∈ J, (E.fr.r i * U.n) * G j U := by
  classical
  obtain ⟨CT, hCT, hmain⟩ := comparison_transfer d hd
  refine ⟨CT, hCT, ?_⟩
  intro E C R J nrm G hR hA hnrm hG i hi hψ U hU hnorm
  obtain ⟨hlev, hodd, h20⟩ := cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hU
  have hr := E.fr.r_pos i
  have hnU : (0 : ℝ) < U.n := by exact_mod_cast (by omega : 0 < U.n)
  have hrhs : 0 ≤ CT * ∑ j ∈ J, (E.fr.r i * U.n) * G j U :=
    mul_nonneg (by linarith only [hCT]) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg hr.le hnU.le) (hG j U))
  by_cases hus : E.useful (E.inc C R (i + 1) U)
  · have hne := useful_nonempty hus
    have hyt : E.tgt U (E.inc C R (i + 1) U) ∈ E.targets U := tgt_mem hd hodd _
    have hcell : ∀ y ∈ E.targets U, y ∈ cellsIn 1 U := fun y hy => E.targets_subset U hy
    have hp : ∀ a : Fin 2, E.pp (E.inc C R (i + 1) U) a ∈ E.fr.scaled (12 / 5) U := fun a =>
      inc_mem_scaled hR hA (by omega) hU (pp_mem (E := E) hne a)
    let P : Fin 2 → (Fin d → ℤ) → Finset (Fin d → ℤ) := fun a y =>
      (range (E.leg U (E.pp (E.inc C R (i + 1) U) a) y).len).image
        (E.leg U (E.pp (E.inc C R (i + 1) U) a) y).cell
    have hinj : ∀ a y, y ∈ E.targets U →
        Set.InjOn (E.leg U (E.pp (E.inc C R (i + 1) U) a) y).cell
          ↑(range (E.leg U (E.pp (E.inc C R (i + 1) U) a) y).len) := fun a y hy =>
      leg_cell_injOn (E := E) _ (fun _ => hy)
    have hsumP : ∀ a y (g : (Fin d → ℤ) → ℝ), y ∈ E.targets U →
        ∑ u ∈ P a y, g u =
          ∑ m ∈ range (E.leg U (E.pp (E.inc C R (i + 1) U) a) y).len,
            g ((E.leg U (E.pp (E.inc C R (i + 1) U) a) y).cell m) := by
      intro a y g hy
      exact Finset.sum_image (hinj a y hy)
    have e1 : ∀ a z, z ∈ E.targets U → ∑ u ∈ P a z, ∑ j ∈ J, E.fr.r i * nrm j i u =
        ∑ m ∈ range (E.leg U (E.pp (E.inc C R (i + 1) U) a) z).len,
          E.ψ i ((E.leg U (E.pp (E.inc C R (i + 1) U) a) z).cell m) := by
      intro a z hz
      rw [hsumP a z _ hz]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hψ]
    have hLC : ∀ z, E.legCost U (E.pp (E.inc C R (i + 1) U)) z =
        ∑ a : Fin 2, ∑ m ∈ range (E.leg U (E.pp (E.inc C R (i + 1) U) a) z).len,
          E.ψ i ((E.leg U (E.pp (E.inc C R (i + 1) U) a) z).cell m) := by
      intro z
      unfold legCost
      rw [hlev, Nat.add_sub_cancel]
    have hres := hmain U.n (E.fr.r i) (E.targets U) (cellsIn (5 / 2) U)
      (fun a => E.cellOf U (E.pp (E.inc C R (i + 1) U) a)) P J (fun j u => nrm j i u)
      (fun j => G j U) (E.tgt U (E.inc C R (i + 1) U)) (by omega) hr
      (E.targets_card_ge hd hodd)
      (by
        intro a y hy k
        have := natAbs_sub_le (cellOf_cellIn h20 (hp a)) (cells_cellIn (hcell y hy)) k
        rw [Int.abs_eq_natAbs]
        exact_mod_cast (by omega : (y k - E.cellOf U (E.pp (E.inc C R (i + 1) U) a) k).natAbs ≤ 3 * U.n))
      (by
        intro a y hy u hu
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hu
        exact (mem_cellsIn (by norm_num)).mpr (leg_cellIn h20 (hp a) (hcell y hy) m))
      (by
        intro a y hy u hu
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hu
        rw [leg_cell]
        exact segMeetsCell_walkCell _ _ m)
      (fun j _ u _ => hnrm j i u) (fun j _ => hG j U)
      (fun j hj => hnorm j hj)
      (by
        intro y hy
        have hspec := (E.target_spec (E.pp (E.inc C R (i + 1) U)) (E.targets_nonempty hd hodd)).2 y hy
        calc ∑ a : Fin 2, ∑ u ∈ P a (E.tgt U (E.inc C R (i + 1) U)), ∑ j ∈ J, E.fr.r i * nrm j i u
            = E.legCost U (E.pp (E.inc C R (i + 1) U)) (E.tgt U (E.inc C R (i + 1) U)) := by
              rw [hLC]
              exact Finset.sum_congr rfl fun a _ => e1 a _ hyt
          _ ≤ E.legCost U (E.pp (E.inc C R (i + 1) U)) y := hspec
          _ = ∑ a : Fin 2, ∑ u ∈ P a y, ∑ j ∈ J, E.fr.r i * nrm j i u := by
              rw [hLC]
              exact (Finset.sum_congr rfl fun a _ => e1 a y hy).symm)
    calc ∑ a : Fin 2, ∑ m ∈ range (E.legs U (E.inc C R (i + 1) U) a).len,
            E.ψ i ((E.legs U (E.inc C R (i + 1) U) a).cell m)
        = ∑ a : Fin 2, ∑ u ∈ P a (E.tgt U (E.inc C R (i + 1) U)), ∑ j ∈ J, E.fr.r i * nrm j i u := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [legs_eq hus, e1 a _ hyt]
      _ ≤ CT * ∑ j ∈ J, (E.fr.r i * U.n) * G j U := hres
  · have : ∀ a : Fin 2, (E.legs U (E.inc C R (i + 1) U) a).len = 0 := by
      intro a
      unfold legs
      rw [ite_eq_right hus]
    simp only [this, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero]
    exact hrhs

end Env

end IsotropicDrift.Proofs.Moments6

end
