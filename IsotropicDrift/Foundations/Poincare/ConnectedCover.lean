/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.SegmentPoincare
import PDEFoundation.Sobolev.Inequalities.CubeShellPoincareMean

/-!
# Poincaré on a connected finite cover with segment access

The cover and overlap argument assembles the local estimates for the annular Poincaré estimates.
A patch is allowed to see its interior reference set through the whole domain.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- A bounded connected open set admitting a finite open cover with straight segment access
from each patch to a positive-volume set has a squared (L^2) Poincaré inequality.
The constant is chosen before the Sobolev function. -/
theorem exists_poincare_sq_of_segment_cover {W : Set (Vec d)}
    (hW : IsOpen W) (hconn : IsPreconnected W) (hWpos : 0 < volume W) (hWfin : volume W < ∞)
    {ι : Type} [Fintype ι] (A B : ι → Set (Vec d)) (hcover : (⋃ i, A i) = W)
    (hA : ∀ i, IsOpen (A i)) (hAne : ∀ i, (A i).Nonempty)
    (hB : ∀ i, MeasurableSet (B i)) (hBpos : ∀ i, 0 < volume (B i))
    (hBW : ∀ i, B i ⊆ W)
    (hseg : ∀ i x, x ∈ A i → ∀ b, b ∈ B i → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • x + t • b ∈ W)
    {D : ℝ} (hD : ∀ x ∈ W, ∀ y ∈ W, vecEuclideanNorm (y - x) ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Function W,
      (∫ x in W, (u x - integralAverage W u) ^ 2) ≤
        C * ∫ x in W, vecNormSq (u.grad x) := by
  classical
  have hAW (i : ι) : A i ⊆ W := hcover ▸ subset_iUnion A i
  have hAfin (i : ι) := (measure_mono (μ := volume) (hAW i)).trans_lt hWfin
  let K (i : ι) := D ^ 2 * (2 : ℝ) ^ d * ((volume (A i)).toReal + (volume (B i)).toReal) /
    (volume (B i)).toReal
  let c (u : H1Function W) (i : ι) := integralAverage (B i) u
  let E (u : H1Function W) := ∫ x in W, vecNormSq (u.grad x)
  have hLocal (u : H1Function W) (i : ι) :
      (∫ x in A i, (u x - c u i) ^ 2) ≤ K i * E u :=
    setIntegral_sq_sub_average_le_of_segments hW (hA i).measurableSet (hB i)
      (hAW i) (hBW i) hWfin (hBpos i) (hseg i)
      (fun x hx b hb => hD x (hAW i hx) b (hBW i hb)) u
  let S (i j : ι) : Prop := (A i ∩ A j).Nonempty
  have hEdge {i j : ι} (hij : S i j) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ u : H1Function W, (c u i - c u j) ^ 2 ≤ L * E u := by
    have hopen : IsOpen (A i ∩ A j) := (hA i).inter (hA j)
    have hfin : volume (A i ∩ A j) < ∞ :=
      (measure_mono inter_subset_left).trans_lt (hAfin i)
    have hm : 0 < (volume (A i ∩ A j)).toReal :=
      ENNReal.toReal_pos (hopen.measure_pos _ hij).ne' hfin.ne
    refine ⟨2 * (K i + K j) / (volume (A i ∩ A j)).toReal, by dsimp [K]; positivity, ?_⟩
    intro u
    have h := overlap_center_distance_sq_le_of_local_bounds
      (integrableOn_sq_sub_const u (hAW i) (hAfin i) (c u i))
      (integrableOn_sq_sub_const u (hAW j) (hAfin j) (c u j))
      hopen.measurableSet hfin.ne le_rfl (hLocal u i) (hLocal u j)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).mpr
    calc
      _ ≤ 2 * (K i * E u + K j * E u) := by
        simpa only [measureReal_def, mul_comm] using h
      _ = _ := by ring
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hWpos.ne'
  rw [← hcover] at hx
  obtain ⟨root, _⟩ := mem_iUnion.mp hx
  have hpath (i : ι) : Relation.TransGen S i root :=
    (hcover.symm ▸ hconn).transGen_of_iUnion hA i root (hAne i) (hAne root)
  have hChain {i j : ι} (p : Relation.TransGen S i j) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ u : H1Function W, (c u i - c u j) ^ 2 ≤ L * E u := by
    induction p with
    | single h => exact hEdge h
    | @tail k j _ hkj ih =>
      obtain ⟨L, hL, hbound⟩ := ih
      obtain ⟨M, hM, hedge⟩ := hEdge hkj
      refine ⟨2 * (L + M), by positivity, fun u => ?_⟩
      calc
        _ ≤ 2 * (c u i - c u k) ^ 2 + 2 * (c u k - c u j) ^ 2 :=
          sq_sub_le_two_sq_sub_add_two_sq _ _ _
        _ ≤ 2 * (L * E u) + 2 * (M * E u) := by gcongr <;> first | exact hbound u | exact hedge u
        _ = _ := by ring
  choose L hL hcenter using fun i => hChain (hpath i)
  let C (i : ι) := 2 * K i + 2 * (volume (A i)).toReal * L i
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => by have := hL i; dsimp [C, K]; positivity), ?_⟩
  intro u
  have hInt := fun i b => integrableOn_sq_sub_const u (hAW i) (hAfin i) b
  have hRoot (i : ι) : (∫ x in A i, (u x - c u root) ^ 2) ≤ C i * E u := by
    calc
      _ ≤ 2 * (∫ x in A i, (u x - c u i) ^ 2) +
          2 * (volume (A i)).toReal * (c u i - c u root) ^ 2 :=
        setIntegral_sq_sub_le_change_center (hInt i _) (hInt i _) (hAfin i).ne
      _ ≤ 2 * (K i * E u) + 2 * (volume (A i)).toReal * (L i * E u) := by
        gcongr
        · exact hLocal u i
        · exact hcenter i u
      _ = _ := by dsimp [C]; ring
  refine (setIntegral_sq_sub_integralAverage_le u.memL2 hWpos hWfin (c u root)).trans ?_
  calc
    _ ≤ ∑ i, ∫ x in A i, (u x - c u root) ^ 2 := by
      apply setIntegral_le_sum_of_finset_cover Finset.univ
      · simpa only [Finset.mem_univ, iUnion_true, hcover] using (subset_rfl : W ⊆ W)
      · exact fun i _ => hInt i _
      · exact fun _ => sq_nonneg _
    _ ≤ ∑ i, C i * E u := Finset.sum_le_sum fun i _ => hRoot i
    _ = _ := (Finset.sum_mul ..).symm

end IsotropicDrift.Foundations.Poincare
