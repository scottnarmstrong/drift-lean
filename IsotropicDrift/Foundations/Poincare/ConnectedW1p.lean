/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.SegmentRiesz
import Mathlib.Topology.Connected.Basic
import PDEFoundation.Measure.FiniteCoverLp

/-!
# Subcritical Sobolev–Poincaré on a connected segment cover

For the annular Poincaré estimates and the local flux estimates in Section 4 of an earlier version, neighboring patches
compare their anchor means on their overlap. The local Riesz estimate
allows input exponents below two.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- A finite connected segment cover gives an ordinary critical Sobolev bound
modulo constants for every (1 < s < d). -/
theorem exists_sobolev_poincare_w1p_of_segment_cover (hd : 2 ≤ d)
    {s : ℝ} (hs : 1 < s) (hsd : s < d) {W : Set (Vec d)}
    (hW : IsOpen W) (hconn : IsPreconnected W) (hWpos : 0 < volume W) (hWfin : volume W < ∞)
    {ι : Type} [Fintype ι] (A B : ι → Set (Vec d)) (hcover : (⋃ i, A i) = W)
    (hA : ∀ i, IsOpen (A i)) (hAne : ∀ i, (A i).Nonempty)
    (hB : ∀ i, MeasurableSet (B i)) (hBpos : ∀ i, 0 < volume (B i)) (hBW : ∀ i, B i ⊆ W)
    (hseg : ∀ i x, x ∈ A i → ∀ b, b ∈ B i → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • x + t • b ∈ W)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ W, ∀ b ∈ W, vecEuclideanNorm (b - x) ≤ D) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : W1pFunction W (ENNReal.ofReal s),
      ∃ c : ℝ, eLpNormOn W (ENNReal.ofReal (sobolevConjugate d s)) (fun x => u x - c) ≤
        C * euclideanFieldELpNormOn W (ENNReal.ofReal s) u.grad := by
  classical
  let p := ENNReal.ofReal (sobolevConjugate d s)
  have hp : 1 ≤ p := by
    apply ENNReal.one_le_ofReal.mpr
    unfold sobolevConjugate
    rw [le_div_iff₀ (sub_pos.mpr hsd)]
    have hd₀ : 0 ≤ (d : ℝ) := by positivity
    nlinarith [mul_nonneg hd₀ (sub_nonneg.mpr hs.le)]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpfin : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hAW (i : ι) : A i ⊆ W := hcover ▸ subset_iUnion A i
  have hAfin (i : ι) := (measure_mono (μ := volume) (hAW i)).trans_lt hWfin
  let E (u : W1pFunction W (ENNReal.ofReal s)) :=
    euclideanFieldELpNormOn W (ENNReal.ofReal s) u.grad
  let c (u : W1pFunction W (ENNReal.ofReal s)) (i : ι) := integralAverage (B i) u
  have hpatch (i : ι) :
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : W1pFunction W (ENNReal.ofReal s),
        eLpNormOn (A i) p (fun x => u x - c u i) ≤ C * E u :=
    eLpNorm_sub_average_le_of_segments_w1p hd hs hsd hW (hA i).measurableSet
      (hB i) (hAW i) (hBW i) hWfin (hBpos i) (hseg i) hD
      (fun x hx b hb => by rw [vecEuclideanNorm_sub_comm]; exact hdiam x (hAW i hx) b (hBW i hb))
  choose C hC hLoc using hpatch
  let S (i j : ι) : Prop := (A i ∩ A j).Nonempty
  have hEdge {i j : ι} (hij : S i j) :
      ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ u, ‖c u i - c u j‖ₑ ≤ L * E u := by
    let O := A i ∩ A j
    let v := volume O ^ (1 / p.toReal)
    have hO := (hA i).inter (hA j)
    have hOpos := hO.measure_pos volume hij
    have hOfin : volume O < ∞ := (measure_mono inter_subset_left).trans_lt (hAfin i)
    have hv0 : v ≠ 0 := (ENNReal.rpow_pos hOpos hOfin.ne).ne'
    have hvt : v ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hOfin.ne
    refine ⟨v⁻¹ * (C i + C j), ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hv0)
      (ENNReal.add_ne_top.mpr ⟨hC i, hC j⟩), fun u => ?_⟩
    have hc : (fun _ : Vec d => c u i - c u j) =
        (fun x => u x - c u j) - (fun x => u x - c u i) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    have hn :
        ‖c u i - c u j‖ₑ * v ≤ (C i + C j) * E u := by
      have he : eLpNormOn O p (fun _ : Vec d => c u i - c u j) =
          ‖c u i - c u j‖ₑ * v := by
        unfold eLpNormOn volumeOn v
        rw [eLpNorm_const' _ hp0 hpfin, Measure.restrict_apply_univ]
      rw [← he, hc]
      calc
        _ ≤ eLpNormOn O p (fun x => u x - c u j) +
            eLpNormOn O p (fun x => u x - c u i) := eLpNorm_sub_le hp
        _ ≤ C j * E u + C i * E u := by
          exact add_le_add
            ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ inter_subset_right)).trans (hLoc j u))
            ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ inter_subset_left)).trans (hLoc i u))
        _ = _ := by rw [add_comm, add_mul]
    have h := mul_le_mul_right hn v⁻¹
    rw [mul_comm v⁻¹, mul_assoc, ENNReal.mul_inv_cancel hv0 hvt, mul_one] at h
    simpa only [mul_assoc] using h
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hWpos.ne'
  rw [← hcover] at hx
  obtain ⟨root, _⟩ := mem_iUnion.mp hx
  have hpath (i : ι) : Relation.TransGen S i root :=
    (hcover.symm ▸ hconn).transGen_of_iUnion hA i root (hAne i) (hAne root)
  have hChain {i j : ι} (path : Relation.TransGen S i j) :
      ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ u, ‖c u i - c u j‖ₑ ≤ L * E u := by
    induction path with
    | single h => exact hEdge h
    | @tail k j _ hkj ih =>
      obtain ⟨L, hL, hbound⟩ := ih
      obtain ⟨M, hM, hedge⟩ := hEdge hkj
      refine ⟨L + M, ENNReal.add_ne_top.mpr ⟨hL, hM⟩, fun u => ?_⟩
      have hEq : c u i - c u j = (c u i - c u k) + (c u k - c u j) := by ring
      rw [hEq, add_mul]
      exact (enorm_add_le _ _).trans (add_le_add (hbound u) (hedge u))
  choose L hL hcenter using fun i => hChain (hpath i)
  let V (i : ι) := volume (A i) ^ (1 / p.toReal)
  let K (i : ι) := C i + L i * V i
  have hK (i : ι) : K i ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hC i, ENNReal.mul_ne_top (hL i)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hAfin i).ne)⟩
  refine ⟨∑ i, K i, ENNReal.sum_ne_top.mpr fun i _ => hK i, fun u => ⟨c u root, ?_⟩⟩
  have hloc (i : ι) : eLpNormOn (A i) p (fun x => u x - c u root) ≤ K i * E u := by
    have heq : (fun x => u x - c u root) =
        (fun x => u x - c u i) + (fun _ => c u i - c u root) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [heq]
    calc
      _ ≤ eLpNormOn (A i) p (fun x => u x - c u i) +
          eLpNormOn (A i) p (fun _ => c u i - c u root) := eLpNorm_add_le hp
      _ ≤ C i * E u + (L i * E u) * V i := by
        apply add_le_add (hLoc i u)
        unfold eLpNormOn volumeOn V
        rw [eLpNorm_const' _ hp0 hpfin, Measure.restrict_apply_univ]
        exact mul_le_mul_left (hcenter i u) _
      _ = _ := by dsimp [K]; ring
  have hM (i : ι) : MemLpOn (A i) p (fun x => u x - c u root) :=
    (hloc i).trans_lt (ENNReal.mul_lt_top (hK i).lt_top u.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_lt_top)
  have hcov : W ⊆ ⋃ i ∈ (Finset.univ : Finset ι), A i := by
    simpa only [Finset.mem_univ, iUnion_true, hcover] using (subset_rfl : W ⊆ W)
  calc
    _ ≤ ∑ i, eLpNormOn (A i) p (fun x => u x - c u root) :=
      (memLp_and_eLpNorm_le_sum_of_finset_cover hp _ A Finset.univ W
        (fun i _ => (hA i).measurableSet) hW.measurableSet hcov (fun i _ => hM i)).2
    _ ≤ ∑ i, K i * E u := Finset.sum_le_sum fun i _ => hloc i
    _ = _ := (Finset.sum_mul ..).symm

end IsotropicDrift.Foundations.Poincare
