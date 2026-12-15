/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.GaugeDefs
public import Mathlib.Topology.MetricSpace.Thickening
import IsotropicDrift.Proofs.ContractionStep.Gluing
import IsotropicDrift.Foundations.Deficit.ZeroExtension
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # The width and volume of the interface strip on a tiling (Section 10) -/

public section

open PDE Matrix Set MeasureTheory Metric
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem not_mem_child_of_mem_frontier {Q : ι → Set (Vec d)}
    (hopen : ∀ i, IsOpen (Q i)) (hdisj : Pairwise (Function.onFun Disjoint Q))
    {i j : ι} {y : Vec d} (hy : y ∈ frontier (Q j)) : y ∉ Q i := by
  intro hi
  by_cases hij : i = j
  · subst j
    exact hy.2 (by rwa [(hopen i).interior_eq])
  · have hsub : closure (Q j) ⊆ (Q i)ᶜ := closure_minimal
      (fun z hz hzi => (Set.disjoint_left.mp (hdisj hij) hzi hz).elim) (hopen i).isClosed_compl
    exact hsub hy.1 hi

omit [Fintype ι] in
private theorem parent_subset_closure_children {W : Set (Vec d)} {Q : ι → Set (Vec d)}
    (hW : IsOpen W) (hfull : volume (W \ ⋃ i, Q i) = 0) : W ⊆ closure (⋃ i, Q i) := by
  intro x hx
  by_contra hn
  have hn' : 0 < volume (W \ closure (⋃ i, Q i)) :=
    (hW.sdiff isClosed_closure).measure_pos volume ⟨x, hx, hn⟩
  exact hn'.ne' (measure_mono_null (sdiff_subset_sdiff_right subset_closure) hfull)

/-- If the marked set contains the closed strip around the child frontiers,
the parent coefficient agrees with the pasted coefficient outside it. -/
theorem cubeCoeff_eqOn_pasted_off_strip (K : DimensionalConstants d)
    (D : Set (Hole d)) (st : State d) (ω : Realization d) (σ b : ℝ) (hb : 0 ≤ b)
    {W : Set (Vec d)} {Q : ι → Set (Vec d)} (hW : IsOpen W) (hopen : ∀ i, IsOpen (Q i))
    (hsub : ∀ i, Q i ⊆ W) (hdisj : Pairwise (Function.onFun Disjoint Q))
    (hfull : volume (W \ ⋃ i, Q i) = 0)
    (hr : ∀ β ∈ st.labels, 0 < β.radius)
    (hwidth : ∀ β ∈ st.labels, K.rSep * β.radius + 4 * (cRad d * β.radius) ≤ b)
    {F : Set (Vec d)} (hseed : W ∩ Metric.cthickening b (⋃ i, frontier (Q i)) ⊆ F) :
    EqOn (cubeCoeff K D st ω σ W) (fun x => ∑ i, (Q i).indicator (cubeCoeff K D st ω σ (Q i)) x)
      (W \ F) := by
  rintro x ⟨hxW, hxF⟩
  have hxcl := parent_subset_closure_children hW hfull hxW
  rw [closure_iUnion_of_finite] at hxcl
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxcl
  have hfar (y : Vec d) (hy : y ∈ frontier (Q i)) : b < dist x y := by
    by_contra! h
    exact hxF (hseed ⟨hxW, mem_cthickening_of_dist_le x y b _ (mem_iUnion.mpr ⟨i, hy⟩) h⟩)
  have hxi : x ∈ Q i := by
    by_contra h
    have hf : x ∈ frontier (Q i) := ⟨hi, by rwa [(hopen i).interior_eq]⟩
    exact (not_lt_of_ge hb) ((hfar x hf).trans_eq (dist_self _))
  dsimp only
  rw [glued_apply_of_mem hdisj _ hxi]
  exact cubeCoeff_eqOn_away_child_frontier K D st ω σ b (hopen i) hW (hsub i) hr hwidth
    ⟨hxi, fun y hy => (hfar y hy).le⟩

private theorem volume_closure_cube_le (x : Vec d) {R : ℝ} :
    volume (closure (cube x R)) ≤ ENNReal.ofReal R ^ d := by
  let C := Set.univ.pi (fun i : Fin d => Set.Icc (x i - R / 2) (x i + R / 2))
  have hs : cube x R ⊆ C := by
    intro y hy i hi
    exact ⟨(hy i hi).1.le, (hy i hi).2.le⟩
  refine (measure_mono (closure_minimal hs (isClosed_set_pi fun _ _ => isClosed_Icc))).trans ?_
  have hC : volume C = ENNReal.ofReal R ^ d := by
    dsimp only [C]
    rw [pi_univ_Icc, Real.volume_Icc_pi]
    simp only [show ∀ i : Fin d, x i + R / 2 - (x i - R / 2) = R from fun _ => by ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hC]

private theorem disjoint_inner_cubes_strip (x : ι → Vec d) {R w : ℝ} (hw : 0 ≤ w)
    (hR : 0 < R - 2 * w)
    (hdisj : Pairwise (Function.onFun Disjoint (fun i => cube (x i) R))) :
    Disjoint (⋃ i, cube (x i) (R - 2 * w)) (cthickening w (⋃ i, frontier (cube (x i) R))) := by
  have hR' : 0 < R := by linarith only [hR, hw]
  have hopen (i : ι) := DriftLimit.isOpen_cube (x i) R
  have hclosed : IsClosed (⋃ i, frontier (cube (x i) R)) :=
    isClosed_iUnion_of_finite fun _ => isClosed_frontier
  rw [hclosed.cthickening_eq_biUnion_closedBall hw]
  apply Set.disjoint_left.mpr
  intro z hz hstrip
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨y, hy, hyd⟩ := mem_iUnion₂.mp hstrip
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  have hn : y ∉ cube (x i) R :=
    not_mem_child_of_mem_frontier (Q := fun k => cube (x k) R) hopen hdisj hj
  rw [PoincareForms.cube_eq_metric_ball _ hR'] at hn
  rw [PoincareForms.cube_eq_metric_ball _ hR] at hi
  have hiy := dist_triangle y z (x i)
  have hz' := mem_ball.mp hi
  have hy' := mem_closedBall.mp hyd
  rw [dist_comm z y] at hy'
  exact hn (mem_ball.mpr (by linarith only [hiy, hz', hy']))

private theorem volume_cube_family (x : ι → Vec d) {R : ℝ}
    (hdisj : Pairwise (Function.onFun Disjoint (fun i => cube (x i) R))) :
    volume (⋃ i, cube (x i) R) = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal R ^ d := by
  rw [measure_iUnion hdisj (fun i => (DriftLimit.isOpen_cube _ _).measurableSet)]
  simp only [DriftLimit.volume_cube, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- The fraction of the parent occupied by a width-`w` strip around the
child boundaries is at most `2 d w / R`. The bound also covers the parent faces. -/
theorem volume_fraction_le_of_subset_tiling_strip (y : Vec d) (x : ι → Vec d)
    {L R w : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (hR : 0 < R - 2 * w)
    (hsub : ∀ i, cube (x i) R ⊆ cube y L)
    (hdisj : Pairwise (Function.onFun Disjoint (fun i => cube (x i) R)))
    (hfull : volume (cube y L \ ⋃ i, cube (x i) R) = 0)
    {F : Set (Vec d)} (hF : F ⊆ closure (cube y L) ∩
      cthickening w (⋃ i, frontier (cube (x i) R))) :
    (volume F).toReal / (volume (cube y L)).toReal ≤ 2 * (d : ℝ) * w / R := by
  let W := cube y L
  let U := ⋃ i, cube (x i) R
  let U' := ⋃ i, cube (x i) (R - 2 * w)
  have hR' : 0 < R := by linarith only [hR, hw]
  have hsmall (i : ι) : cube (x i) (R - 2 * w) ⊆ cube (x i) R :=
    DriftLimit.cube_subset_cube _ (by linarith only [hw])
  have hU'sub : U' ⊆ closure W := by
    apply iUnion_subset
    exact fun i => (hsmall i).trans ((hsub i).trans subset_closure)
  have hU'm : MeasurableSet U' := (isOpen_iUnion fun i => DriftLimit.isOpen_cube (x i) _).measurableSet
  have hU'disj : Pairwise (Function.onFun Disjoint (fun i => cube (x i) (R - 2 * w))) :=
    fun i j hij => (hdisj hij).mono (hsmall i) (hsmall j)
  have hae : U =ᵐ[volume] W :=
    ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (iUnion_subset hsub), measure_empty], hfull⟩
  have hc := (volume_closure_cube_le (R := L) y)
  have hfin : volume (closure W) < ⊤ := hc.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hFsub : F ⊆ closure W \ U' := fun z hz => ⟨(hF hz).1, fun h =>
    Set.disjoint_left.mp (disjoint_inner_cubes_strip x hw hR hdisj) h (hF hz).2⟩
  have hCard : (Fintype.card ι : ℝ) * R ^ d = L ^ d := by
    have h := (volume_cube_family x hdisj).symm.trans ((measure_congr hae).trans (DriftLimit.volume_cube _ _))
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hR'.le, ENNReal.toReal_ofReal hL.le] using congrArg ENNReal.toReal h
  have hcF : (volume F).toReal + (Fintype.card ι : ℝ) * (R - 2 * w) ^ d ≤ L ^ d := by
    have hsum : volume F + volume U' ≤ volume (closure W) := by
      have he := measure_sdiff_add_inter (μ := volume) (closure W) hU'm
      rw [inter_eq_right.mpr hU'sub] at he
      exact (add_le_add_left (measure_mono hFsub) _).trans_eq he
    have h := ENNReal.toReal_mono (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne (hsum.trans hc)
    rw [ENNReal.toReal_add (measure_ne_top_of_subset (fun z hz => (hF hz).1) hfin.ne)
      (measure_ne_top_of_subset hU'sub hfin.ne)] at h
    change _ + (volume (⋃ i, cube (x i) (R - 2 * w))).toReal ≤ _ at h
    rw [volume_cube_family x hU'disj, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le] at h
    exact h
  let t := (2 * w) / R
  have ht₁ : t ≤ 1 := (div_le_one hR').mpr (by linarith only [hR])
  have he : R - 2 * w = R * (1 - t) := by dsimp [t]; field_simp
  have hb : (1 - (d : ℝ) * t) ≤ (1 - t) ^ d := by
    have h := one_add_mul_le_pow (a := -t) (show -2 ≤ -t by linarith only [ht₁]) d
    simpa only [mul_neg, ← sub_eq_add_neg] using h
  rw [he, mul_pow, ← mul_assoc, hCard] at hcF
  have hineq := mul_le_mul_of_nonneg_left hb (pow_nonneg hL.le d)
  have hvol : (volume W).toReal = L ^ d := by
    dsimp only [W]
    rw [DriftLimit.volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le]
  rw [show cube y L = W from rfl, hvol, div_le_iff₀ (pow_pos hL _)]
  have he' : 2 * (d : ℝ) * w / R = (d : ℝ) * t := by unfold t; ring
  rw [he']
  linarith only [hcF, hineq]

/-- A Euclidean displacement bound for marked closure enlarges the original
closed strip by at most the same amount in the sup metric. -/
theorem subset_thicker_strip_of_eucInfDist
    {T F : Set (Vec d)} {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hF : ∀ x ∈ F, eucInfDist x (cthickening b T) ≤ ENNReal.ofReal s) :
    F ⊆ cthickening (s + b) T := by
  refine (show F ⊆ cthickening s (cthickening b T) from ?_).trans
    (cthickening_cthickening_subset hs hb T)
  intro x hx
  refine (mem_cthickening_iff.mpr (le_trans ?_ (hF x hx)))
  unfold Metric.infEDist eucInfDist
  apply iInf_mono
  intro y
  apply iInf_mono
  intro _
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_vecEuclideanNorm _)

end IsotropicDrift.Construction
