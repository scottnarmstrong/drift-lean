/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import PDEFoundation.Sobolev.W1p.Local
import IsotropicDrift.Foundations.UnitCore.WellPosed
import IsotropicDrift.Foundations.UnitCore.InteriorRange
import IsotropicDrift.Foundations.UnitCore.CompactRange
import IsotropicDrift.Foundations.UnitCore.LocalRegularity
import IsotropicDrift.Foundations.UnitCore.ShiftEquation
import IsotropicDrift.Foundations.UnitCore.Comparison
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.Mean
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-!
# The positive continuous unit-trace solution

The argument in Section 13: duality, empty-hierarchy Harnack
on positive shifts, and the rough-gradient estimate. Bounds from the
compact drift support propagate by zero-trace testing.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

variable {d : ℕ} {W : Set (Vec d)} {a : CoeffField d} {F : Vec d → Vec d}

private theorem transpose_coercive {κ : ℝ}
    (h : ∀ᵐ x ∂volumeOn W, ∀ v : Vec d, κ * vecNormSq v ≤ vecDot v (matVecMul (a x) v)) :
    ∀ᵐ x ∂volumeOn W, ∀ v : Vec d, κ * vecNormSq v ≤ vecDot v (matVecMul (a x).transpose v) := by
  filter_upwards [h] with x hx v
  refine (hx v).trans_eq ?_
  simpa only [vecDot, matVecMul_apply, Matrix.mulVec, dotProduct] using
    (Matrix.dotProduct_transpose_mulVec (a x) v v).symm

private theorem trace_of_ae {u : H1Function W} (hW : IsOpen W)
    [IsFiniteMeasure (volumeOn W)] (z : H10Function W)
    (hz : (fun x => u x - 1) =ᵐ[volumeOn W] z.toFun) :
    MemH10 W (fun x => u x - 1) := by
  exact memH10_of_ae_eq hW (u - H1Function.const 1) z hz

private theorem weakAdjoint_congr {u v : H1Function W} (hu : IsWeakAdjointSol a F W u)
    (hv : v.toFun =ᵐ[volumeOn W] u.toFun) (hgrad : v.grad = u.grad) :
    IsWeakAdjointSol a F W v := by
  intro φ
  obtain ⟨hi, hj, h⟩ := hu φ
  have he : (fun x => vecDot (F x) (φ.grad x) * v x) =ᵐ[volumeOn W]
      (fun x => vecDot (F x) (φ.grad x) * u x) :=
    hv.mono fun x hx => congrArg (vecDot (F x) (φ.grad x) * ·) hx
  refine ⟨?_, hj.congr he.symm, ?_⟩
  · simpa only [hgrad] using hi
  · rw [integral_congr_ae he, hgrad]
    exact h

private theorem mem_Icc_of_ae_of_continuousOn (hW : IsOpen W) {u : Vec d → ℝ}
    (hu : ContinuousOn u W) {l k : ℝ} (hbounds : ∀ᵐ x ∂volumeOn W, u x ∈ Icc l k) :
    ∀ x ∈ W, u x ∈ Icc l k := by
  let f (x : Vec d) := max (l - u x) 0 + max (u x - k) 0
  have hc : ContinuousOn f W :=
    ((continuousOn_const.sub hu).sup continuousOn_const).add
      ((hu.sub continuousOn_const).sup continuousOn_const)
  have hf : f =ᵐ[volumeOn W] 0 := by
    filter_upwards [hbounds] with x hx
    change max (l - u x) 0 + max (u x - k) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr hx.1), max_eq_right (sub_nonpos.mpr hx.2), add_zero]
  have he := Measure.eqOn_open_of_ae_eq hf hW hc continuousOn_const
  intro x hx
  have hz := he hx
  change max (l - u x) 0 + max (u x - k) 0 = 0 at hz
  have h₁ := le_max_right (l - u x) 0
  have h₂ := le_max_right (u x - k) 0
  exact ⟨by linarith only [hz, h₂, le_max_left (l - u x) 0],
    by linarith only [hz, h₁, le_max_left (u x - k) 0]⟩

/-- The unit-trace solution with a positive continuous representative, as
in Section 13. The local band assumption is the
empty-hierarchy application of t.harnack (Section 4)
after the normalization at the point. It is quantified over positive
solutions with drift dominated by the original drift. -/
theorem exists_regular_positive_unit_trace (d : ℕ) (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 2 ∧
    ∀ W : Set (Vec d), IsOpen W → Bornology.IsBounded W → IsPreconnected W → volume W ≠ 0 →
    ∀ (a : CoeffField d) (F : Vec d → Vec d) (κ M : ℝ), 0 < κ →
      AEStronglyMeasurable a (volumeOn W) →
      (∀ᵐ x ∂volumeOn W, ∀ v : Vec d, vecEuclideanNorm (matVecMul (a x) v) ≤ M * vecEuclideanNorm v) →
      (∀ᵐ x ∂volumeOn W, ∀ v : Vec d, κ * vecNormSq v ≤ vecDot v (matVecMul (a x) v)) →
      (∀ i : Fin d, MemLp (fun x => F x i) (2 * d : ℕ) (volumeOn W)) →
    ∀ K : Set (Vec d), IsCompact K → K ⊆ W → (∀ᵐ x ∂volumeOn (W \ K), F x = 0) →
      (∀ x ∈ W, ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ euclideanBall x r ⊆ W ∧
        ∃ k : Mat d, k.transpose = -k ∧
          ∀ᵐ y ∂volumeOn (euclideanBall x r), ∀ ξ : Vec d,
            vecEuclideanNorm (matVecMul (a y - ρ • (1 + k)) ξ) ≤
              c₂ * ρ * vecEuclideanNorm ξ) →
      (∀ x ∈ W, ∃ s C : ℝ, 0 < s ∧ euclideanBall x (2 * s) ⊆ W ∧
        ∀ (v : H1Function (euclideanBall x (2 * s))) (D : Vec d → Vec d),
          (∀ i : Fin d, MemLp (fun y => D y i) (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))) →
          (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)), vecEuclideanNorm (D y) ≤ vecEuclideanNorm (F y)) →
          (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)), 0 < v y) →
          IsWeakDivergenceFormSolutionOn (fun y => (a y).transpose) (euclideanBall x (2 * s))
            v 0 (fun y => v y • D y) →
          ∃ lo hi, hi - lo ≤ C ∧
            ∀ᵐ y ∂volumeOn (euclideanBall x (s / 2)), Real.log (v y) ∈ Icc lo hi) →
    ∃ u : H1Function W, MemH10 W (fun x => u x - 1) ∧ IsWeakAdjointSol a F W u ∧
      ContinuousOn u.toFun W ∧ (∃ l k : ℝ, 0 < l ∧ ∀ x ∈ W, l ≤ u x ∧ u x ≤ k) ∧
      W1pLoc W (2 * d : ℕ) u.toFun ∧
      (∀ L : Set (Vec d), IsCompact L → L ⊆ W → ∀ i : Fin d,
        MemLp (fun x => u.grad x i) (2 * d : ℕ) (volumeOn L)) ∧
      ∀ v : H1Function W,
        (∃ z : H10Function W, (fun x => v x - 1) =ᵐ[volumeOn W] z.toFun ∧
          v.grad =ᵐ[volumeOn W] z.grad) →
        IsWeakAdjointSol a F W v →
        u.toFun =ᵐ[volumeOn W] v.toFun ∧ u.grad =ᵐ[volumeOn W] v.grad := by
  obtain ⟨c₂, hc₂, hc₂', hregular⟩ := exists_continuous_rep_of_small_local_perturbations d hd
  refine ⟨c₂, hc₂, hc₂', ?_⟩
  intro W hW hWb hWconn hWvol a F κ M hκ ha hM hEll hF K hK hKW hFzero hnear hH
  have hfin : volume W ≠ ∞ := (hWb.measure_lt_top (μ := volume)).ne
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hfin
  obtain ⟨u, ⟨z, hz, _⟩, hsol, hnonneg, huniq⟩ :=
    exists_unique_nonneg_unit_trace hd hW hWb hκ ha hM hEll hF
  have ht := trace_of_ae hW z hz
  have hdiv := to_divergence_form hsol
  have hweak := hdiv.toIsWeakDivergenceFormSolutionOn hW
  have hlocal : ∀ x ∈ W, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ((∀ᵐ y ∂volumeOn V, u y = 0) ∨
        ∃ l k : ℝ, 0 < l ∧ ∀ᵐ y ∂volumeOn V, u y ∈ Icc l k) := by
    intro x hx
    obtain ⟨s, C, hs, hBW, hh⟩ := hH x hx
    let B := euclideanBall x (2 * s)
    let V := euclideanBall x (s / 2)
    have hB : IsOpen B := isOpen_euclideanBall _ _
    have hV : IsOpen V := isOpen_euclideanBall _ _
    have hVB : V ⊆ B := by
      intro y hy
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hs)] at hy
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos hs)).2
        (hy.trans (by linarith only [hs]))
    have hVW := hVB.trans hBW
    have hBfin : volume B ≠ ∞ := ((hWb.subset hBW).measure_lt_top (μ := volume)).ne
    let μ := volumeOn B
    have hμ : μ ≤ volumeOn W := Measure.restrict_mono_set volume hBW
    let b := u.restrict hB hBW
    refine ⟨V, hV, center_mem_euclideanBall x (half_pos hs), hVW, ?_⟩
    apply ae_zero_or_bounded_of_shifted_harnack (ae_mono (Measure.restrict_mono_set volume hVW) hnonneg)
    intro ε hε
    obtain ⟨v, hval, _, hpos, hLp, hv⟩ := exists_positive_shifted_solution hBfin
      (hweak.restrict hW hB hBW) (ae_mono hμ hnonneg)
      (fun i => (hF i).mono_measure hμ) ε hε
    let D := fun y => (u y / (u y + ε)) • F y
    have hdom : ∀ᵐ y ∂μ, vecEuclideanNorm (D y) ≤ vecEuclideanNorm (F y) := by
      filter_upwards [ae_mono hμ hnonneg] with y hy
      have hpos := add_pos_of_nonneg_of_pos hy hε
      rw [show D y = (u y / (u y + ε)) • F y from rfl, vecEuclideanNorm_smul,
        abs_of_nonneg (div_nonneg hy hpos.le)]
      exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) ((div_le_one hpos).2 (by linarith only [hε]))
    obtain ⟨a₀, a₁, hwidth, hband⟩ := hh v D hLp hdom hpos hv
    exact ⟨a₀, a₁, hwidth, hband.mono fun y hy => hval y ▸ hy⟩
  obtain ⟨l, k, hl, hl₁, hk₁, hKrange⟩ :=
    ae_range_on_compact_of_unit_trace hd hW hWconn hfin hWvol u ht hlocal hK hKW
  have hforce : ∀ᵐ x ∂volumeOn W, F x ≠ 0 → u x ∈ Icc l k := by
    have hμ : (volumeOn W).restrict K = volumeOn K := by
      rw [Measure.restrict_restrict hK.measurableSet, inter_eq_self_of_subset_left hKW]
    have hr : ∀ᵐ x ∂volumeOn W, x ∈ K → u x ∈ Icc l k :=
      (ae_restrict_iff' hK.measurableSet).mp (hμ ▸ hKrange)
    have hzero : ∀ᵐ x ∂volumeOn W, x ∉ K → F x = 0 := by
      apply (ae_restrict_iff' hK.measurableSet.compl).mp
      rw [Measure.restrict_restrict hK.measurableSet.compl, inter_comm, ← Set.sdiff_eq]
      exact hFzero
    filter_upwards [hr, hzero] with x hx hz hne
    exact hx (by_contra fun hn => hne (hz hn))
  have hbounds := ae_mem_Icc_of_unit_trace_of_drift_support hd hW hfin hκ
    (transpose_coercive hEll) hdiv ht hl₁ hk₁ hforce
  have htop := memLp_top_of_bound u.memL2.aestronglyMeasurable k
    (hbounds.mono fun x hx => (Real.norm_of_nonneg (hl.le.trans hx.1)).trans_le hx.2)
  obtain ⟨v, hv, hvgrad, hvc, hvSob, hvLoc⟩ :=
    hregular W hW hWb a F ha hF hnear u htop hweak
  have hvrange' : ∀ x ∈ W, v x ∈ Icc l k := by
    apply mem_Icc_of_ae_of_continuousOn hW hvc
    filter_upwards [hv, hbounds] with x hx hy
    exact hx.symm ▸ hy
  have hvtrace : MemH10 W (fun x => v x - 1) := by
    apply trace_of_ae hW z
    filter_upwards [hv, hz] with x hx hy
    rw [hx]
    exact hy
  refine ⟨v, hvtrace, weakAdjoint_congr hsol hv hvgrad, hvc,
    ⟨l, k, hl, fun x hx => hvrange' x hx⟩, hvSob, hvLoc, ?_⟩
  intro w hw hwsol
  obtain ⟨he, hg⟩ := huniq w hw hwsol
  exact ⟨hv.trans he, hvgrad ▸ hg⟩

end IsotropicDrift.Foundations.UnitCore
