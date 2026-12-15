/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.BoundaryIntervals
public import IsotropicDrift.Foundations.Truncation.SobolevConstant
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import PDEFoundation.PDE.WeakDivergenceForm
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import PDEFoundation.Geometry.AxisBox
public import PDEFoundation.Geometry.EuclideanBall.Basic
import IsotropicDrift.Foundations.Truncation.BandLimit
import IsotropicDrift.Foundations.Truncation.BoundaryData
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.Truncation.ExteriorIteration
import IsotropicDrift.Foundations.Truncation.LogTests
import IsotropicDrift.Foundations.Truncation.MultiplicativeEnergy

/-!
# Truncation for multiplicative sources

Part (ii) of Lemma l.truncation in Section 8, including both choices
of the outer boundary interval. An empty hole contributes the empty interval.
Cubes are expressed using their positive half-side length.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

private theorem osc_le_of_sub_le {X : Type*} {s : Set X} {f : X → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ x ∈ s, ∀ y ∈ s, f x - f y ≤ K) :
    sSup (f '' s) - sInf (f '' s) ≤ K := by
  by_cases hs : s.Nonempty
  · have hs' : (f '' s).Nonempty := hs.image f
    have hup : sSup (f '' s) - K ≤ sInf (f '' s) := by
      refine le_csInf hs' ?_
      rintro y ⟨z, hz, rfl⟩
      have hy : sSup (f '' s) ≤ f z + K := by
        refine csSup_le hs' ?_
        rintro y ⟨x, hx, rfl⟩
        linarith only [h x hx z hz]
      linarith only [hy]
    linarith only [hup]
  · rw [not_nonempty_iff_eq_empty.mp hs, image_empty, Real.sSup_empty, Real.sInf_empty, sub_self]
    exact hK

/-- The logarithmic oscillation outside the compact holes is bounded by the
measure of the union of the boundary intervals and the weighted drift term. -/
theorem multiplicative (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (U : Set (Vec d)) (H : Fin m → Set (Vec d)),
      IsOpen U → Bornology.IsBounded U →
      (∃ x : Vec d, ∃ r > 0, U = euclideanBall x r ∨ U = centeredAxisCube x r) →
      (∀ j, IsCompact (H j)) → (∀ j, H j ⊆ U) →
      (Pairwise fun i j => Disjoint (H i) (H j)) →
    ∀ Z : Set (Vec d), MeasurableSet Z → Z ⊆ exterior U H →
    ∀ (a : Vec d → Mat d) (c lam Λ : ℝ), 0 < c → 0 < lam →
      AEMeasurable a (volume.restrict U) →
      (∃ B : ℝ, ∀ᵐ x ∂volume.restrict U, ∀ v,
        vecEuclideanNorm (matVecMul (a x) v) ≤ B * vecEuclideanNorm v) →
      (∀ᵐ x ∂volume.restrict U, ∀ v,
        c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ᵐ x ∂volume.restrict Z, ∀ v,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ w : H10Function U, IsConstantNearHoles U H w.toFun →
        (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict Z)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict Z)).toReal) →
    ∀ (D : Vec d → Vec d), AEStronglyMeasurable D (volume.restrict U) →
      MemLp (fun x => vecEuclideanNorm (D x)) (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict (exterior U H \ Z), D x = 0) →
    ∀ (h : H1Function U), ContinuousOn h.toFun U →
      (∃ hmin hmax : ℝ, 0 < hmin ∧ ∀ x ∈ U, hmin ≤ h x ∧ h x ≤ hmax) →
      IsWeakDivergenceFormH10SolutionOn a U h 0 (fun x => h x • D x) →
    ∀ I₀ : Set ℝ,
      ((ContinuousOn h.toFun (closure U) ∧ I₀ = boundaryLogInterval h.toFun U) ∨
        (MemH10 U (fun x => h x - 1) ∧ I₀ = {0})) →
      sSup ((Real.log ∘ h.toFun) '' exterior U H) -
        sInf ((Real.log ∘ h.toFun) '' exterior U H) ≤
        (volume (I₀ ∪ ⋃ j, boundaryLogInterval h.toFun (H j))).toReal +
          C * Λ * (Real.sqrt lam)⁻¹ * (volume Z).toReal ^ (1 / (2 * (d : ℝ))) *
            (eLpNorm (fun x => fluxMagnitude (a x) (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
              (volume.restrict Z)).toReal := by
  refine ⟨(2 : ℝ) ^ (d : ℝ), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  intro m U H hU hUB hshape hH hHU hdisj Z hZ hZE a c lam Λ hc hlam ha hbound hell hellZ hSob
    D hDm hD hDzero h hcont hrange hsol I₀ hI₀
  have hUgeom : IsOpenBoundedConvexDomain U ∧ U.Nonempty := by
    obtain ⟨x, r, hr, he | he⟩ := hshape
    · rw [he]
      exact ⟨isOpenBoundedConvexDomain_euclideanBall x hr, ⟨x, center_mem_euclideanBall x hr⟩⟩
    · rw [he, centeredAxisCube_eq_metric_ball x hr]
      exact ⟨PDE.Ch4Infra.isOpenBoundedConvexDomain_ball x r, ⟨x, Metric.mem_ball_self hr⟩⟩
  have hExt : IsOpen (exterior U H) := hU.sdiff (isClosed_iUnion_of_finite fun j => (hH j).isClosed)
  have hZU : Z ⊆ U := hZE.trans sdiff_subset
  have hν : volume.restrict Z ≤ volume.restrict U := Measure.restrict_mono_set _ hZU
  have hfin : volume U ≠ ∞ := hUB.measure_lt_top.ne
  obtain ⟨hmin, _, hminpos, hhmin⟩ := hrange
  let α := min (hmin / 2) (1 / 2)
  have hα : 0 < α := lt_min (half_pos hminpos) (by norm_num)
  have hα1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hαm : α < hmin := (min_le_left _ _).trans_lt (half_lt_self hminpos)
  have hlow : ∀ x ∈ U, α < h x := fun x hx => hαm.trans_le (hhmin x hx).1
  let l := clampedLog α ∘ h.toFun
  have hlog : EqOn l (Real.log ∘ h.toFun) U := by
    intro x hx
    change Real.log (max (h x) α) = Real.log (h x)
    rw [max_eq_left (hlow x hx).le]
  have houter : ∃ lo hi : ℝ, lo ≤ hi ∧ I₀ = Icc lo hi ∧
      ((ContinuousOn h.toFun (closure U) ∧ ∀ x ∈ frontier U, l x ∈ Icc lo hi) ∨
        (MemH10 U (fun x => h x - 1) ∧ (0 : ℝ) ∈ Icc lo hi)) := by
    rcases hI₀ with ⟨hclos, hI⟩ | ⟨htrace, hI⟩
    · let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      have hUproper : U ≠ univ := fun he => NormedSpace.unbounded_univ ℝ (Vec d) (he ▸ hUB)
      have hne := nonempty_frontier_iff.mpr ⟨hUgeom.2, hUproper⟩
      have hcomp : IsCompact (frontier U) :=
        hUB.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
      have hclow := le_on_closure_of_continuousOn hclos (fun x hx => (hhmin x hx).1)
      have hpos (x : Vec d) (hx : x ∈ frontier U) : 0 < h x :=
        hminpos.trans_le (hclow x (frontier_subset_closure hx))
      have hC : ContinuousOn (Real.log ∘ h.toFun) (frontier U) :=
        Real.continuousOn_log.comp (hclos.mono frontier_subset_closure) (fun x hx => (hpos x hx).ne')
      obtain ⟨x, _, y, hy, hl, hr, he⟩ := exists_boundaryLogInterval_endpoints hcomp hne hC
      refine ⟨_, _, hl.2 ⟨y, hy, rfl⟩, hI.trans he, Or.inl ⟨hclos, ?_⟩⟩
      intro z hz
      change Real.log (max (h z) α) ∈ _
      rw [max_eq_left (hαm.le.trans (hclow z (frontier_subset_closure hz)))]
      exact ⟨hl.2 ⟨z, hz, rfl⟩, hr.2 ⟨z, hz, rfl⟩⟩
    · exact ⟨0, 0, le_rfl, hI.trans (by rw [Icc_self]), Or.inr ⟨htrace, le_rfl, le_rfl⟩⟩
  obtain ⟨lo, hi, hlohi, hI, hOuter⟩ := houter
  obtain ⟨lft, rgt, hlft, hrgt, hab, hHole, hUnion⟩ := exists_log_band_endpoints hH hHU
    hcont hα (fun x hx => (hlow x hx).le) hlohi
  have hOuter' :
      (ContinuousOn h.toFun (closure U) ∧ ∀ x ∈ frontier U, l x ∈ Icc (lft none) (rgt none)) ∨
        (MemH10 U (fun x => h x - 1) ∧ (0 : ℝ) ∈ Icc (lft none) (rgt none)) := by
    rwa [hlft, hrgt]
  obtain ⟨B, hB⟩ := hbound
  have hB' := hB.mono fun x hx v => (hx v).trans
    (mul_le_mul_of_nonneg_right (le_max_left B 0) (vecEuclideanNorm_nonneg v))
  have hpositive : ∀ᵐ x ∂volume.restrict U, 0 < h x :=
    (ae_restrict_mem hU.measurableSet).mono fun x hx => hα.trans (hlow x hx)
  have hflux := memLp_fluxMagnitude hc (ha.mono_measure hν) (hDm.mono_measure hν)
    (hD.mono_measure hν) (ae_mono hν hell)
  let Q := (eLpNorm (fun x => fluxMagnitude (a x) (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
    (volume.restrict Z)).toReal
  let V := (volume Z).toReal ^ (1 / (2 * (d : ℝ)))
  let L := max Λ 0
  let K := (2 : ℝ) ^ ((d : ℝ) - 1) * (L * (Real.sqrt lam)⁻¹ * Q) * V
  have hK : 0 ≤ K := by
    dsimp only [K, L, Q, V]
    positivity
  have hSob' (w : H10Function U) (hw : IsConstantNearHoles U H w.toFun) :
      (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict Z)).toReal ≤
        L * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict Z)).toReal :=
    (hSob w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
  have hLcont : ContinuousOn l (exterior U H) :=
    (lipschitzWith_clampedLog hα).continuous.comp_continuousOn (hcont.mono sdiff_subset)
  have hcompression (ε : ℝ) (hε : 0 < ε) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∀ x ∈ exterior U H, s * compression (bandUnion lft rgt ε) (lft none) (l x) ≤ K := by
    let J := bandUnion lft rgt ε
    let g := compression J (lft none)
    have hg := (lipschitzWith_compression (t₀ := lft none)
      (isCompact_bandUnion (a := lft) (b := rgt) (ε := ε)).isClosed).continuous
    have hf : ContinuousOn (fun x => s * g (l x)) (exterior U H) :=
      continuousOn_const.mul (hg.comp_continuousOn hLcont)
    apply le_cutoff_of_exterior_tests hd hUB hExt hZ hZE hc hlam (le_max_right B 0)
      (le_max_right Λ 0) (show 0 ≤ Q from ENNReal.toReal_nonneg)
      ha hell hellZ hB' hSob' hf
    intro k hk
    obtain ⟨w, p, hwconst, hwval, hwgrad, hpgrad⟩ :=
      exists_log_test_pair hUgeom.1 hH hHU hdisj h hα hα1 hcont hlow lft rgt hab hε
        hHole hOuter' hs hk
    refine ⟨w, hwconst, hwval, ?_⟩
    exact logarithmic_energy_le hd hfin hZ hExt.measurableSet sdiff_subset hZU
      (inter_subset_left : exterior U H ∩ l ⁻¹' activeLevels J g s k ⊆ _)
      (fun _ hx => hx.2.2) hc (le_max_right B 0) ha hell hB' hflux hDzero hpositive
      hsol hs w p hwgrad hpgrad
  have hpairs : ∀ x ∈ exterior U H, ∀ y ∈ exterior U H,
      Real.log (h x) - Real.log (h y) ≤ (volume (bandUnion lft rgt 0)).toReal + 2 * K := by
    intro x hx y hy
    rw [← show l x = Real.log (h x) from hlog hx.1,
      ← show l y = Real.log (h y) from hlog hy.1]
    apply le_toReal_volume_bandUnion_of_forall_pos lft rgt
    intro ε hε
    by_cases hxy : l y ≤ l x
    · have hJ := isCompact_bandUnion (a := lft) (b := rgt) (ε := ε)
      have hb := sub_le_measure_add_compression_sub (t₀ := lft none) hJ hxy
      have hxB := hcompression ε hε 1 (Or.inl rfl) x hx
      have hyB := hcompression ε hε (-1) (Or.inr rfl) y hy
      rw [one_mul] at hxB
      rw [neg_one_mul] at hyB
      linarith only [hb, hxB, hyB]
    · exact (sub_nonpos.mpr (le_of_not_ge hxy)).trans (by positivity)
  have hosc := osc_le_of_sub_le (f := Real.log ∘ h.toFun)
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg zero_le_two hK)) hpairs
  have hCV : 2 * K = (2 : ℝ) ^ (d : ℝ) * Λ * (Real.sqrt lam)⁻¹ * V * Q := by
    by_cases h0 : volume Z = 0
    · have hV : V = 0 := by
        simp only [V, h0, ENNReal.toReal_zero, Real.zero_rpow (by positivity :
          (1 / (2 * (d : ℝ))) ≠ 0)]
      simp only [K, hV, mul_zero, zero_mul]
    · obtain ⟨w, hw, hpos⟩ := exists_admissible_pos_norm hU hUB hH hHU hZ hZE
        (pos_iff_ne_zero.mpr h0) hd
      have hΛ := (pos_of_mul_pos_left (hpos.trans_le (hSob w hw)) ENNReal.toReal_nonneg).le
      have hpow : (2 : ℝ) ^ (d : ℝ) = 2 * (2 : ℝ) ^ ((d : ℝ) - 1) := by
        calc
          _ = (2 : ℝ) ^ (1 + ((d : ℝ) - 1)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
      dsimp only [K, L]
      rw [max_eq_left hΛ, hpow]
      ring
  rw [hCV, hUnion, ← hI] at hosc
  exact hosc

end IsotropicDrift.Foundations.Truncation
