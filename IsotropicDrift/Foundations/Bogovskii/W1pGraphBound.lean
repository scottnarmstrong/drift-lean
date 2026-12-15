/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.ZeroBoundaryGradientRange

/-!
# Sobolev graph bounds for supported smooth functions

The zero-boundary Poincaré estimate on a convex enclosing
domain bounds the full graph norm from the native gradient coordinates.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Coordinate bounds control the Euclidean norm of the second
component of the weak-gradient graph. -/
theorem norm_graph_gradient_le_of_coord {d : ℕ} {U : Set (Vec d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1pFunction U p) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hcoord : ∀ j : Fin d, eLpNorm (fun x => u.grad x j) p (volumeOn U) ≤ B) :
    ‖u.toW1pGraph.1.2‖ ≤ d * B.toReal := by
  let F := u.toW1pGraph.1.2
  have hFae (j : Fin d) :
      (fun x => F x j) =ᵐ[volumeOn U] fun x => u.grad x j := by
    exact u.coeFn_toW1pGraph_snd_apply j
  have hFcoord (j : Fin d) : AEStronglyMeasurable (fun x => F x j) (volumeOn U) :=
    (u.gradMemLp j).aestronglyMeasurable.congr (hFae j).symm
  have hnorm : eLpNorm F p (volumeOn U) ≤ (d : ℝ≥0∞) * B := by
    calc
      _ ≤ eLpNorm (fun x => ∑ j : Fin d, |F x j|) p (volumeOn U) := by
        apply eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
        filter_upwards with x
        rw [HilbertVec.norm_eq_vecEuclideanNorm, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        exact vecEuclideanNorm_le_sum_abs (F x).toVec
      _ ≤ ∑ j : Fin d, eLpNorm (fun x => |F x j|) p (volumeOn U) := by
        rw [← Finset.sum_fn]
        exact eLpNorm_sum_le Fact.out
      _ = ∑ j : Fin d, eLpNorm (fun x => u.grad x j) p (volumeOn U) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [← Real.norm_eq_abs]
        rw [eLpNorm_norm _ (hFcoord j), eLpNorm_congr_ae (hFae j)]
      _ ≤ (d : ℝ≥0∞) * B := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum fun j _ => hcoord j :
            (∑ j : Fin d, eLpNorm (fun x => u.grad x j) p (volumeOn U)) ≤
              ∑ _j : Fin d, B)
  rw [show ‖u.toW1pGraph.1.2‖ = ‖F‖ by rfl,
    Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hB) hnorm).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast])

/-- The graph norm of a compact smooth function on an open subset is
controlled by its gradient on a bounded convex enclosing domain. -/
theorem norm_smoothW10pGraph_le_of_coord {d : ℕ} (hd : 0 < d)
    {U V : Set (Vec d)} {D q : ℝ} (hU : IsOpen U) (hV : IsOpenBoundedConvexDomain V)
    (hUV : U ⊆ V) (hdiam : HasEuclideanDiameterLE V D) (hD : 0 ≤ D) (hq : 1 < q)
    (φ : WeakTestFunction U) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hcoord : ∀ j : Fin d, eLpNorm (φ.partialDeriv j) (ENNReal.ofReal q) (volumeOn U) ≤ B) :
    let p := ENNReal.ofReal q
    letI : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    ‖smoothCompactlySupportedW1pGraphToW10pGraph (p := p) hU φ‖ ≤
      (max (((2 : ℝ) ^ d + 1) * D) 1 * d) * B.toReal := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  let ψ : WeakTestFunction V :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUV⟩
  let u : W1pFunction U p := W1pFunction.ofContDiff hU (φ.contDiff.of_le (by simp)) φ.hasCompactSupport p
  let v : W1pFunction V p := W1pFunction.ofContDiff hV.isOpen (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport p
  let y := smoothCompactlySupportedW1pGraphToW10pGraph (p := p) hV.isOpen ψ
  have hP := W10pGraph.norm_le_max_two_pow_add_one_mul_diameter_one_mul_gradient hd hV hdiam hD hq y
  change ‖y‖ ≤ max (((2 : ℝ) ^ d + 1) * D) 1 * ‖v.toW1pGraph.1.2‖ at hP
  have hcoord' (j : Fin d) : eLpNorm (fun x => v.grad x j) p (volumeOn V) ≤ B := by
    change eLpNorm (φ.partialDeriv j) p (volumeOn V) ≤ B
    have hs : tsupport (φ.partialDeriv j) ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ (basisVec j)).trans φ.tsupport_subset
    have he : U.indicator (φ.partialDeriv j) = φ.partialDeriv j := by
      funext x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))]
    rw [← he, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet, volumeOn,
      Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hUV]
    exact hcoord j
  have hNorm : ‖u.toW1pGraph‖ ≤ ‖v.toW1pGraph‖ := by
    apply max_le_max
    · change ‖u.toW1pGraph.1.1‖ ≤ ‖v.toW1pGraph.1.1‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae u.coeFn_toW1pGraph_fst,
        eLpNorm_congr_ae v.coeFn_toW1pGraph_fst]
      change (eLpNorm φ.toFun p (volumeOn U)).toReal ≤ (eLpNorm φ.toFun p (volumeOn V)).toReal
      exact ENNReal.toReal_mono v.memLp.eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl))
    · change ‖u.toW1pGraph.1.2‖ ≤ ‖v.toW1pGraph.1.2‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae u.coeFn_toW1pGraph_snd,
        eLpNorm_congr_ae v.coeFn_toW1pGraph_snd]
      have hEq : u.grad = v.grad := rfl
      rw [hEq]
      exact ENNReal.toReal_mono ((gradMemLpOn_iff_memLp_toHilbertVecField.mp v.gradMemLp).eLpNorm_ne_top)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl))
  change ‖u.toW1pGraph‖ ≤ _
  refine hNorm.trans (hP.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_graph_gradient_le_of_coord v hB hcoord')
    (zero_le_one.trans (le_max_right _ _))

end IsotropicDrift.Foundations.Bogovskii
