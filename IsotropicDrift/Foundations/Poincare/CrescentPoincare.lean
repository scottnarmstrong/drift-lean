/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentRegularity
public import IsotropicDrift.Foundations.Poincare.ChartPoincare
public import IsotropicDrift.Foundations.Neumann.Energy

/-!
# Uniform energy estimate on the physical crescent

This is the (L^2) slice of the local estimate in Section 4 of an earlier version. The exact parent inequalities are retained in physical
coordinates. Radius scaling is separated from the normalized frame.
-/

public section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Pointwise

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private theorem measurable_radialUnit : Measurable (radialUnit (d := d)) :=
  (measurable_vecEuclideanNorm.inv.smul measurable_id :
    Measurable (fun x : Vec d => (vecEuclideanNorm x)⁻¹ • x))

/-- The radial straightening has a measurable ambient formula. -/
theorem measurable_crescentChart (T : CoordEquiv d) (β : Vec d) :
    Measurable (crescentChart T β) :=
  measurable_vecEuclideanNorm.smul
    (measurable_radialUnit.comp ((T.continuous.measurable.comp measurable_radialUnit).add
      (measurable_vecEuclideanNorm.smul measurable_const)))

private theorem measurable_vecNormSq : Measurable (vecNormSq (d := d)) := by
  change Measurable (fun x : Vec d => vecNormSq x)
  simpa only [euclideanSqDist, sub_zero] using
    (continuous_euclideanSqDist_left (0 : Vec d)).measurable

/-- The inverse radial formula is measurable on ambient space. -/
theorem measurable_crescentChartInv (T : CoordEquiv d) (β : Vec d) :
    Measurable (crescentChartInv T β) := by
  let a := fun y : Vec d => T.symm (radialUnit y)
  let b := fun y : Vec d => T.symm (vecEuclideanNorm y • β)
  have ha : Measurable a := T.symm.continuous.measurable.comp measurable_radialUnit
  have hb : Measurable b := T.symm.continuous.measurable.comp
    (measurable_vecEuclideanNorm.smul measurable_const)
  have cab : Measurable (fun x => vecDot (a x) (b x)) := by
    unfold vecDot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp ha).mul ((measurable_pi_apply i).comp hb)
  have sa := measurable_vecNormSq.comp ha
  have sb := measurable_vecNormSq.comp hb
  have ht : Measurable (fun x => rayParameter (a x) (b x)) := by
    unfold rayParameter
    exact (cab.add (Real.continuous_sqrt.measurable.comp
      ((cab.pow_const 2).add (sa.mul (measurable_const.sub sb))))).div sa
  exact measurable_vecEuclideanNorm.smul ((ht.smul ha).sub hb)

/-- The normalized physical crescent has a squared Poincaré coefficient chosen
from the dimension, shell ratio and common frame bound. -/
theorem exists_uniform_poincare_sq_on_physicalCrescent (hd : 2 ≤ d) {q : ℝ}
    (hq : 1 < q) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2 →
      ∀ I : Finset (Fin d), ∀ u : H1Function (physicalCrescent T β I q),
        (∫ x in physicalCrescent T β I q,
          (u x - integralAverage (physicalCrescent T β I q) u) ^ 2) ≤
          C * ∫ x in physicalCrescent T β I q, vecNormSq (u.grad x) := by
  obtain ⟨C, hC, hP⟩ := exists_poincare_sq_on_orthantShell hd hq
  obtain ⟨F, G, hBounds⟩ := exists_uniform_crescentChart_bounds (d := d) q K hq
  let M := (d : ℝ)^2 * (G : ℝ)^2
  refine ⟨(G : ℝ)^d * C * M * (F : ℝ)^d, by dsimp [M]; positivity,
    fun T β hT hTinv hβ hsmall I u => ?_⟩
  let A := orthantShell I q
  let B := physicalCrescent T β I q
  have hA := isOpen_orthantShell I q
  have hB := isOpen_physicalCrescent T β I q
  have hsh := roundAnnulus_subset_paddedClosedShell (d := d) hq
  have hb (x : Vec d) (hx : x ∈ roundAnnulus (0 : Vec d) 1 q) :=
    crescent_enclosure_of_small T β hq hsmall (hsh hx)
  have hpos (x : Vec d) (hx : x ∈ roundAnnulus (0 : Vec d) 1 q) : x ≠ 0 :=
    vecEuclideanNorm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hsh hx).1)
  have hm₁ := mapsTo_crescentChartInv hq T β I hb
  have hm₂ := mapsTo_crescentChart hq T β I hb
  have hn : B.Nonempty :=
    (orthantShell_nonempty (by omega) I hq).image _ |>.mono hm₁.image_subset
  have hfin := volume_roundAnnulus_lt_top (0 : Vec d) 1 (zero_lt_one.trans hq).le
  have hfina : volume A < ∞ := (measure_mono inter_subset_left).trans_lt hfin
  have hfinb : volume B < ∞ := (measure_mono inter_subset_left).trans_lt hfin
  obtain ⟨hL₁, hL₂, hDer⟩ := hBounds T β hT hTinv hβ hsmall
  exact poincare_sq_of_chart hA hB (hB.measure_pos _ hn) hfina hfinb
    ((contDiffOn_crescentChartInv T β hq hsmall).mono inter_subset_left)
    (measurable_crescentChartInv T β) (measurable_crescentChart T β) hm₁ hm₂
    (fun x hx => crescentChart_chartInv T β (hpos x hx.1) (hb x hx.1))
    (fun x hx => crescentChartInv_chart T β (hpos x hx.1) (hb x hx.1))
    (hL₂.mono (inter_subset_left.trans hsh)) (hL₁.mono (inter_subset_left.trans hsh))
    (by positivity) (fun x hx => hDer x hx.1) hC (hP I) u

/-- Place the normalized crescent at its physical centre and scale. -/
@[expose] def scaledPhysicalCrescent (c : Vec d) (R : ℝ)
    (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d)) (q : ℝ) : Set (Vec d) :=
  translateSet c (R • physicalCrescent T β I q)

/-- The physical crescent has the same uniform coefficient at every scale,
with the squared radius displayed separately. -/
theorem exists_uniform_poincare_sq_on_scaledPhysicalCrescent (hd : 2 ≤ d) {q : ℝ}
    (hq : 1 < q) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2 →
      ∀ (I : Finset (Fin d)) (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : H1Function (scaledPhysicalCrescent c R T β I q),
        (∫ x in scaledPhysicalCrescent c R T β I q,
          (u x - integralAverage (scaledPhysicalCrescent c R T β I q) u) ^ 2) ≤
          C * R ^ 2 * ∫ x in scaledPhysicalCrescent c R T β I q, vecNormSq (u.grad x) := by
  obtain ⟨C, hC, hP⟩ := exists_uniform_poincare_sq_on_physicalCrescent hd hq K
  exact ⟨C, hC, fun T β hT hTi hβ hsmall I c R hR =>
    poincare_sq_translate_smul (hP T β hT hTi hβ hsmall I) c hR⟩

end IsotropicDrift.Foundations.Poincare
