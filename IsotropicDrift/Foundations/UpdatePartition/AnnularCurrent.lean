/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The estimate for a single annular current

The estimate at Section 11 follows from the annular lift of
Section 8 and the gradient bound at Section 11.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The construction and the lift use the same closed old obstacle. -/
theorem obstacleSet_oldBalls (p : ConstructionParams d) (st : State d) :
    obstacleSet (oldBalls p st.labels) = closure (oldObstacle p st.labels) := by
  unfold obstacleSet
  congr 1
  unfold ballsSet oldBalls retainedLabels oldObstacle oldObstacleSet fixedObstacle ballsUnion
  ext x
  simp only [mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
    exact ⟨B, hB, hx⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hx⟩

/-- The annular lift bound from Section 11. Its domain and support
are those verified in Section 11. -/
theorem liftZI_support_and_avgLpNorm_le (κ : KitConstants d) (p : ConstructionParams d)
    (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
    (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) (i : Label d)
    (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p)
    (hB : IsFixedObstacleBalls p n (oldBalls p st.labels))
    (hclear : ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation)
    (hdom : ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
      (fun x => vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z x)))
    (hgrad : ∀ᵐ x ∂volume.restrict (clearA i.center i.radius),
      vecEuclideanNorm (dat.dlam i x) ≤ 5 / i.radius) :
    let A := clearA i.center i.radius
    let Ap := clearAplus i.center i.radius
    let w := liftZI p kit dat n σ Pm st ω ν z i
    VecMemLp (4 * d : ℕ) univ w ∧ (∀ᵐ x ∂volume, x ∉ Ap → w x = 0) ∧
    vecAvgLpNorm (4 * d : ℕ) Ap w ≤ ENNReal.ofReal (5 * κ.C) *
      vecAvgLpNorm (2 * d : ℕ) A
        (vecIndicator (Vext p st.labels) (trialQ p dat n σ Pm st ω ν z)) := by
  dsimp only
  let K := obstacleSet (oldBalls p st.labels)
  let A := clearA i.center i.radius
  let Ap := clearAplus i.center i.radius
  let q := trialQ p dat n σ Pm st ω ν z
  let g (x : Vec d) := vecDot (dat.dlam i x) (q x)
  let μ := (volume A)⁻¹ • volume.restrict A
  have hV : Vext p st.labels = Kᶜ := by rw [Vext, ← obstacleSet_oldBalls p st]
  have hK : MeasurableSet K := isClosed_closure.measurableSet
  have hR : 0 < i.radius := hclear.1
  have hC : 0 ≤ κ.C := zero_le_one.trans κ.one_le_C
  have h5 : 0 ≤ 5 / i.radius := by positivity
  obtain ⟨hw, _, ⟨U, _, hU, hsupp⟩, _, hbound⟩ :=
    (hKit hstand n _ hB i.center i.radius i.generation hclear).1 g hdom
  have hraw : AEStronglyMeasurable (Kᶜ.indicator fun x => |g x|) (volume.restrict A) := by
    apply (aestronglyMeasurable_indicator_iff hK.compl).mpr
    rw [Measure.restrict_restrict hK.compl, inter_comm, ← sdiff_eq]
    exact continuous_abs.comp_aestronglyMeasurable hdom.1.aestronglyMeasurable
  have hm : AEStronglyMeasurable (Kᶜ.indicator fun x => |g x|) μ :=
    hraw.mono_ac Measure.smul_absolutelyContinuous
  have hgrad' : ∀ᵐ x ∂μ, vecEuclideanNorm (dat.dlam i x) ≤ 5 / i.radius :=
    hgrad.filter_mono (Measure.ae_mono' Measure.smul_absolutelyContinuous)
  have hnorm : avgLpNorm (2 * d : ℕ) A (Kᶜ.indicator fun x => |g x|) ≤
      ENNReal.ofReal (5 / i.radius) * vecAvgLpNorm (2 * d : ℕ) A
        (vecIndicator Kᶜ q) := by
    let F (x : Vec d) := vecEuclideanNorm (vecIndicator Kᶜ q x)
    change eLpNorm _ _ μ ≤ ENNReal.ofReal (5 / i.radius) * eLpNorm F _ μ
    rw [← abs_of_nonneg h5, ← Real.enorm_eq_ofReal_abs, ← eLpNorm_const_smul]
    refine eLpNorm_mono_ae_real hm ?_
    filter_upwards [hgrad'] with x hx
    rw [Real.norm_eq_abs]
    by_cases hxK : x ∈ Kᶜ
    · rw [indicator_of_mem hxK, abs_abs]
      change |g x| ≤ (5 / i.radius) * F x
      have hq : vecIndicator Kᶜ q x = q x := by simp only [vecIndicator, hxK, ite_true]
      rw [show F x = vecEuclideanNorm (q x) by dsimp only [F]; rw [hq]]
      exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right hx (vecEuclideanNorm_nonneg _))
    · rw [indicator_of_notMem hxK, abs_zero]
      change 0 ≤ (5 / i.radius) * F x
      exact mul_nonneg h5 (vecEuclideanNorm_nonneg _)
  refine ⟨hw, hsupp.mono (fun x hx hxa => hx (fun hxu => hxa (hU hxu))), ?_⟩
  rw [hV]
  exact hbound.trans (calc
    _ ≤ _ := mul_le_mul_right hnorm _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC hR.le)]
      congr 2
      field_simp)

end IsotropicDrift.Construction

end
