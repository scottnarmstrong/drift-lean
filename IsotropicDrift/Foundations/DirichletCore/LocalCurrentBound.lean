/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.DirichletCore.FlatLambda
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Current bounds in the sampling components

The paper, Section 11, applied at
Section 15.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction
open scoped ENNReal

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

/-- The cutoff is one on the quarter-radius sampling plateau of Section 11. -/
theorem sampCutoff_eq_one_of_mem_plateau (H : Set (Label d)) {β : Label d}
    (hr : 0 < cRad d * β.radius) {x : Vec d}
    (hx : x ∈ eBall β.center (cRad d * β.radius / 4)) :
    sampCutoff H (sampLabel β) x = 1 := by
  classical
  let s := sampLabel β
  let A : Set (Vec d × ℝ) :=
    {q | ∃ s' ∈ sampLabel '' H, s'.generation < s.generation ∧
      q = (s'.center, s'.radius)}
  have hq : quotientDistBalls A x s.center ≤ vecEuclideanNorm (x - s.center) := by
    refine (quotientDistBalls_le_paidLength A (P := [x, s.center]) ⟨rfl, rfl⟩).trans ?_
    rw [paidLength_cons_cons]
    change (if ∃ B ∈ A, x ∈ closedEBall B.1 B.2 ∧ s.center ∈ closedEBall B.1 B.2 then 0
      else vecEuclideanNorm (s.center - x)) + 0 ≤ _
    rw [add_zero, vecEuclideanNorm_sub_comm s.center x]
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact le_rfl
  have hrad : (4 / 3 : ℝ) * s.radius = cRad d * β.radius := by
    dsimp only [s, sampLabel]
    ring
  have hn : vecEuclideanNorm (x - s.center) < cRad d * β.radius / 4 := hx
  change Construction.ramp (1 / 4) (1 / 2) (quotientDistBalls A x s.center / (4 / 3 * s.radius)) = 1
  rw [hrad]
  have hsmall : quotientDistBalls A x s.center / (cRad d * β.radius) ≤ 1 / 4 :=
    (div_le_iff₀ hr).2 (by linarith only [hq, hn])
  unfold Construction.ramp
  rw [min_eq_left ((le_div_iff₀ (by norm_num)).mpr (by linarith only [hsmall])),
    max_eq_right zero_le_one]

/-- Applying FlatSpec on a whole sampling component gives its contribution to the
local current estimate at Section 11. The coefficient estimate away
from the plateaux contributes the factor 3 at Section 15. -/
theorem vecLpNorm_currentRep_le {Ω : Set (Vec d)} {Ls : Set (Label d)}
    {ζ : Label d → Vec d → ℝ} (hs : FlatHyp Ω Ls ζ)
    {κ : KitConstants d} {kit : Kit d} (hflat : FlatSpec κ kit.currentRep)
    {q : Vec d → Vec d} {F a : Vec d → ℝ}
    (hq : MemVectorL2On Ω q) (hF : MemLp F 2 (volume.restrict Ω))
    (heq : ∀ t : H10Function Ω, (∫ x in Ω, vecDot (q x) (t.grad x)) = ∫ x in Ω, F x * t x)
    (ha : ∀ᵐ x ∂volume.restrict (Ω \ flatK Ls ζ), vecEuclideanNorm (q x) ≤ 3 * |a x|)
    {r : ℝ} (hr : 0 ≤ r) (hRad : ∀ β ∈ Ls, β.radius ≤ r) :
    vecLpNorm 2 Ω (kit.currentRep Ω Ls ζ q F) ≤ ENNReal.ofReal κ.C *
      (3 * eLpNorm a 2 (volume.restrict Ω) +
        ENNReal.ofReal r * eLpNorm F 2 (volume.restrict Ω)) := by
  have hω := (hflat Ω Ls ζ hs).1 q F ⟨hq, hF, heq⟩
  have hE := hω.2.2 Ω hs.1.measurableSet Subset.rfl (fun β hβ _ =>
    subset_closure.trans (hs.2.2.1 β hβ).2)
  have hq' := hq.memLp_vecEuclideanNorm.mono_measure
    (Measure.restrict_mono_set volume (sdiff_subset : Ω \ flatK Ls ζ ⊆ Ω))
  have hqnorm : vecLpNorm 2 (Ω \ flatK Ls ζ) q ≤ 3 * eLpNorm a 2 (volume.restrict Ω) := by
    unfold vecLpNorm
    have ha' : ∀ᵐ x ∂volume.restrict (Ω \ flatK Ls ζ), ‖vecEuclideanNorm (q x)‖ ≤ 3 * ‖a x‖ :=
      ha.mono fun x hx => by simpa only [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)] using hx
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hq'.aestronglyMeasurable ha' 2).trans ?_
    rw [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (eLpNorm_mono_measure a (Measure.restrict_mono_set volume sdiff_subset)) _
  have hmeas := (continuous_flatLambda hs).aestronglyMeasurable.mul hF.aestronglyMeasurable
  have hΛ : ∀ᵐ x ∂volume.restrict Ω, ‖flatLambda Ls ζ x * F x‖ ≤ r * ‖F x‖ :=
    Filter.Eventually.of_forall fun x => by
      obtain ⟨hn, hu⟩ := flatLambda_nonneg_le hs hr hRad x
      rw [norm_mul, Real.norm_eq_abs (flatLambda Ls ζ x), abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  exact hE.trans (mul_le_mul_right (add_le_add hqnorm
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hΛ 2)) _)

end IsotropicDrift.Foundations.DirichletCore
