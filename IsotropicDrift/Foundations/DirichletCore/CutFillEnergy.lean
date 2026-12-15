/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
import IsotropicDrift.Foundations.DirichletCore.PieceNormSum
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Weighted energy of the cut fill on the comparison domain

The paper, Section 15.
-/

public section

open Set Function MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ}
variable {H : Set (Label d)} {U : Set (Vec d)}

private theorem gradient_norm_le_weighted {D : Set (Vec d)} {a : Vec d → ℝ} {F : Vec d → Vec d}
    (hF : MemVectorL2On D F)
    (h : ∀ᵐ x ∂volume.restrict D, vecEuclideanNorm (F x) ≤ 3 * |a x|) :
    vecLpNorm 2 D F ≤ ENNReal.ofReal 3 * eLpNorm a 2 (volume.restrict D) := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF.memLp_vecEuclideanNorm.aestronglyMeasurable
  simpa only [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)] using h

/-- The factor 3M in the weighted energy bound of Section 15 for the
same cut fill. The coefficient comparison is needed only off the plateaux. -/
theorem exists_h10_cutFill_weighted_gradient_le (hH : IsAdmissibleHierarchy p.S n H)
    (hU : IsFillWindow U)
    (hAb : Bornology.IsBounded
      (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y))
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (w : H1Function U)
    (hw : ∃ w₀ : H10Function U, w₀.toFun =ᵐ[volume.restrict U] w.toFun)
    {M : ℝ} (hM : 1 ≤ M) (hκ : κ.C ^ (n + 1) ≤ M)
    {a : Vec d → ℝ} (ha : AEStronglyMeasurable a (volume.restrict U))
    (hOff : ∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
      vecEuclideanNorm (w.grad x) ≤ 3 * |a x|) :
    ∃ tw : H10Function U, tw.toFun =ᵐ[volume.restrict U] cutFill kit H U w.toFun ∧
      vecLpNorm 2 U tw.grad ≤ ENNReal.ofReal (3 * M) * eLpNorm a 2 (volume.restrict U) := by
  classical
  let A := ⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y
  let I := labelsInside H 3.6 A
  let D := U ∩ A
  obtain ⟨_, hA, _⟩ := fill_window_geometry hH hAb hU
  obtain ⟨tw, DΦ, htw, htD, _, hnorm⟩ :=
    exists_h10_cutFill_with_gradient hH hU hAb hfill hstanding w hw
  change _ ≤ ENNReal.ofReal (κ.C ^ (n + 1)) * vecLpNorm 2 (D \ fillBalls I 3.20) w.grad at hnorm
  have htD' : ∀ᵐ x ∂volume.restrict U, tw.grad x = if x ∈ D then DΦ x else w.grad x := htD
  have hDₒ : IsOpen D := hU.1.inter hA
  have hplateau {y : Vec d} (hy : y ∈ U) (hp : y ∈ fillBalls H 3.20) :
      y ∈ fillBalls I 3.20 ∧ y ∈ D := by
    obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hp
    have hb' : y ∈ eBall β.center (3.6 * (cRad d * β.radius)) :=
      (show vecEuclideanNorm (y - β.center) < _ from hb).trans
        (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))
    have hβA := (ball_subset_component (by norm_num) hH hβ hb').trans
      (show connectedComponentIn (fillBalls H 3.6) y ⊆ A from
        fun z hz => mem_iUnion₂.mpr ⟨y, ⟨mem_iUnion₂.mpr ⟨β, hβ, hb'⟩, hy⟩, hz⟩)
    exact ⟨mem_iUnion₂.mpr ⟨β, ⟨hβ, hβA⟩, hb⟩, hy, hβA hb'⟩
  have hDsub : D ⊆ U := inter_subset_left
  have hDoff : D \ fillBalls I 3.20 ⊆ U \ fillBalls H 3.20 :=
    fun x hx => ⟨hx.1.1, fun h => hx.2 (hplateau hx.1.1 h).1⟩
  have hOoff : U \ D ⊆ U \ fillBalls H 3.20 :=
    fun x hx => ⟨hx.1, fun h => hx.2 (hplateau hx.1 h).2⟩
  have hW {V : Set (Vec d)} (hV : V ⊆ U) : MemVectorL2On V w.grad :=
    fun j => (w.gradMemL2 j).mono_measure (Measure.restrict_mono_set volume hV)
  have he : ENNReal.ofReal (3 * M) = ENNReal.ofReal M * ENNReal.ofReal 3 := by
    rw [mul_comm (3 : ℝ), ENNReal.ofReal_mul (zero_le_one.trans hM)]
  have h₁ : vecLpNorm 2 D tw.grad ≤ ENNReal.ofReal (3 * M) * eLpNorm a 2 (volume.restrict D) := by
    have hEq : tw.grad =ᵐ[volume.restrict D] DΦ := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hDsub) htD',
        ae_restrict_mem hDₒ.measurableSet] with x hx hy
      rwa [ite_eq_left hy] at hx
    change eLpNorm (fun x => vecEuclideanNorm (tw.grad x)) 2 (volume.restrict D) ≤ _
    rw [eLpNorm_congr_ae (hEq.mono fun _ he => congrArg vecEuclideanNorm he)]
    refine hnorm.trans ?_
    have hW' := gradient_norm_le_weighted (hW (sdiff_subset.trans hDsub))
      (ae_mono (Measure.restrict_mono_set volume hDoff) hOff)
    rw [he, mul_assoc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hκ)
      (hW'.trans (mul_le_mul_right (eLpNorm_mono_measure a
        (Measure.restrict_mono_set volume sdiff_subset)) _))
  have h₂ : vecLpNorm 2 (U \ D) tw.grad ≤ ENNReal.ofReal (3 * M) * eLpNorm a 2 (volume.restrict (U \ D)) := by
    have hEq : tw.grad =ᵐ[volume.restrict (U \ D)] w.grad := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume (sdiff_subset (s := U) (t := D))) htD',
        ae_restrict_mem (hU.1.measurableSet.diff hDₒ.measurableSet)] with x hx hy
      rwa [ite_eq_right hy.2] at hx
    change eLpNorm (fun x => vecEuclideanNorm (tw.grad x)) 2 (volume.restrict (U \ D)) ≤ _
    rw [eLpNorm_congr_ae (hEq.mono fun _ he => congrArg vecEuclideanNorm he)]
    exact (gradient_norm_le_weighted (hW sdiff_subset)
      (ae_mono (Measure.restrict_mono_set volume hOoff) hOff)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
  let P (i : Bool) : Set (Vec d) := if i then D else U \ D
  have hP : (⋃ i, P i) = U := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => by cases i; exact sdiff_subset; exact hDsub
    · intro x hx
      by_cases h : x ∈ D
      · exact mem_iUnion.mpr ⟨true, h⟩
      · exact mem_iUnion.mpr ⟨false, ⟨hx, h⟩⟩
  have hPo : ∀ i, MeasurableSet (P i) := by
    intro i
    cases i
    · exact hU.1.measurableSet.diff hDₒ.measurableSet
    · exact hDₒ.measurableSet
  have hdisj : Pairwise (Disjoint on P) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact disjoint_sdiff_left
    · exact disjoint_sdiff_right
    · exact (hij rfl).elim
  have hf : AEStronglyMeasurable (fun x => vecEuclideanNorm (tw.grad x)) (volume.restrict U) :=
    tw.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable
  refine ⟨tw, htw, ?_⟩
  change eLpNorm (fun x => vecEuclideanNorm (tw.grad x)) 2 (volume.restrict U) ≤ _
  have hh (i : Bool) : eLpNorm (fun x => vecEuclideanNorm (tw.grad x)) 2 (volume.restrict (P i)) ≤
      ENNReal.ofReal (3 * M) * eLpNorm a 2 (volume.restrict (P i)) := by
    cases i
    · exact h₂
    · exact h₁
  have h := eLpNorm_iUnion_le_of_local_bounds P hPo hdisj (by norm_num) le_rfl
    (by simpa only [hP] using hf) (by simpa only [hP] using ha) hh
  simpa only [hP] using h

end IsotropicDrift.Foundations.DirichletCore
