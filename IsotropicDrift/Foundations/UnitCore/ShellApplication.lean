/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import IsotropicDrift.Foundations.Truncation.SobolevConstant
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.UnitCore.AnnularBudget
import IsotropicDrift.Foundations.UnitCore.CoefficientExtension
import IsotropicDrift.Foundations.UnitCore.OldBallSize
import IsotropicDrift.Foundations.UnitCore.RepairGeometry
import IsotropicDrift.Foundations.UnitCore.ShellExterior

/-!
# Application of annular Harnack and multiplicative truncation

The pointwise exterior bounds of Section 13, follow from the
application in the paper. The old ball sizes follow from the component
bound in (T3) and the inclusion of the 2.50-balls from p.fixed(b).
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open Construction RoughDrift Truncation

private theorem driftExponent_nat {d : ℕ} : driftExponent d = (2 * d : ℕ) := by
  rw [driftExponent, ← ENNReal.ofReal_natCast]
  push_cast
  ring_nf

/-- The annular Harnack input is the local conclusion of t.harnack
(Section 4) in the line-87 regime: old radii at most
.001 times the Harnack scale, zero drift in the old 2.10-balls, and
normalized drift budget at most one. -/
theorem exists_repair_exterior_cap (d : ℕ) (hd : 3 ≤ d) (CH Λ : ℝ)
    (hCH : 0 ≤ CH) (hΛ : 0 ≤ Λ) :
    ∃ S δ : ℝ, 2 ≤ S ∧ 0 < δ ∧
    ∀ shell : ℝ, S ≤ shell →
    ∀ (z : Vec d) (R T ε L : ℝ), 0 < R → R ≤ T → 0 ≤ ε → ε ≤ δ → 1 ≤ L →
    ∀ (N : ℕ), 0 < N →
    ∀ (y : Fin N → Vec d) (ρ : Fin N → ℝ), (∀ i, 0 < ρ i ∧ 0.08 * ρ i ≤ T) →
      let W := euclideanBall z (2 * R)
      let H := fun i => euclideanClosedBall (y i) (3.5 * ρ i)
      let Ω := exterior W H
      let Ω₀ := W \ ⋃ i, euclideanClosedBall (y i) (ρ i)
      (∀ i, euclideanClosedBall (y i) (4 * ρ i) ⊆ W) →
      (∀ i j, i ≠ j → 6 * (ρ i + ρ j) < vecEuclideanNorm (y i - y j)) →
    ∀ (old : Set (Label d)), (∀ β ∈ old, 0 < β.radius) →
    ∀ K : Set (Vec d), MeasurableSet K → ballUnion 2.50 old ⊆ K →
      (∀ i, ∀ x ∈ K ∩ (euclideanClosedBall (y i) (4 * ρ i) \ euclideanBall (y i) (2 * ρ i)),
        ∀ v ∈ connectedComponentIn K x, ∀ w ∈ connectedComponentIn K x,
          vecEuclideanNorm (v - w) ≤ 0.00032 * ρ i) →
      (∀ w : H1Function (univ : Set (Vec d)),
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Kᶜ)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Kᶜ)).toReal) →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ → IsBoundedCoercive a W κ M →
      (∀ᵐ x ∂volumeOn W, x ∉ K → ∀ ξ,
        (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
    ∀ F : Vec d → Vec d, MemDriftLpOn W F →
      (∀ᵐ x ∂volumeOn (Ω₀ ∩ K), F x = 0) →
      T ^ (1 / 2 : ℝ) *
        (eLpNorm (fun x => vecEuclideanNorm (F x)) (driftExponent d) (volumeOn Ω₀)).toReal ≤
        2 * ε * L ^ (-(5 / 4 : ℝ)) →
      (∀ i, ∀ x ∈ euclideanSphere (y i) (3.5 * ρ i),
        let s := 0.08 * ρ i
        let V := euclideanBall x (2 * s)
        (∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.001 * s) →
        (∀ᵐ w ∂volumeOn (V ∩ ballUnion 2.10 old), F w = 0) →
        s * (avgLpNorm (2 * d : ℕ) V (fun w => vecEuclideanNorm (F w))).toReal ≤ 1 →
        ∀ v : H1Function V,
          (∀ᵐ w ∂volumeOn V, 0 < v w) →
          IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) V v 0 (fun w => v w • F w) →
          ∃ lo hi, hi - lo ≤ 2 * CH ∧
            ∀ᵐ w ∂volumeOn (euclideanBall x (s / 2)), Real.log (v w) ∈ Icc lo hi) →
    ∀ u : H1Function W, MemH10 W (fun x => u x - 1) →
      IsWeakDivergenceFormH10SolutionOn (fun x => (a x).transpose) W u 0 (fun x => u x • F x) →
      ContinuousOn u.toFun W → (∃ l k : ℝ, 0 < l ∧ ∀ x ∈ W, l ≤ u x ∧ u x ≤ k) →
      ∀ x ∈ Ω, ((2 * shell) ^ N)⁻¹ ≤ u x ∧ u x ≤ (2 * shell) ^ N := by
  obtain ⟨S, δ₀, hS, hδ₀, hcap⟩ := exists_shell_exterior_bounds d hd CH Λ hCH hΛ
  obtain ⟨δ₁, hδ₁, hbudget⟩ := exists_annular_harnack_budget d hd
  refine ⟨S, min δ₀ δ₁, hS, lt_min hδ₀ hδ₁, ?_⟩
  intro shell hs z R T ε L hR hRT hε hεD hL N hN y ρ hρ W H Ω Ω₀ h4W hsep old hold
    K hK hK₂ hdiam hSob a κ M hκ ha hsharp F hF hzero hT2 hH u hu hEq hcont hrange
  have hpos (i : Fin N) : 0 < ρ i := (hρ i).1
  have hW : IsOpen W := isOpen_euclideanBall _ _
  have h4 (i : Fin N) {x : Vec d} (hx : x ∈ H i) : x ∈ euclideanClosedBall (y i) (4 * ρ i) := by
    have hi := hpos i
    have hx' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (show 0 ≤ 3.5 * ρ i by positivity)).mp hx
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr (by linarith only [hx', hi])
  have hdisj : Pairwise fun i j => Disjoint (H i) (H j) :=
    fun i j hij => (core_neighborhood_disjoint hpos hsep hij).mono_left (fun _ hx => h4 i hx)
  have hΩ₀ : Ω ⊆ Ω₀ := by
    intro x hx
    refine ⟨hx.1, fun hm => hx.2 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    have hri := hpos i
    have hh := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hri.le).mp hi
    exact mem_iUnion.mpr ⟨i, (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
      (by linarith only [hh, hri])⟩
  have norm_bound : ∀ V ⊆ Ω₀, T ^ (1 / 2 : ℝ) *
      (eLpNorm (fun x => vecEuclideanNorm (F x)) (driftExponent d) (volumeOn V)).toReal ≤
        2 * ε * L ^ (-(5 / 4 : ℝ)) := by
    intro V hV
    have hμ := Measure.restrict_mono_set volume hV
    have hμW := Measure.restrict_mono_set volume (sdiff_subset : Ω₀ ⊆ W)
    have hh := ENNReal.toReal_mono (hF.2.mono_measure hμW).eLpNorm_ne_top
      (eLpNorm_mono_measure _ hμ)
    exact (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (hR.trans_le hRT).le _)).trans hT2
  have hsharpT : ∀ᵐ x ∂volumeOn (Ω \ K), ∀ ξ,
      (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart ((a x).transpose)) ξ) := by
    have hm := Measure.restrict_mono_set volume ((sdiff_subset : Ω \ K ⊆ Ω).trans (sdiff_subset : Ω ⊆ W))
    have hcl : IsClosed (⋃ i, H i) := isClosed_iUnion_of_finite fun i =>
      (isCompact_euclideanClosedBall (y i) (mul_nonneg (by norm_num) (hpos i).le)).isClosed
    have hE := (hW.sdiff hcl).measurableSet.diff hK
    filter_upwards [ae_mono hm hsharp, ae_restrict_mem hE] with x hx hxe v
    rw [vecDot_matVecMul_symmPart]
    have ht : vecDot v (matVecMul ((a x).transpose) v) = vecDot v (matVecMul (a x) v) := by
      simpa only [vecDot, matVecMul_apply, Matrix.mulVec, dotProduct] using
        Matrix.dotProduct_transpose_mulVec (a x) v v
    rw [ht]
    exact hx hxe.2 v
  refine hcap shell hs z R T ε L hR hRT hε (hεD.trans (min_le_left _ _)) hL N hN y ρ hpos
    (fun i x hx => h4W i (h4 i hx)) hdisj K hK hSob _ κ M hκ (isBoundedCoercive_transpose ha)
    hsharpT F hF (ae_mono (Measure.restrict_mono_set volume (inter_subset_inter_left _ hΩ₀)) hzero)
    (norm_bound Ω hΩ₀) u hu hEq hcont hrange ?_ ?_
  · intro i x hx
    have hi := hpos i
    exact (euclideanBall_mono (show 0 ≤ 0.04 * ρ i by positivity) (by linarith only [hi])).trans
      ((annular_harnack_ball_subset hi hx).trans (sdiff_subset.trans (h4W i)))
  · intro i x hx
    let s := 0.08 * ρ i
    let V := euclideanBall x (2 * s)
    have hi := hpos i
    have hs' : 0 < s := mul_pos (by norm_num) hi
    have hAnn := annular_harnack_ball_subset hi hx
    have hV' : V ⊆ Ω₀ := by
      intro w hw
      have hw' := hAnn hw
      refine ⟨h4W i hw'.1, fun hm => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hm
      have hj₀ := hpos j
      have hdist := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hj₀.le).mp hj
      by_cases he : i = j
      · subst j
        exact hw'.2 ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr
          (by linarith only [hdist, hi]))
      · apply disjoint_left.mp (core_neighborhood_disjoint hpos hsep he) hw'.1
        exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
          (by linarith only [hdist, hj₀])
    have hVW : V ⊆ W := hV'.trans sdiff_subset
    have hsize : ∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.001 * s := by
      rintro β hβ ⟨w, hwβ, hwV⟩
      have hβ' := hold β hβ
      have hb : euclideanBall β.center (2.50 * β.radius) ⊆ K := by
        intro q hq
        apply hK₂
        exact mem_iUnion₂.mpr ⟨β, hβ,
          (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hq⟩
      have hwK := hb ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr
        ((show vecEuclideanNorm (w - β.center) < 2.10 * β.radius from hwβ).trans
          (by linarith only [hβ'])))
      have hdiam' := four_mul_old_radius_le_of_component (by omega) hβ' hb
        (show w ∈ closedEBall β.center (2.10 * β.radius) from
          (show vecEuclideanNorm (w - β.center) ≤ 2.10 * β.radius from le_of_lt hwβ))
        (hdiam i w ⟨hwK, hAnn hwV⟩)
      change β.radius ≤ 0.001 * (0.08 * ρ i)
      linarith only [hdiam']
    have hzeroold : ∀ᵐ w ∂volumeOn (V ∩ ballUnion 2.10 old), F w = 0 := by
      apply ae_mono (Measure.restrict_mono_set volume (inter_subset_inter hV' ?_)) hzero
      intro w hw
      obtain ⟨β, hβ, hmem⟩ := mem_iUnion₂.mp hw
      exact hK₂ (mem_iUnion₂.mpr ⟨β, hβ,
        (show vecEuclideanNorm (w - β.center) < 2.10 * β.radius from hmem).trans
          (by linarith only [hold β hβ])⟩)
    have hbud := norm_bound V hV'
    rw [driftExponent_nat] at hbud
    have hbud' := hbudget x s T ε L hs' (hρ i).2 hε (hεD.trans (min_le_right _ _)) hL _ hbud
    let v := u.restrict (isOpen_euclideanBall _ _) hVW
    have hvpos : ∀ᵐ w ∂volumeOn V, 0 < v w := by
      obtain ⟨l, k, hl, hr⟩ := hrange
      exact ae_restrict_of_forall_mem (isOpen_euclideanBall _ _).measurableSet
        fun w hw => hl.trans_le (hr w (hVW hw)).1
    have hweak := (hEq.toIsWeakDivergenceFormSolutionOn hW).restrict hW (isOpen_euclideanBall _ _) hVW
    obtain ⟨lo, hi, hband, hb⟩ := hH i x hx hsize hzeroold hbud' v hvpos hweak
    have he : s / 2 = 0.04 * ρ i := by dsimp [s]; ring
    rw [he] at hb
    exact ⟨lo, hi, hband, hb⟩

end IsotropicDrift.Foundations.UnitCore
