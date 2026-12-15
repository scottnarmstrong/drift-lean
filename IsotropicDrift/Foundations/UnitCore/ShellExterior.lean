/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.SobolevConstant
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import IsotropicDrift.Foundations.UnitCore.AnnulusChain
import IsotropicDrift.Foundations.GeomTopo.CapEuclid
import IsotropicDrift.Foundations.UnitCore.ExteriorBounds
import IsotropicDrift.Foundations.UnitCore.ExteriorSobolev
import IsotropicDrift.Foundations.UnitCore.VolumePowers
import IsotropicDrift.Foundations.Truncation.CoefficientBounds

/-!
# The exterior estimate for the repair ball

Part (i) of l.unit, Section 13, with the local Harnack
bands and e.rep.sob as inputs. The (T2) drift norm is unnormalized, and
R ≤ T yields the small, dimensional budget in multiplicative truncation.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open Truncation RoughDrift

private theorem frontier_closed_ball_subset_sphere {d : ℕ} (c : Vec d) {r : ℝ} (hr : 0 < r) :
    frontier (euclideanClosedBall c r) ⊆ euclideanSphere c r := by
  intro x hx
  have hcl : x ∈ euclideanClosedBall c r := by
    have hc := frontier_subset_closure hx
    rwa [(isClosed_euclideanClosedBall c r).closure_eq] at hc
  have ha := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le).mp hcl
  apply (mem_euclideanSphere_iff_norm hr.le).mpr
  apply le_antisymm ha
  by_contra! hbad
  have hball := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mpr hbad
  have hInt := interior_maximal (euclideanBall_subset_euclideanClosedBall c r)
    (isOpen_euclideanBall c r) hball
  exact (mem_interior_iff_notMem_frontier hcl).1 hInt hx

/-- Part (i) of l.unit, using the local annular conclusion of
t.harnack (Section 4, used in the paper), e.rep.sob, and the ordinary L²ᵈ bound (T2). -/
theorem exists_shell_exterior_bounds (d : ℕ) (hd : 3 ≤ d) (CH Λ : ℝ)
    (hCH : 0 ≤ CH) (hΛ : 0 ≤ Λ) :
    ∃ S δ : ℝ, 2 ≤ S ∧ 0 < δ ∧
    ∀ shell : ℝ, S ≤ shell →
    ∀ (c : Vec d) (R T ε L : ℝ), 0 < R → R ≤ T → 0 ≤ ε → ε ≤ δ → 1 ≤ L →
    ∀ (m : ℕ), 0 < m →
    ∀ (y : Fin m → Vec d) (r : Fin m → ℝ), (∀ j, 0 < r j) →
      let W := euclideanBall c (2 * R)
      let H := fun j => euclideanClosedBall (y j) (3.5 * r j)
      let Ω := exterior W H
      (∀ j, H j ⊆ W) → (Pairwise fun i j => Disjoint (H i) (H j)) →
    ∀ K : Set (Vec d), MeasurableSet K →
      let E := Ω \ K
      (∀ w : H1Function (univ : Set (Vec d)),
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Kᶜ)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Kᶜ)).toReal) →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ → IsBoundedCoercive a W κ M →
      (∀ᵐ x ∂volumeOn E, ∀ ξ,
        (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ)) →
    ∀ F : Vec d → Vec d, MemDriftLpOn W F →
      (∀ᵐ x ∂volumeOn (Ω ∩ K), F x = 0) →
      T ^ (1 / 2 : ℝ) *
        (eLpNorm (fun x => vecEuclideanNorm (F x)) (driftExponent d) (volumeOn Ω)).toReal ≤
        2 * ε * L ^ (-(5 / 4 : ℝ)) →
    ∀ u : H1Function W, MemH10 W (fun x => u x - 1) →
      IsWeakDivergenceFormH10SolutionOn a W u 0 (fun x => u x • F x) →
      ContinuousOn u.toFun W → (∃ l k : ℝ, 0 < l ∧ ∀ x ∈ W, l ≤ u x ∧ u x ≤ k) →
      (∀ j, ∀ z ∈ euclideanSphere (y j) (3.5 * r j),
        euclideanBall z (0.04 * r j) ⊆ W) →
      (∀ j, ∀ z ∈ euclideanSphere (y j) (3.5 * r j), ∃ lo hi : ℝ, hi - lo ≤ 2 * CH ∧
        ∀ᵐ x ∂volumeOn (euclideanBall z (0.04 * r j)), Real.log (u x) ∈ Icc lo hi) →
      ∀ x ∈ Ω, ((2 * shell) ^ m)⁻¹ ≤ u x ∧ u x ≤ (2 * shell) ^ m := by
  obtain ⟨S, hS, hshell⟩ := exists_shell_ratio_of_annular_harnack d hd CH hCH
  obtain ⟨C, hC, hbound⟩ := exterior_unit_trace_bounds d hd
  let β := (volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / (2 * (d : ℝ))) * (2 : ℝ) ^ (1 / 2 : ℝ)
  let k := (Real.sqrt (1 / 2 : ℝ))⁻¹
  let C' := C * Λ * k * β * k * 2
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hk : 0 ≤ k := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := Real.log 2 / (C' + 1)
  have hδ : 0 < δ := div_pos hlog (by linarith only [hC'])
  refine ⟨S, δ, hS, hδ, ?_⟩
  intro shell hthreshold c R T ε L hR hRT hε hεδ hL m hm y r hr W H Ω hHW hdisj
    K hK E hSob a κ M hκ ha hsharp F hF hzero hT2 u htrace hsol hcont hrange hsub hband
  have hR' : 0 < 2 * R := mul_pos two_pos hR
  have hW : IsOpen W := isOpen_euclideanBall _ _
  have hWb : Bornology.IsBounded W := Metric.isBounded_ball.subset (euclideanBall_subset_supBall hR')
  have hWvol : volume W ≠ 0 := (volume_euclideanBall_pos c hR').ne'
  have hH (j : Fin m) : IsCompact (H j) := isCompact_euclideanClosedBall _
    (mul_nonneg (by norm_num) (hr j).le)
  have hΩ : IsOpen Ω := hW.sdiff (isClosed_iUnion_of_finite fun j => (hH j).isClosed)
  have hE : MeasurableSet E := hΩ.measurableSet.diff hK
  have hEΩ : E ⊆ Ω := sdiff_subset
  have hΩW : Ω ⊆ W := sdiff_subset
  let μ := volumeOn W
  let ν := volumeOn E
  have hν : ν ≤ μ := Measure.restrict_mono_set volume (hEΩ.trans hΩW)
  have ha' : AEMeasurable a μ :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (ha.meas i j).aemeasurable
  have hell : ∀ᵐ x ∂μ, ∀ ξ, κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ) :=
    ha.coercive.mono fun x hx v => (hx v).trans_eq (vecDot_matVecMul_symmPart _ _).symm
  let Q := (eLpNorm (fun x => vecEuclideanNorm (F x)) (driftExponent d) (volumeOn Ω)).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hFν := hF.2.mono_measure hν
  have hFlux := memLp_fluxMagnitude hκ (ha'.mono_measure hν) (hF.1.mono_measure hν) hFν (ae_mono hν hell)
  have hflux : (eLpNorm (fun x => fluxMagnitude (a x) (F x)) (driftExponent d) ν).toReal ≤ k * Q := by
    have hscaled : MemLp (k • (fun x => vecEuclideanNorm (F x))) (driftExponent d) ν := hFν.const_smul k
    have hnorm : eLpNorm (fun x => fluxMagnitude (a x) (F x)) (driftExponent d) ν ≤
        eLpNorm (k • (fun x => vecEuclideanNorm (F x))) (driftExponent d) ν := by
      apply eLpNorm_mono_ae hFlux.aestronglyMeasurable
      filter_upwards [hsharp] with x hx
      change ‖fluxMagnitude (a x) (F x)‖ ≤ ‖k * vecEuclideanNorm (F x)‖
      have hh : 0 ≤ fluxMagnitude (a x) (F x) := Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg hh, Real.norm_of_nonneg (mul_nonneg hk (vecEuclideanNorm_nonneg _))]
      exact fluxMagnitude_le (by norm_num) hx _
    have hm := ENNReal.toReal_mono hscaled.eLpNorm_ne_top hnorm
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hk] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      (hF.2.mono_measure (Measure.restrict_mono_set volume hΩW)).eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hEΩ))) hk)
  have hvol : (volume E).toReal ^ (1 / (2 * (d : ℝ))) ≤ β * R ^ (1 / 2 : ℝ) := by
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hWb.measure_lt_top.ne (measure_mono (hEΩ.trans hΩW)))
      (by positivity : 0 ≤ 1 / (2 * (d : ℝ)))).trans_eq ?_
    rw [volume_ball_power_two_dim (by omega) c hR', Real.mul_rpow (by norm_num) hR.le]
    exact (mul_assoc _ _ _).symm
  have hZ : Ω \ E = Ω ∩ K := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, by_contra fun hk => hx.2 ⟨hx.1, hk⟩⟩
    · exact fun hx => ⟨hx.1, fun he => he.2 hx.2⟩
  have hbudget :
      C * Λ * k * (volume E).toReal ^ (1 / (2 * (d : ℝ))) *
        (eLpNorm (fun x => fluxMagnitude (a x) (F x)) (driftExponent d) ν).toReal ≤ Real.log 2 := by
    have hsmall : R ^ (1 / 2 : ℝ) * Q ≤ 2 * ε :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le hRT (by norm_num)) hQ).trans
        (hT2.trans (mul_le_of_le_one_right (mul_nonneg zero_le_two hε)
          (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))))
    have hδ' : (C' + 1) * δ = Real.log 2 := by
      dsimp [δ]
      rw [mul_comm, div_mul_cancel₀ _ (by linarith only [hC'])]
    calc
      _ ≤ C * Λ * k * (β * R ^ (1 / 2 : ℝ)) * (k * Q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvol (by positivity)) hflux ENNReal.toReal_nonneg
          (by positivity)
      _ = (C' / 2) * (R ^ (1 / 2 : ℝ) * Q) := by dsimp only [C']; ring
      _ ≤ (C' / 2) * (2 * ε) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = C' * ε := by ring
      _ ≤ (C' + 1) * δ :=
        mul_le_mul (by linarith) hεδ hε (by linarith only [hC'])
      _ = _ := hδ'
  have hpos (x : Vec d) (hx : x ∈ W) : 0 < u x := by
    obtain ⟨l, k, hl, hh⟩ := hrange
    exact hl.trans_le (hh x hx).1
  have hratio (j : Fin m) (x : Vec d) (hx : x ∈ frontier (H j))
      (z : Vec d) (hz : z ∈ frontier (H j)) : u x ≤ shell * u z :=
    hshell shell hthreshold W (y j) (r j) (hr j) u.toFun hcont hpos (hsub j) (hband j)
      x (frontier_closed_ball_subset_sphere _ (mul_pos (by norm_num) (hr j)) hx)
      z (frontier_closed_ball_subset_sphere _ (mul_pos (by norm_num) (hr j)) hz)
  exact hbound m hm W H hW hWb hWvol ⟨c, 2 * R, hR', rfl⟩ hH hHW hdisj
    E hE hEΩ a κ Λ shell hκ (hS.trans hthreshold) ha' ⟨M, ha.bound⟩ hell hsharp
    (fun w hw => exterior_sobolev_for_constant_hole_test hd hW hK H hH hSob w hw)
    F hF.1 hF.2 (hZ.symm ▸ hzero) hbudget u hcont hrange htrace hsol hratio

end IsotropicDrift.Foundations.UnitCore
