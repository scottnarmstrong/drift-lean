/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Foundations.SolutionOperators.Measurability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of the continuous representative of `h_z` (Section 15)

The print obtains measurability from continuous dependence of `h_z ∈ L²(B_z)` on `(a, b)`. Here
the solution map into `H¹(B_z)` is Borel for jointly measurable data
(`measurable_adjointSol_observations`). The data are made good on a null set, and the value at a
point `x` is defined as the upper limit of the averages of the solution over small cubes about `x`,
which converge to the continuous representative at every point of `B_z`.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

open Construction Foundations Foundations.RoughDrift

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The averages of a function over small cubes about a point of `U` converge to the value of its
continuous representative. -/
private theorem tendsto_average_of_ae_eq {U : Set (Vec d)} (hU : IsOpen U) {u H : Vec d → ℝ}
    (hH : ContinuousOn H U) (hu : u =ᵐ[volume.restrict U] H) {x : Vec d} (hx : x ∈ U) :
    Tendsto (fun n : ℕ =>
      (∫ y in U, (Metric.closedBall x (1 / ((n : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y * u y) /
        ∫ y in U, (Metric.closedBall x (1 / ((n : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y)
      atTop (𝓝 (H x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt H x := hH.continuousAt (hU.mem_nhds hx)
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ₁ hδ₂)
  refine ⟨N, fun n hn => ?_⟩
  set r : ℝ := 1 / ((n : ℝ) + 1) with hr
  have hr0 : 0 < r := Nat.one_div_pos_of_nat
  have hrN : r < min δ₁ δ₂ := lt_of_le_of_lt (one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
    (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
  set S := Metric.closedBall x r with hS
  have hSU : S ⊆ U := fun y hy =>
    hsub ((Metric.mem_closedBall.mp hy).trans_lt (hrN.trans_le (min_le_right _ _)))
  have hSm : MeasurableSet S := measurableSet_closedBall
  have hSfin : volume S ≠ ⊤ := (isCompact_closedBall x r).measure_lt_top.ne
  have hSpos : 0 < volume.real S :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x hr0).ne' hSfin
  have hden : ∫ y in U, S.indicator (fun _ => (1 : ℝ)) y = volume.real S := by
    rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one,
      measureReal_restrict_apply hSm, inter_eq_self_of_subset_left hSU]
  have hint : IntegrableOn H S := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall x r) (hH.mono hSU)
  have hnum : ∫ y in U, S.indicator (fun _ => (1 : ℝ)) y * u y = ∫ y in S, H y := by
    have h : (fun y => S.indicator (fun _ => (1 : ℝ)) y * u y) =ᵐ[volume.restrict U]
        S.indicator H := by
      filter_upwards [hu] with y hy
      by_cases h : y ∈ S
      · rw [indicator_of_mem h, indicator_of_mem h, one_mul, hy]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    rw [integral_congr_ae h, integral_indicator hSm, Measure.restrict_restrict hSm,
      inter_eq_self_of_subset_left hSU]
  have hdiff : ‖∫ y in S, (H y - H x)‖ ≤ ε / 2 * volume.real S := by
    refine norm_setIntegral_le_of_norm_le_const hSfin.lt_top fun y hy => ?_
    rw [← dist_eq_norm]
    exact (hclose ((Metric.mem_closedBall.mp hy).trans_lt
      (hrN.trans_le (min_le_left _ _)))).le
  have hsplit : ∫ y in S, (H y - H x) = (∫ y in S, H y) - H x * volume.real S := by
    rw [integral_sub hint (integrableOn_const hSfin), setIntegral_const, smul_eq_mul, mul_comm]
  rw [hden, hnum, Real.dist_eq]
  have heq : (∫ y in S, H y) / volume.real S - H x =
      (∫ y in S, (H y - H x)) / volume.real S := by
    rw [hsplit, sub_div, mul_div_cancel_right₀ _ hSpos.ne']
  rw [heq, abs_div, abs_of_pos hSpos, div_lt_iff₀ hSpos]
  exact lt_of_le_of_lt hdiff (mul_lt_mul_of_pos_right (half_lt_self hε) hSpos)

/-- **Step (4)**: there is a field, measurable in `ω` at every point, which agrees at every point
of `U` with every continuous representative of a solution of the `h_z` problem, almost surely. -/
theorem localFactor_measurable_representative (P : Measure Ω) (hd : 3 ≤ d) {U : Set (Vec d)}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {a : Ω → CoeffField d}
    {b e : Ω → Vec d → Vec d} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    (ha : Measurable (Function.uncurry a)) (he : Measurable (Function.uncurry e))
    (hgood : ∀ᵐ ω ∂P, (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (a ω x - 1) ξ) ≤ c * vecEuclideanNorm ξ) ∧
      (∀ i : Fin d, MemLp (fun x => b ω x i) (2 * d : ℕ) (volume.restrict U)) ∧
      b ω =ᵐ[volume.restrict U] e ω) :
    ∃ Hz : Ω → Vec d → ℝ, (∀ x, Measurable fun ω => Hz ω x) ∧
      ∀ᵐ ω ∂P, ∀ v : H1Function U, IsUnitAdjointSolution U (a ω) (b ω) v →
        ContinuousOn v.toFun U → ∀ x ∈ U, Hz ω x = v x := by
  classical
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let a' : Ω → CoeffField d := fun ω x => if ω ∈ N then 1 else a ω x
  let e' : Ω → Vec d → Vec d := fun ω x => if ω ∈ N then 0 else e ω x
  have hgoodN : ∀ ω, ω ∉ N → (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (a ω x - 1) ξ) ≤ c * vecEuclideanNorm ξ) ∧
      (∀ i : Fin d, MemLp (fun x => b ω x i) (2 * d : ℕ) (volume.restrict U)) ∧
      b ω =ᵐ[volume.restrict U] e ω := fun ω hω => by
    by_contra h
    exact hω (hsub h)
  have ha' : Measurable (Function.uncurry a') :=
    Measurable.ite (measurable_fst hNm) measurable_const ha
  have he' : Measurable (Function.uncurry e') :=
    Measurable.ite (measurable_fst hNm) measurable_const he
  have hnear (ω : Ω) : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a' ω x - 1) ξ) ≤ c * vecEuclideanNorm ξ := by
    by_cases hω : ω ∈ N
    · refine Eventually.of_forall fun x ξ => ?_
      have h0 : matVecMul (a' ω x - 1) ξ = 0 := by
        simp only [a', ite_eq_left hω, sub_self]
        exact Matrix.zero_mulVec ξ
      rw [h0, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg hc0 (vecEuclideanNorm_nonneg _)
    · simpa only [a', ite_eq_right hω] using (hgoodN ω hω).1
  have hLp (ω : Ω) (i : Fin d) : MemLp (fun x => e' ω x i) (2 * d : ℕ) (volume.restrict U) := by
    by_cases hω : ω ∈ N
    · simp only [e', ite_eq_left hω, Pi.zero_apply]
      exact MemLp.zero
    · simp only [e', ite_eq_right hω]
      refine ((hgoodN ω hω).2.1 i).ae_eq ?_
      filter_upwards [(hgoodN ω hω).2.2] with x hx
      rw [hx]
  have hmeas (ω : Ω) : AEStronglyMeasurable (a' ω) (volume.restrict U) := by
    have hm : Measurable fun x : Vec d => fun i j : Fin d => a' ω x i j :=
      Measurable.of_eval fun i => Measurable.of_eval fun j =>
        ((ha'.eval_matrix (i := i) (j := j)).comp measurable_prodMk_left)
    have ho : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Mat d) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact ho.comp_aestronglyMeasurable hm.aestronglyMeasurable
  have hex (ω : Ω) : ∃ u, IsUnitAdjointSolution U (a' ω) (e' ω) u :=
    (localFactor_uniquelySolvable hd hU hUb hc (hmeas ω) (hnear ω) (hLp ω)).1
  choose u hu using hex
  have hcB (ω : Ω) := localFactor_isBoundedCoercive hc (hmeas ω) (hnear ω)
  have heB (ω : Ω) : MemDriftLpOn U (e' ω) := memDriftLpOn_of_components (hLp ω)
  have hsep (ω : Ω) := localFactor_adjointSol_of_isUnit hd hU hUb (hcB ω) (heB ω) (hu ω)
  let φ : Vec d → ℕ → Vec d → ℝ := fun x n =>
    (Metric.closedBall x (1 / ((n : ℝ) + 1))).indicator (fun _ => (1 : ℝ))
  have hobs (x : Vec d) (n : ℕ) : Measurable fun ω => ∫ y in U, φ x n y * (u ω) y := by
    refine (SolutionOperators.measurable_adjointSol_observations hd hU hUb ha' he'
      (κ := fun _ => 1 / 2) (M := fun _ => max 2 0) (fun _ => by norm_num) hcB heB u
      (fun ω => (hsep ω).1) (fun ω => (hsep ω).2) (φ := φ x n)
      (measurable_const.indicator measurableSet_closedBall) ⟨1, fun y _ => ?_⟩).1
    refine (norm_indicator_le_norm_self (fun _ => (1 : ℝ)) y).trans ?_
    rw [norm_one]
  refine ⟨fun ω x => limsup (fun n => (∫ y in U, φ x n y * (u ω) y) / ∫ y in U, φ x n y) atTop,
    fun x => Measurable.limsup fun n => (hobs x n).div_const _, ?_⟩
  have hnotN : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp hN0
  filter_upwards [hnotN] with ω hω v hv hvc x hx
  have ha_eq : a' ω = a ω := funext fun y => ite_eq_right hω
  have he_eq : e' ω =ᵐ[volume.restrict U] b ω := by
    filter_upwards [(hgoodN ω hω).2.2] with y hy
    rw [hy]
    exact ite_eq_right hω
  have hv' : IsUnitAdjointSolution U (a' ω) (e' ω) v := by
    refine ⟨hv.1, fun ψ => ?_⟩
    have hflux : (fun y => vecDot (matVecMul (a' ω y).transpose (v.grad y) + v.toFun y • e' ω y)
          (ψ.grad y)) =ᵐ[volume.restrict U]
        fun y => vecDot (matVecMul (a ω y).transpose (v.grad y) + v.toFun y • b ω y)
          (ψ.grad y) := by
      filter_upwards [he_eq] with y hy
      rw [ha_eq, hy]
    exact ⟨(hv.2 ψ).1.congr hflux.symm, (integral_congr_ae hflux).trans (hv.2 ψ).2⟩
  have huv := (localFactor_uniquelySolvable hd hU hUb hc (hmeas ω) (hnear ω) (hLp ω)).2
    (u ω) v (hu ω) hv'
  exact (tendsto_average_of_ae_eq hU hvc huv hx).limsup_eq

end IsotropicDrift.LocalFactor
