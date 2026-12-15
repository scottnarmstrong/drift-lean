/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SolutionOperators.Comparison
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Foundations.RoughDrift.Uniqueness
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.H1.Mean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Positivity of the unit-trace adjoint solution

The primal capped test bounds the drift integral, and testing the two equations against each
other gives the nonnegative pairing with every nonnegative source (Section 13).
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift

variable {d : ℕ} {U : Set (Vec d)} {c : Vec d → Mat d} {e : Vec d → Vec d} {κ M : ℝ}

/-- The capped primal test controls the drift term with the integral of the source. -/
theorem integral_drift_le_integral_source (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (he : MemDriftLpOn U e)
    {f : Vec d → ℝ} (hf : MemL2On U f) (hf₀ : ∀ᵐ x ∂volumeOn U, 0 ≤ f x)
    (w : H10Function U) (hw : IsWeakSol U c e f 0 w.toH1Function) :
    (∫ x in U, vecDot (e x) (w.grad x)) ≤ ∫ x in U, f x := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  let hfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hw₀ := ae_nonneg_of_weakSol hd hU hUb hκ hc he hf hf₀ w hw
  let D : Vec d → ℝ := fun x => vecDot (e x) (w.grad x)
  have hD : Integrable D (volumeOn U) := by
    have h := integrableOn_drift_mul hd he w.gradMemL2
      (memLp_const (1 : ℝ) (p := testExponent d) (μ := volumeOn U))
    change IntegrableOn D U
    simpa only [D, mul_one] using h
  have htest (t : ℝ) (ht : 0 < t) :
      (∫ x in U, D x * (min (w.toFun x) t / t)) ≤ ∫ x in U, f x := by
    let v := minH10 hU hfin w ht.le
    have hv : ∀ x, v.toFun x = min (w.toFun x) t :=
      congrFun (minH10_toFun hU hfin w ht.le)
    have hflux : 0 ≤ ∫ x in U, vecDot (matVecMul (c x) (w.grad x)) (v.grad x) := by
      apply integral_nonneg_of_ae
      filter_upwards [hc.coercive] with x hx
      have H := congrFun (minH10_grad hU hfin w ht.le) x
      change v.grad x = {y | w.toFun y ≤ t}.indicator w.grad x at H
      rw [H]
      by_cases h : w.toFun x ≤ t
      · rw [indicator_of_mem (show x ∈ {y | w.toFun y ≤ t} from h), vecDot_comm]
        exact (mul_nonneg hκ.le (vecNormSq_nonneg _)).trans (hx _)
      · rw [indicator_of_notMem (show x ∉ {y | w.toFun y ≤ t} from h)]
        simp [vecDot]
    have hsource : (∫ x in U, f x * v.toFun x) ≤ t * ∫ x in U, f x := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hf.integrable_mul v.toH1Function.memL2)
        ((hf.integrable (by norm_num)).const_mul t) ?_
      filter_upwards [hf₀] with x hx
      rw [mul_comm t, hv]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hx
    have h := (hw v).2.2
    have h0 : ∀ z : Vec d, vecDot 0 z = 0 := fun z => by simp [vecDot]
    simp only [Pi.zero_apply, h0, integral_zero, add_zero] at h
    have hdrift : (∫ x in U, D x * v.toFun x) ≤ t * ∫ x in U, f x := by
      change (∫ x in U, vecDot (e x) (w.grad x) * v.toFun x) ≤ _
      linarith only [h, hsource, hflux]
    simp_rw [← hv, ← mul_div_assoc]
    rw [integral_div]
    exact (div_le_iff₀ ht).2 (hdrift.trans_eq (mul_comm _ _))
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  let cap : ℕ → Vec d → ℝ := fun n x => min (w.toFun x) (t n) / t n
  have hlim : Tendsto (fun n => ∫ x in U, D x * cap n x) atTop
      (𝓝 (∫ x in U, D x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖D x‖) (fun n => ?_)
      hD.norm (fun n => ?_) ?_
    · exact hD.aestronglyMeasurable.mul
        ((w.toH1Function.memL2.aemeasurable.min aemeasurable_const).div_const _ |>.aestronglyMeasurable)
    · filter_upwards [hw₀] with x hx
      have hcap : 0 ≤ cap n x := div_nonneg (le_min hx (ht n).le) (ht n).le
      have hcap' : cap n x ≤ 1 := (div_le_one (ht n)).2 (min_le_right _ _)
      rw [norm_mul, Real.norm_of_nonneg hcap]
      exact mul_le_of_le_one_right (norm_nonneg _) hcap'
    · filter_upwards [hw₀, grad_ae_zero_on_level_set hU hfin w.toH1Function 0] with x hx hg
      rcases hx.eq_or_lt with hx | hx
      · have hz : D x = 0 := by simp [D, hg hx.symm, vecDot]
        simp only [hz, zero_mul, tendsto_const_nhds]
      · apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hx)]
          with n hn
        have hl : t n ≤ w.toFun x := le_of_lt hn
        simp only [cap, min_eq_right hl, div_self (ht n).ne', mul_one]
  exact le_of_tendsto' hlim fun n => htest (t n) (ht n)

private theorem flux_transpose (A : Mat d) (p q : Vec d) :
    vecDot (matVecMul A.transpose p) q = vecDot (matVecMul A q) p := by
  rw [vecDot_comm _ q, vecDot_comm _ p]
  exact Matrix.dotProduct_transpose_mulVec A q p

/-- The adjoint pairing equals the total primal source minus the drift integral.
For a nonnegative source this pairing is nonnegative. -/
theorem adjoint_source_duality (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (he : MemDriftLpOn U e)
    {v : H1Function U} (hv : IsWeakAdjointSol c e U v)
    (htrace : ∃ z : H10Function U,
      (∀ᵐ x ∂volumeOn U, v.toFun x - 1 = z.toFun x) ∧
        ∀ᵐ x ∂volumeOn U, v.grad x = z.grad x)
    {f : Vec d → ℝ} (hf : MemL2On U f) (hf₀ : ∀ᵐ x ∂volumeOn U, 0 ≤ f x)
    (w : H10Function U) (hw : IsWeakSol U c e f 0 w.toH1Function) :
    (∫ x in U, v.toFun x * f x) =
      (∫ x in U, f x) - (∫ x in U, vecDot (e x) (w.grad x)) ∧
    0 ≤ ∫ x in U, v.toFun x * f x := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨z, hz, hzg⟩ := htrace
  have hz' : ∀ᵐ x ∂volumeOn U, z.toFun x = v.toFun x - 1 := hz.mono fun _ hx => hx.symm
  have h := (hw z).2.2
  have h0 : ∀ q : Vec d, vecDot 0 q = 0 := fun q => by simp [vecDot]
  simp only [Pi.zero_apply, h0, integral_zero, add_zero] at h
  have hp : (∫ x in U, vecDot (matVecMul (c x) (w.grad x)) (z.grad x)) =
      ∫ x in U, vecDot (matVecMul (c x).transpose (v.grad x)) (w.grad x) := by
    apply integral_congr_ae
    filter_upwards [hzg] with x hx
    rw [← hx, flux_transpose]
  have hD : IntegrableOn (fun x => vecDot (e x) (w.grad x)) U := by
    have h' := integrableOn_drift_mul hd he w.gradMemL2
      (memLp_const (1 : ℝ) (p := testExponent d) (μ := volumeOn U))
    simpa only [mul_one] using h'
  have hdz : (∫ x in U, vecDot (e x) (w.grad x) * z.toFun x) =
      (∫ x in U, vecDot (e x) (w.grad x) * v.toFun x) -
        ∫ x in U, vecDot (e x) (w.grad x) := by
    rw [← integral_sub (hv w).2.1 hD]
    apply integral_congr_ae
    filter_upwards [hz'] with x hx
    rw [hx, mul_sub, mul_one]
  have hfz : (∫ x in U, f x * z.toFun x) =
      (∫ x in U, v.toFun x * f x) - ∫ x in U, f x := by
    have hi : IntegrableOn (fun x => v.toFun x * f x) U := v.memL2.integrable_mul hf
    rw [← integral_sub hi (hf.integrable (by norm_num))]
    apply integral_congr_ae
    filter_upwards [hz'] with x hx
    rw [hx, mul_sub, mul_one, mul_comm (f x)]
  rw [hp, hdz, hfz] at h
  have hEq : (∫ x in U, v.toFun x * f x) =
      (∫ x in U, f x) - (∫ x in U, vecDot (e x) (w.grad x)) := by
    linarith only [h, (hv w).2.2]
  exact ⟨hEq, hEq.symm ▸ sub_nonneg.mpr
    (integral_drift_le_integral_source hd hU hUb hκ hc he hf hf₀ w hw)⟩

private theorem exists_weakSol_h10 (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (he : MemDriftLpOn U e)
    {f : Vec d → ℝ} (hf : MemL2On U f) :
    ∃ w : H10Function U, IsWeakSol U c e f 0 w.toH1Function := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨u, ⟨w, -, hgrad⟩, hu⟩ := exists_physical_affine hd hU hUb hκ hc he
    (H1Function.const 0) (sourceIntoDual hU (hf.toLp f))
  have hgrad' : u.grad =ᵐ[volumeOn U] w.grad := by
    filter_upwards [hgrad] with x hx
    change u.grad x - 0 = w.grad x at hx
    rwa [sub_zero] at hx
  refine ⟨w, fun φ => ⟨integrableOn_flux hc w.toH1Function φ,
    integrableOn_drift_test hd hU hUb he w.toH1Function φ, ?_⟩⟩
  have h := congrArg (fun L : _ →L[ℝ] ℝ => L (toH10HilbertGraph hU φ)) hu
  rw [physicalIntoDual_apply, sourceIntoDual_apply] at h
  have hdiff : (∫ x in U, vecDot (matVecMul (c x) (w.grad x)) (φ.grad x)) =
      ∫ x in U, vecDot (matVecMul (c x) (u.grad x)) (φ.grad x) := by
    apply integral_congr_ae
    filter_upwards [hgrad'] with x hx
    rw [hx]
  have hdrift : (∫ x in U, vecDot (e x) (w.grad x) * φ.toFun x) =
      ∫ x in U, vecDot (e x) (u.grad x) * φ.toFun x := by
    apply integral_congr_ae
    filter_upwards [hgrad'] with x hx
    rw [hx]
  have h0 : ∀ q : Vec d, vecDot 0 q = 0 := fun q => by simp [vecDot]
  simpa only [hdiff, hdrift, Pi.zero_apply, h0, integral_zero, add_zero] using h

/-- The unit-trace adjoint solution is nonnegative almost everywhere. -/
theorem ae_nonneg_of_adjointSol (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (he : MemDriftLpOn U e)
    {v : H1Function U} (hv : IsWeakAdjointSol c e U v)
    (htrace : ∃ z : H10Function U,
      (∀ᵐ x ∂volumeOn U, v.toFun x - 1 = z.toFun x) ∧
        ∀ᵐ x ∂volumeOn U, v.grad x = z.grad x) :
    ∀ᵐ x ∂volumeOn U, 0 ≤ v.toFun x := by
  let f : Vec d → ℝ := fun x => max (-v.toFun x) 0
  have hf : MemL2On U f := by
    refine v.memL2.mono ((v.memL2.aemeasurable.neg.max aemeasurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    change ‖max (-v.toFun x) 0‖ ≤ ‖v.toFun x‖
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le ((neg_le_abs _)) (abs_nonneg _)
  have hf₀ : ∀ᵐ x ∂volumeOn U, 0 ≤ f x := Eventually.of_forall fun _ => le_max_right _ _
  obtain ⟨w, hw⟩ := exists_weakSol_h10 hd hU hUb hκ hc he hf
  have hp := (adjoint_source_duality hd hU hUb hκ hc he hv htrace hf hf₀ w hw).2
  have hpoint (x : Vec d) : v.toFun x * f x = -(f x * f x) := by
    dsimp only [f]
    rcases le_total (v.toFun x) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero, mul_zero, neg_zero]
  simp only [hpoint, integral_neg, neg_nonneg] at hp
  have hs : 0 ≤ᵐ[volumeOn U] (fun x => f x * f x) :=
    Eventually.of_forall fun x => mul_self_nonneg (f x)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hs (hf.integrable_mul hf)).1
    (le_antisymm hp (integral_nonneg_of_ae hs))
  filter_upwards [hz] with x hx
  change f x * f x = 0 at hx
  have hfx : f x = 0 := (mul_eq_zero.mp hx).elim id id
  exact neg_nonpos.mp (hfx ▸ le_max_left (-v.toFun x) 0)

/-- The single-flux formulation in `existsUnique_adjointSol` agrees with the separated
form used in the duality argument, for unit-trace solutions. -/
theorem isWeakAdjointSol_of_unitTrace_flux (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hc : IsBoundedCoercive c U κ M)
    (he : MemDriftLpOn U e) {v : H1Function U}
    (htrace : ∃ z : H10Function U, (∀ᵐ x ∂volumeOn U, v.toFun x - 1 = z.toFun x) ∧
      ∀ᵐ x ∂volumeOn U, v.grad x = z.grad x)
    (hflux : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (c x).transpose (v.grad x) + v.toFun x • e x)
        (φ.grad x) = 0) :
    IsWeakAdjointSol c e U v := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨z, hz, -⟩ := htrace
  have htest : MemLp v.toFun (testExponent d) (volumeOn U) := by
    refine ((memLp_const (1 : ℝ)).add (memLp_h10_testExponent hd hU hUb z)).ae_eq ?_
    filter_upwards [hz] with x hx
    change 1 + z.toFun x = v.toFun x
    rw [← hx]
    ring
  intro φ
  have h₁ := integrableOn_vecDot_of_memVectorL2On
    (memVectorL2On_matVecMul_transpose hc v.gradMemL2) φ.gradMemL2
  have h₂ := integrableOn_drift_mul hd he φ.gradMemL2 htest
  refine ⟨h₁, h₂, ?_⟩
  rw [← integral_add h₁ h₂, ← hflux φ]
  congr 1
  funext x
  simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end IsotropicDrift.Foundations.SolutionOperators
