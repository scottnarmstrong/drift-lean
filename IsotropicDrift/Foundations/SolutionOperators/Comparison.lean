/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.RoughDrift.LevelSets
import PDEFoundation.Sobolev.Ch4.H10Truncation
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# Nonnegative scalar sources

The test `(-w-k)₊` in Section 13 of the paper. The truncation estimates and
level-set argument are adapted from `Foundations.RoughDrift.Comparison`.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)} {c : Vec d → Mat d} {b : Vec d → Vec d}
  {κ Λ : ℝ}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem energy_le_flux_truncate (hU : IsOpen U) (hfin : volume U ≠ ∞)
    (ha : IsBoundedCoercive c U κ Λ)
    (u : H1Function U) {t : ℝ} (φ : H10Function U)
    (hφ : φ.toH1Function = positivePartOpen hU u t (memL2On_positivePart_of_finite u hfin t)) :
    κ * ‖φ.toH1Function.gradMemL2.toHilbertVectorLp‖ ^ 2 ≤
      ∫ x in U, vecDot (matVecMul (c x) (u.grad x)) (φ.toH1Function.grad x) := by
  rw [← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp φ.toH1Function.gradMemL2,
    ← integral_const_mul]
  refine integral_mono_ae
    ((integrableOn_vecNormSq_of_memVectorL2On φ.toH1Function.gradMemL2).const_mul κ)
    (integrableOn_vecDot_of_memVectorL2On (ha.memVectorL2On_matVecMul u.gradMemL2)
      φ.toH1Function.gradMemL2) ?_
  filter_upwards [ha.coercive] with x hx
  rw [hφ]
  change κ * vecNormSq (posPartGrad u t x) ≤
    vecDot (matVecMul (c x) (u.grad x)) (posPartGrad u t x)
  by_cases ht : t < u x
  · rw [posPartGrad, Set.indicator_of_mem (show x ∈ {y | t < u.toFun y} from ht), vecDot_comm]
    exact hx _
  · rw [posPartGrad, Set.indicator_of_notMem (show x ∉ {y | t < u.toFun y} from ht)]
    simp [vecNormSq, vecDot]

private theorem abs_drift_truncate_le (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hb : MemDriftLpOn U b)
    (u : H1Function U) {t : ℝ} (φ : H10Function U)
    (hφ : φ.toH1Function = positivePartOpen hU u t (memL2On_positivePart_of_finite u hUB.measure_lt_top.ne t))
    {S : Set (Vec d)} (hS : MeasurableSet S) (hSub : {x | t < u x ∧ u.grad x ≠ 0} ⊆ S) :
    |∫ x in U, vecDot (b x) (u.grad x) * φ.toH1Function x| ≤
      (euclideanFieldELpNormOn U (driftExponent d) b *
        (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) *
        (volumeOn U) S ^
          (1 / (testExponent d).toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal)).toReal *
        ‖φ.toH1Function.gradMemL2.toHilbertVectorLp‖ ^ 2 := by
  let v := S.indicator φ.toH1Function.toFun
  have hv := (memLp_h10_testExponent hd hU hUB φ).indicator hS
  have hgrad := memLp_vecDot_drift_and_eLpNorm_le hd hb φ.toH1Function.gradMemL2
  have he : (fun x => vecDot (b x) (u.grad x) * φ.toH1Function x) =
      fun x => vecDot (b x) (φ.toH1Function.grad x) * v x := by
    funext x
    by_cases ht : t < u x
    · have heq : φ.toH1Function.grad x = u.grad x := by
        rw [hφ]
        exact Set.indicator_of_mem (show x ∈ {y | t < u.toFun y} from ht) u.grad
      rw [heq]
      by_cases hx : u.grad x = 0
      · simp [hx, vecDot]
      · change _ = vecDot (b x) (u.grad x) * S.indicator φ.toH1Function.toFun x
        rw [Set.indicator_of_mem (hSub ⟨ht, hx⟩)]
    · have Hz : φ.toH1Function x = 0 := by
        rw [hφ]
        exact max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))
      have Hg : φ.toH1Function.grad x = 0 := by
        rw [hφ]
        exact Set.indicator_of_notMem (show x ∉ {y | t < u.toFun y} from ht) u.grad
      simp [Hz, Hg, vecDot]
  rw [he]
  have : ENNReal.HolderConjugate (testExponent d) (productExponent d) :=
    ENNReal.HolderConjugate.conjExponent (fact_testExponent hd).out
  refine (abs_integral_mul_le hgrad.1 hv).trans ?_
  have h1 : (eLpNorm (fun x => vecDot (b x) (φ.toH1Function.grad x))
      (productExponent d) (volumeOn U)).toReal ≤
      (euclideanFieldELpNormOn U (driftExponent d) b *
        euclideanFieldELpNormOn U 2 φ.toH1Function.grad).toReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hb.2.eLpNorm_ne_top
      φ.toH1Function.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_ne_top) hgrad.2
  have hr := subcritical_volume_exponent_pos
    (zero_lt_one.trans_le (fact_testExponent hd).out) (testExponent_lt_twoStar hd)
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUB.measure_lt_top.ne
  have h2 : (eLpNorm v (testExponent d) (volumeOn U)).toReal ≤
      ((zeroBoundarySobolevConstantTwo d : ℝ≥0∞) *
        euclideanFieldELpNormOn U 2 φ.toH1Function.grad *
          (volumeOn U) S ^
            (1 / (testExponent d).toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal)).toReal :=
    ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      φ.toH1Function.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg hr.le (measure_lt_top (volumeOn U) S).ne).ne)
    (eLpNorm_indicator_h10_le hd (testExponent_lt_twoStar hd).le φ hS)
  refine (mul_le_mul h1 h2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans_eq ?_
  simp only [ENNReal.toReal_mul, euclideanFieldELpNormOn_two_eq_enorm φ.toH1Function.gradMemL2,
    toReal_enorm]
  ring

private theorem ae_le_zero_of_subsolution (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hκ : 0 < κ)
    (ha : IsBoundedCoercive c U κ Λ) (hb : MemDriftLpOn U b)
    (v : H10Function U)
    (hsub : ∀ φ : H10Function U, (∀ᵐ x ∂volumeOn U, 0 ≤ φ.toH1Function x) →
      (∫ x in U, vecDot (matVecMul (c x) (v.toH1Function.grad x)) (φ.grad x)) +
        (∫ x in U, vecDot (b x) (v.toH1Function.grad x) * φ.toH1Function x) ≤ 0) :
    ∀ᵐ x ∂volumeOn U, v.toH1Function x ≤ 0 := by
  let u := v.toH1Function
  let M : ℝ := 0
  let hfin : volume U ≠ ∞ := hUB.measure_lt_top.ne
  let μ := volumeOn U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  let E := {x | u.grad x ≠ 0}
  have hE : NullMeasurableSet E μ := by
    have hg : AEMeasurable u.grad μ :=
      aemeasurable_pi_iff.2 fun i => (u.gradMemL2 i).aemeasurable
    exact (nullMeasurableSet_eq_fun hg aemeasurable_const).compl
  let r := 1 / (testExponent d).toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal
  have hr : 0 < r := subcritical_volume_exponent_pos
    (zero_lt_one.trans_le (fact_testExponent hd).out) (testExponent_lt_twoStar hd)
  let B := euclideanFieldELpNormOn U (driftExponent d) b * (zeroBoundarySobolevConstantTwo d : ℝ≥0∞)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top hb.2.eLpNorm_ne_top ENNReal.coe_ne_top
  have hlim := ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hB hr
  obtain ⟨ε, hε, hsmall⟩ := ENNReal.nhds_zero_basis.mem_iff.mp
    (hlim (gt_mem_nhds (ENNReal.ofReal_pos.mpr hκ)))
  have htzero (t : ℝ) (ht : M ≤ t) (hs : μ {x | t < u x ∧ x ∈ E} < ε) :
      ∀ᵐ x ∂μ, u x ≤ t := by
    let S := toMeasurable μ {x | t < u x ∧ x ∈ E}
    have hvol : μ S = μ {x | t < u x ∧ x ∈ E} := measure_toMeasurable _
    let φ := ofMemH10 hU (positivePartOpen hU u t (memL2On_positivePart_of_finite u hfin t))
      (memH10_positivePart hU hfin v ht)
    have hφ : φ.toH1Function =
        positivePartOpen hU u t (memL2On_positivePart_of_finite u hfin t) := rfl
    have hnon : ∀ᵐ x ∂μ, 0 ≤ φ.toH1Function x := Eventually.of_forall fun _ => le_max_right _ _
    have htest := hsub φ hnon
    have hflux := energy_le_flux_truncate hU hfin ha u φ hφ
    have hDrift := abs_drift_truncate_le hd hU hUB hb u φ hφ (S := S)
      (measurableSet_toMeasurable μ _) (subset_toMeasurable μ _)
    have hs' : B * μ S ^ r < ENNReal.ofReal κ := hsmall (show μ S < ε by rwa [hvol])
    have hstrict := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hs'
    rw [ENNReal.toReal_ofReal hκ.le] at hstrict
    let g := ‖φ.toH1Function.gradMemL2.toHilbertVectorLp‖
    have hg : g = 0 := by
      by_contra hne
      have hgpos : 0 < g := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (show g ≠ 0 from hne))
      have hle : κ * g ^ 2 ≤ (B * μ S ^ r).toReal * g ^ 2 := by
        refine hflux.trans (le_trans ?_ hDrift)
        linarith only [htest,
          neg_le_abs (∫ x in U, vecDot (b x) (u.grad x) * φ.toH1Function x)]
      exact (not_le_of_gt (mul_lt_mul_of_pos_right hstrict (sq_pos_of_pos hgpos))) hle
    filter_upwards [ae_eq_zero_of_grad_norm_zero hd φ hg] with x hx
    have hx' : max (u x - t) 0 = 0 := hx
    linarith [le_max_left (u x - t) 0]
  by_cases hpos : 0 < μ {x | M < u x ∧ x ∈ E}
  · obtain ⟨t, ht, hp, hs⟩ := exists_small_pos_superlevel u.memL2.aemeasurable hE
      (fun c => (grad_ae_zero_on_level_set hU hfin u c).mono
        fun x hx hc hne => hne (hx hc)) hpos hε
    have hz : ∀ᵐ x ∂μ, x ∉ {x | t < u x ∧ x ∈ E} :=
      (htzero t ht hs).mono fun _ hx h => (not_lt_of_ge hx) h.1
    have hz' : μ {x | t < u x ∧ x ∈ E} = 0 := by
      simpa only [ae_iff, Classical.not_not, Set.ofPred_mem_eq] using hz
    exact (hp.ne' hz').elim
  · exact htzero M le_rfl ((nonpos_iff_eq_zero.mp (not_lt.mp hpos)) ▸ hε)

/-- A zero-trace weak solution with nonnegative scalar source is nonnegative almost everywhere. -/
theorem ae_nonneg_of_weakSol (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (hκ : 0 < κ)
    (ha : IsBoundedCoercive c U κ Λ) (hb : MemDriftLpOn U b)
    {f : Vec d → ℝ} (hf : MemL2On U f) (hf₀ : ∀ᵐ x ∂volumeOn U, 0 ≤ f x)
    (w : H10Function U) (hw : IsWeakSol U c b f 0 w.toH1Function) :
    ∀ᵐ x ∂volumeOn U, 0 ≤ w.toH1Function x := by
  let z := h10Sub (h10Sub w w) w
  have hz : ∀ x, z.toH1Function x = -w.toH1Function x := by
    intro x
    change w.toH1Function x - w.toH1Function x - w.toH1Function x = _
    rw [sub_self, zero_sub]
  have hzg : ∀ x, z.toH1Function.grad x = -w.toH1Function.grad x := by
    intro x
    change w.toH1Function.grad x - w.toH1Function.grad x - w.toH1Function.grad x = _
    rw [sub_self, zero_sub]
  have hdiff (φ : H10Function U) (x : Vec d) :
      vecDot (matVecMul (c x) (z.toH1Function.grad x)) (φ.grad x) =
        -vecDot (matVecMul (c x) (w.toH1Function.grad x)) (φ.grad x) := by
    rw [hzg]
    change vecDot ((c x).mulVec (-w.toH1Function.grad x)) _ = _
    rw [Matrix.mulVec_neg]
    simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, matVecMul, Matrix.mulVec, dotProduct]
  have hdrift (φ : H10Function U) (x : Vec d) :
      vecDot (b x) (z.toH1Function.grad x) * φ.toH1Function x =
        -(vecDot (b x) (w.toH1Function.grad x) * φ.toH1Function x) := by
    rw [hzg]
    simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_mul]
  refine (ae_le_zero_of_subsolution hd hU hUB hκ ha hb z ?_).mono fun x hx => ?_
  · intro φ hφ
    have h := (hw φ).2.2
    have h0 : ∀ v : Vec d, vecDot (0 : Vec d) v = 0 := fun v => by simp [vecDot]
    simp only [Pi.zero_apply, h0, integral_zero, add_zero] at h
    simp only [hdiff, hdrift, integral_neg, ← neg_add, h, neg_nonpos]
    have hi : IntegrableOn (fun x => f x * φ.toH1Function x) U :=
      hf.integrable_mul φ.toH1Function.memL2
    have hzero : Integrable (fun _ : Vec d => (0 : ℝ)) (volumeOn U) := integrable_zero _ _ _
    have hle := integral_mono_ae hzero hi
      (hf₀.and hφ |>.mono fun _ hx => mul_nonneg hx.1 hx.2)
    rwa [integral_zero] at hle
  · rw [hz] at hx
    exact neg_nonpos.mp hx

end

end IsotropicDrift.Foundations.SolutionOperators
