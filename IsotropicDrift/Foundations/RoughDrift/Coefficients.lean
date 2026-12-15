/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Exponents
public import PDEFoundation.Sobolev.H1.MeanEnergyOperator
public import PDEFoundation.PDE.WeakDivergenceForm

/-!
# Coefficient and drift hypotheses

Internal packaging of the hypotheses of Lemma `l.rough`(i): a measurable diffusion matrix with
a Euclidean operator bound `M` and coercivity constant `κ`, and a drift in `L^{2d}`, together
with the resulting integrability of the drift pairing.
-/

public section

open PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.RoughDrift

variable {d : ℕ} {U : Set (Vec d)} {c : Vec d → Mat d} {b G : Vec d → Vec d} {κ M : ℝ}

/-- A measurable coefficient field with Euclidean operator bound `M ≥ 0` and coercivity `κ`
almost everywhere on `U`. -/
structure IsBoundedCoercive (c : Vec d → Mat d) (U : Set (Vec d)) (κ M : ℝ) : Prop where
  meas : ∀ i j, AEStronglyMeasurable (fun x => c x i j) (volumeOn U)
  bound_nonneg : 0 ≤ M
  bound : ∀ᵐ x ∂volumeOn U, ∀ ξ : Vec d,
    vecEuclideanNorm (matVecMul (c x) ξ) ≤ M * vecEuclideanNorm ξ
  coercive : ∀ᵐ x ∂volumeOn U, ∀ ξ : Vec d,
    κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (c x) ξ)

/-- The hypotheses in the form of the public statements give `IsBoundedCoercive`. -/
theorem isBoundedCoercive_of (hc : AEStronglyMeasurable c (volume.restrict U))
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (c x) ξ) ≤ M * vecEuclideanNorm ξ)
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (c x) ξ)) :
    IsBoundedCoercive c U κ (max M 0) where
  meas i j := (continuous_id.matrix_elem i j).comp_aestronglyMeasurable hc
  bound_nonneg := le_max_right _ _
  bound := hM.mono fun _ hx ξ => (hx ξ).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _))
  coercive := hell

/-- The drift is measurable and its Euclidean magnitude belongs to `L^{2d}(U)`. -/
@[expose] def MemDriftLpOn (U : Set (Vec d)) (b : Vec d → Vec d) : Prop :=
  AEStronglyMeasurable b (volumeOn U) ∧
    MemLp (fun x => vecEuclideanNorm (b x)) (driftExponent d) (volumeOn U)

/-- Componentwise `L^{2d}` membership gives `MemDriftLpOn`. -/
theorem memDriftLpOn_of_components
    (he : ∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U)) :
    MemDriftLpOn U b := by
  have hexp : ((2 * d : ℕ) : ℝ≥0∞) = driftExponent d := by
    rw [driftExponent, ← ENNReal.ofReal_natCast]
    push_cast
    ring_nf
  have hvec : MemLp b (driftExponent d) (volumeOn U) :=
    memLp_pi_iff.mpr fun i => hexp ▸ he i
  refine ⟨hvec.aestronglyMeasurable, ?_⟩
  have hsum : MemLp (fun x => ∑ i, ‖b x i‖) (driftExponent d) (volumeOn U) :=
    memLp_finsetSum _ fun i _ => (hexp ▸ he i : MemLp (fun x => b x i) _ _).norm
  have hcont : Continuous (fun v : Vec d => vecEuclideanNorm v) := by
    unfold vecEuclideanNorm vecNormSq vecDot
    fun_prop
  refine hsum.mono (hcont.comp_aestronglyMeasurable hvec.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  have h0 : 0 ≤ ∑ i, ‖b x i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : vecNormSq (b x) ≤ (∑ i, ‖b x i‖) ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => ‖b x i‖) fun _ _ => norm_nonneg _
    simp only [Real.norm_eq_abs, sq_abs] at h
    simpa only [vecNormSq, vecDot, ← pow_two, Real.norm_eq_abs] using h
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq h0)

/-- The flux of an energy gradient belongs to vector `L²`, also for nonsymmetric diffusion. -/
theorem IsBoundedCoercive.memVectorL2On_matVecMul (hc : IsBoundedCoercive c U κ M)
    (hG : MemVectorL2On U G) : MemVectorL2On U (fun x => matVecMul (c x) (G x)) :=
  memVectorL2On_matVecMul_of_ae_operator_bound hG hc.meas hc.bound_nonneg hc.bound

/-- The product of a Euclidean `L^{2d}` drift and a Euclidean `L²` field belongs
to `L^{2d/(d+1)}`, with the Hölder constant one. -/
theorem memLp_vecDot_drift_and_eLpNorm_le (hd : 3 ≤ d)
    (hb : MemDriftLpOn U b) (hG : MemVectorL2On U G) :
    MemLp (fun x => vecDot (b x) (G x)) (productExponent d) (volumeOn U) ∧
      eLpNorm (fun x => vecDot (b x) (G x)) (productExponent d) (volumeOn U) ≤
        euclideanFieldELpNormOn U (driftExponent d) b *
          euclideanFieldELpNormOn U 2 G := by
  classical
  have := holderTriple_drift_two hd
  have hmag := hG.memLp_vecEuclideanNorm
  have hprod := hb.2.fun_mul (r := productExponent d) hmag
  have hmeas : AEStronglyMeasurable (fun x => vecDot (b x) (G x)) (volumeOn U) := by
    unfold vecDot
    have heq : (fun x => ∑ i : Fin d, b x i * G x i) =
        ∑ i : Fin d, (fun x => b x i * G x i) := by
      funext x
      rw [Finset.sum_apply]
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      ((continuous_apply i).comp_aestronglyMeasurable hb.1).mul (hG i).aestronglyMeasurable
  have hle : ∀ x, ‖vecDot (b x) (G x)‖ ≤
      ‖vecEuclideanNorm (b x) * vecEuclideanNorm (G x)‖ := by
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _))]
    exact abs_vecDot_le_vecEuclideanNorm_mul _ _
  refine ⟨hprod.of_le hmeas (Filter.Eventually.of_forall hle), ?_⟩
  apply (eLpNorm_mono hmeas hle).trans
  simpa only [ENNReal.coe_one, one_mul, euclideanFieldELpNormOn, eLpNormOn, volumeOn] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm
    (p := driftExponent d) (q := 2) (r := productExponent d) (· * ·) 1
    continuous_mul hb.2.aestronglyMeasurable hmag.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [nnnorm_mul, one_mul])

/-- The zero-trace Sobolev embedding gives membership in the subcritical drift test space. -/
theorem memLp_h10_testExponent (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (φ : H10Function U) :
    MemLp φ.toH1Function.toFun (testExponent d) (volumeOn U) := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUB.measure_lt_top.ne
  have hφ : MemLp φ.toH1Function.toFun (sobolevTwoStar d) (volumeOn U) :=
    memLp_iff.mpr ((Rellich.eLpNorm_twoStar_le_graph_norm hd hU φ).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top))
  exact hφ.mono_exponent (testExponent_lt_twoStar hd).le

/-- For an arbitrary energy gradient and an admissible test value, the drift term is integrable. -/
theorem integrableOn_drift_mul (hd : 3 ≤ d) (hb : MemDriftLpOn U b) (hG : MemVectorL2On U G)
    {v : Vec d → ℝ} (hv : MemLp v (testExponent d) (volumeOn U)) :
    IntegrableOn (fun x => vecDot (b x) (G x) * v x) U := by
  have : ENNReal.HolderConjugate (testExponent d) (productExponent d) :=
    ENNReal.HolderConjugate.conjExponent (fact_testExponent hd).out
  exact (memLp_vecDot_drift_and_eLpNorm_le hd hb hG).1.integrable_mul hv

end IsotropicDrift.Foundations.RoughDrift
