/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.TrialField
public import IsotropicDrift.Frozen.Defs.RestrictField
public import PDEFoundation.Sobolev.H1.VectorMeanOscillation
import IsotropicDrift.Foundations.ContractionClaim.MeasurableMinimum
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.Measurability
import PDEFoundation.Sobolev.H1.VectorMeanRestriction
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! # Dependence of the weighted mean on local coefficient data

The paper, Section 10. The local coefficient
integrals determine a measurable weighted mean of the minimizing field.
-/

public section

open MeasureTheory Matrix PDE
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

variable {d : ℕ} {U : Set (Vec d)}

private theorem mean_sub_apply (hU : volume U < ⊤) {Y Z : Vec d → Vec d}
    (hY : MemVectorL2On U Y) (hZ : MemVectorL2On U Z) (i : Fin d) :
    vectorIntegralAverage U Y i - vectorIntegralAverage U Z i =
      vectorIntegralAverage U (fun x => Y x - Z x) i := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.ne
  rw [vectorIntegralAverage_apply, vectorIntegralAverage_apply, vectorIntegralAverage_apply]
  simp only [integralAverage, Pi.sub_apply]
  rw [integral_sub ((hY i).integrable (by norm_num)) ((hZ i).integrable (by norm_num)), mul_sub]

variable [IsFiniteMeasure (volume.restrict U)]

private theorem observable_gap {c : Vec d → Mat d} {μ M : ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hvol : 0 < volume U)
    (hc : EllipticOn U c μ M) {A : Mat2 d} (hA : IsCoarseGrained U c A)
    (p q : Vec d) (φ Φ : H10Function U) {g G : Vec d → Vec d}
    (hg : IsSolenoidalZero U g) (hG : IsSolenoidalZero U G)
    (hmin : (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q)) =
      cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x))
    (i : Fin d) :
    let Y := fun x => weightedAdjointGradient (c x) (p + φ.grad x) (q + g x)
    let Z := fun x => weightedAdjointGradient (c x) (p + Φ.grad x) (q + G x)
    |vectorIntegralAverage U Z i - vectorIntegralAverage U Y i| ≤
      Real.sqrt (cgEnergy U c (fun x => p + Φ.grad x) (fun x => q + G x) -
        cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x)) := by
  intro Y Z
  have hY : MemVectorL2On U Y := memVectorL2On_weightedAdjointGradient hc
    (fun i => (memLp_const (p i)).add (φ.gradMemL2 i)) (fun i => (memLp_const (q i)).add (hg.1 i))
  have hZ : MemVectorL2On U Z := memVectorL2On_weightedAdjointGradient hc
    (fun i => (memLp_const (p i)).add (Φ.gradMemL2 i)) (fun i => (memLp_const (q i)).add (hG.1 i))
  have hgap := admissible_weighted_energy_gap hU hUb hc hA p q φ Φ hg hG hmin
  rw [hmin] at hgap
  have heq : (⨍ x in U, vecEuclideanNorm (Z x - Y x) ^ 2) =
      integralAverage U (fun x => vecNormSq (Z x - Y x)) := by
    simp only [setAverage_eq, integralAverage, Measure.real, smul_eq_mul, vecEuclideanNorm_sq]
  change _ = 2 * (⨍ x in U, vecEuclideanNorm (Z x - Y x) ^ 2) at hgap
  rw [heq] at hgap
  have hle := vecEuclideanNorm_vectorIntegralAverage_le_sqrt_integralAverage_vecNormSq
    (g := fun x => Z x - Y x) (fun i => (hZ i).sub (hY i)) hvol hUb.measure_lt_top
  rw [mean_sub_apply hUb.measure_lt_top hZ hY]
  refine (abs_apply_le_vecEuclideanNorm _ _).trans (hle.trans (Real.sqrt_le_sqrt ?_))
  rw [hgap]
  exact le_mul_of_one_le_left
    (integralAverage_nonneg hU.measurableSet fun _ _ => vecNormSq_nonneg _) (by norm_num)

omit [IsFiniteMeasure (volume.restrict U)] in
/-- The weighted mean of a minimizing doubled field on a fixed open bounded
domain is a Borel function of its local coefficient integrals. -/
theorem exists_measurable_weighted_mean (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) (p q : Vec d) :
    ∃ f : (BoundedBorel U → Mat d × (ℕ → Vec d)) → Vec d, Measurable f ∧
      ∀ (c : Vec d → Mat d) {μ M : ℝ}, EllipticOn U c μ M →
      ∀ (b : ℕ → Vec d → Vec d) (φ : H10Function U) (g : Vec d → Vec d),
        IsSolenoidalZero U g →
        IsLeast (cgEnergies U c p q)
          (cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x)) →
        f (restrictField U c b) = vectorIntegralAverage U
          (fun x => weightedAdjointGradient (c x) (p + φ.grad x) (q + g x)) := by
  classical
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  let S := BoundedBorel U → Mat d × (ℕ → Vec d)
  let T := correctionSpace hU
  let C (s : S) (x : Vec d) : Mat d :=
    Matrix.of fun i j => recoverScalar hU.measurableSet (fun E => (s E).1 i j) x
  let V (t : T) (x : Vec d) (i : Fin d ⊕ Fin d) :=
    ((constDoubled (U := U) (Sum.elim p q) + (t : DoubledL2 U)) i : Vec d → ℝ) x
  let F (s : S) (t : T) := ⨍ x in U, (1 / 2 : ℝ) *
    (V t x ⬝ᵥ (blockMatrix (C s x) *ᵥ V t x))
  let G (i : Fin d) (s : S) (t : T) := integralAverage U (fun x =>
    weightedAdjointGradient (C s x) (V t x ∘ Sum.inl) (V t x ∘ Sum.inr) i)
  have hC : Measurable (fun z : S × Vec d => C z.1 z.2) := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    exact (measurable_recoverScalar hU.measurableSet).comp
      ((Measurable.of_eval fun E : BoundedBorel U =>
        (measurable_fst.comp ((measurable_pi_apply E).comp measurable_fst)).eval_matrix
        (i := i) (j := j)).prodMk measurable_snd)
  have hV (t : T) (i : Fin d ⊕ Fin d) : Measurable fun z : S × Vec d => V t z.2 i :=
    (Lp.stronglyMeasurable _).measurable.comp measurable_snd
  have hFm (t : T) : Measurable (fun s => F s t) := by
    have hB := measurable_blockMatrix.comp hC
    have h := Finset.measurable_sum Finset.univ (fun i _ => (hV t i).mul
      (Finset.measurable_sum Finset.univ fun j _ => (hB.eval_matrix (i := i) (j := j)).mul (hV t j)))
    have hm : Measurable (fun z : S × Vec d => (1 / 2 : ℝ) *
        (V t z.2 ⬝ᵥ (blockMatrix (C z.1 z.2) *ᵥ V t z.2))) := by
      exact h.const_mul _
    simpa only [F, setAverage_eq, smul_eq_mul] using
      (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)).measurable.const_mul
        (volume.real U)⁻¹
  have hGm (i : Fin d) (t : T) : Measurable (fun s => G i s t) := by
    have hP := measurable_pi_iff.mpr fun j => hV t (Sum.inl j)
    have hQ := measurable_pi_iff.mpr fun j => hV t (Sum.inr j)
    have hm := (measurable_pi_apply i).comp (measurable_weightedAdjointGradient hC hP hQ)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)).measurable.const_mul _
  choose f hf heval using fun i =>
    exists_measurable_observable_of_energy_gap F (G i) hFm (hGm i)
  refine ⟨fun s i => f i s, measurable_pi_iff.mpr hf, ?_⟩
  intro c μ M hc b φ g hg hmin
  let s := restrictField U c b
  have hCeq : C s =ᵐ[volume.restrict U] c := by
    have hci (i j : Fin d) : IntegrableOn (fun x => c x i j) U := by
      refine Integrable.of_bound ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable
        hc.aestronglyMeasurable) M ?_
      filter_upwards [hc.bound] with x hx
      rw [Real.norm_eq_abs]
      exact abs_apply_le_of_norm_matVecMul_le hx i j
    have hrec := ae_all_iff.2 (fun i : Fin d => ae_all_iff.2 (fun j : Fin d =>
      recoverScalar_integrals_ae hU (hci i j)))
    filter_upwards [hrec] with x hx
    exact Matrix.ext hx
  have hVeq (t : T) (φt : H10Function U) (gt : Vec d → Vec d)
      (ht : ∀ j, (fun x => Sum.elim (p + φt.grad x) (q + gt x) j)
        =ᵐ[volume.restrict U] fun x => V t x j) :
      F s t = cgEnergy U c (fun x => p + φt.grad x) (fun x => q + gt x) ∧
      ∀ i, G i s t = vectorIntegralAverage U
        (fun x => weightedAdjointGradient (c x) (p + φt.grad x) (q + gt x)) i := by
    have hpoint := ae_all_iff.2 ht
    refine ⟨?_, fun i => ?_⟩
    · dsimp only [F]
      rw [cgEnergy_eq_setAverage_blockMatrix, setAverage_eq, setAverage_eq]
      congr 1
      apply integral_congr_ae
      filter_upwards [hCeq, hpoint] with x hx he
      rw [hx, funext he]
    · dsimp only [G]
      rw [vectorIntegralAverage_apply, integralAverage, integralAverage]
      congr 1
      apply integral_congr_ae
      filter_upwards [hCeq, hpoint] with x hx he
      rw [hx, ← funext he]
      rfl
  let X (t : T) := constDoubled (U := U) (Sum.elim p q) + (t : DoubledL2 U)
  have hFt (t : T) : F s t = (1 / 2 : ℝ) * ((volume.real U)⁻¹ * hc.form (X t) (X t)) := by
    have he := setAverage_energy' hc (X t) (V t) (fun _ => Filter.EventuallyEq.rfl)
    rw [← he]
    dsimp only [F]
    rw [setAverage_eq, setAverage_eq]
    congr 1
    apply integral_congr_ae
    filter_upwards [hCeq] with x hx
    rw [hx]
  let v : DoubledL2 U := WithLp.toLp 2 (Sum.elim
    (fun i => (φ.toH1Function.gradMemL2 i).toLp _) (fun i => (hg.1 i).toLp _))
  let t : T := ⟨v, mem_correctionSpace.2 ⟨toLp_mem_potentialL2 hU φ, toLp_mem_solenoidalL2 hg⟩⟩
  have ht := hVeq t φ g (admissible_ae_eq' p q v φ g
    (fun i => (φ.toH1Function.gradMemL2 i).coeFn_toLp) (fun i => (hg.1 i).coeFn_toLp))
  have htrial (u : T) : ∃ Φ : H10Function U, ∃ Γ : Vec d → Vec d,
      IsSolenoidalZero U Γ ∧ F s u = cgEnergy U c (fun x => p + Φ.grad x) (fun x => q + Γ x) ∧
      ∀ i, G i s u = vectorIntegralAverage U
        (fun x => weightedAdjointGradient (c x) (p + Φ.grad x) (q + Γ x)) i := by
    obtain ⟨hpot, hsol⟩ := mem_correctionSpace.1 u.property
    obtain ⟨Φ, hΦ⟩ := hpot
    let Γ := fun x i => ((u : DoubledL2 U) (Sum.inr i) : Vec d → ℝ) x
    have hΓ := isSolenoidalZero_of_mem hsol
    exact ⟨Φ, Γ, hΓ, hVeq u Φ Γ (admissible_ae_eq' p q _ Φ Γ hΦ (fun _ => Filter.EventuallyEq.rfl))⟩
  have hmin' (u : T) : F s t ≤ F s u := by
    obtain ⟨Φ, Γ, hΓ, he, _⟩ := htrial u
    rw [ht.1, he]
    apply hmin.2
    exact ⟨Φ, Γ, hΓ, cgEnergy_eq_setAverage_blockMatrix _ _⟩
  obtain ⟨A, hA⟩ := exists_isCoarseGrained hU hUb hc
  have hload := (hA.2 p q).unique hmin
  have hFc : Continuous (F s) := by
    rw [show F s = _ from funext hFt]
    have hX : Continuous X := continuous_const.add continuous_subtype_val
    exact continuous_const.mul (continuous_const.mul ((hc.form.continuous.comp hX).clm_apply hX))
  have hvol := hU.measure_pos (volume : Measure (Vec d)) hne
  funext i
  change f i s = _
  refine (heval i s t 1 zero_le_one hFc hmin' ?_).trans (ht.2 i)
  intro u
  obtain ⟨Φ, Γ, hΓ, hu, hGu⟩ := htrial u
  rw [hGu, ht.2, hu, ht.1, one_mul]
  exact observable_gap hU hUb hvol hc hA p q φ Φ hg hΓ hload i

end IsotropicDrift.Foundations.ContractionClaim

end
