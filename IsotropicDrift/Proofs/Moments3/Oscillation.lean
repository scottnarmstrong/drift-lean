/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UnitB.HarnackCenter
public import PDEFoundation.Sobolev.WeakDerivative
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Proofs.UnitB.HarnackAlg
import IsotropicDrift.Proofs.UnitB.HarnackGeom

/-!
# `t.harnack` as a pointwise oscillation bound

`momRatio_harnack_osc` is the form of `t.harnack` (Section 4) used by the two
applications of Step 3 and Step 4 of the proof of `p.moments` (Section 14): for a
continuous positive solution `v` of `∇·(aᵀ∇v + v b) = 0` on `B_{2s}(x₀)` the oscillation of
`log v` over `B_{s/2}(x₀)` is bounded at every pair of points. Both norms of the drift in
`t.harnack` are bounded by one number `N ≥ ‖b‖_{L̲^{2d}(B_{2s}(x₀))}`, using
`|s^{-1/2} b| ≤ λ^{-1/2} |b|`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A continuous function which lies a.e. in `[lo, hi]` on an open set lies there everywhere
on it. -/
theorem momRatio_mem_Icc_of_ae {U : Set (Vec d)} (hU : IsOpen U) {g : Vec d → ℝ}
    (hg : ContinuousOn g U) {lo hi : ℝ}
    (h : ∀ᵐ x ∂volume.restrict U, lo ≤ g x ∧ g x ≤ hi) :
    ∀ x ∈ U, lo ≤ g x ∧ g x ≤ hi := by
  intro x hx
  have ho : IsOpen (U ∩ g ⁻¹' (Icc lo hi)ᶜ) :=
    hg.isOpen_inter_preimage hU isClosed_Icc.isOpen_compl
  have h0 : volume (U ∩ g ⁻¹' (Icc lo hi)ᶜ) = 0 := by
    rw [ae_restrict_iff' hU.measurableSet] at h
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp h)
    exact fun hc => hy.2 (hc hy.1)
  by_contra hn
  have hmem : x ∈ U ∩ g ⁻¹' (Icc lo hi)ᶜ := ⟨hx, hn⟩
  rw [(ho.measure_eq_zero_iff volume).mp h0] at hmem
  exact hmem

/-- A coefficient with `|a ξ| ≤ M |ξ|` a.e. has bounded entries. -/
private theorem momRatio_entry_memLp {U : Set (Vec d)} {a : Vec d → Mat d}
    (ha : AEStronglyMeasurable a (volume.restrict U)) {M : ℝ}
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ) (i j : Fin d) :
    MemLp (fun x => a x i j) ∞ (volume.restrict U) := by
  have hm : AEStronglyMeasurable (fun x => a x i j) (volume.restrict U) :=
    (continuous_id.matrix_elem i j).comp_aestronglyMeasurable ha
  refine memLp_top_of_bound hm M (hM.mono fun x hx => ?_)
  have h1 := hx (basisVec j)
  rw [vecEuclideanNorm_basisVec, mul_one] at h1
  have h2 : matVecMul (a x) (basisVec j) i = a x i j := by
    change Matrix.mulVec (a x) (Pi.single j 1) i = a x i j
    rw [Matrix.mulVec_single_one]
    rfl
  rw [Real.norm_eq_abs, ← h2]
  exact (abs_apply_le_vecEuclideanNorm _ i).trans h1

/-- The equation in the form read by `t.harnack`, from the pairing of the whole flux. -/
private theorem momRatio_solution {U : Set (Vec d)} {a : Vec d → Mat d} {b : Vec d → Vec d}
    (v : H1Function U)
    (hflux : MemVectorL2On U (fun x => matVecMul (a x).transpose (v.grad x)))
    (hforce : MemVectorL2On U (fun x => v x • b x))
    (heq : ∀ φ : WeakTestFunction U,
      ∫ x in U, vecDot (matVecMul (a x).transpose (v.grad x) + v x • b x)
        (fun i => φ.partialDeriv i x) = 0) :
    IsWeakDivergenceFormSolutionOn (fun x => (a x).transpose) U v 0
      (fun x => v x • b x) := by
  intro φ
  have hdata : DivergenceFormL2DataOn (fun x => (a x).transpose) U v 0
      (fun x => v x • b x) := ⟨hflux, MemLp.zero, hforce⟩
  have ht := hdata.testable φ
  refine ⟨ht, ?_⟩
  obtain ⟨hf, -, hF⟩ := ht
  have hsplit : (fun x => vecDot (matVecMul (a x).transpose (v.grad x) + v x • b x)
        (fun i => φ.partialDeriv i x)) =
      fun x => vecDot (matVecMul (a x).transpose (v.grad x)) (φ.grad x) +
        vecDot (v x • b x) (φ.grad x) := funext fun x => harnack_vecDot_add_left' _ _ _
  have h := heq φ
  rw [hsplit, integral_add hf hF] at h
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub]
  exact eq_neg_of_add_eq_zero_left h

/-- The two drift norms of `t.harnack` are bounded by `‖b‖` and `λ^{-1/2} ‖b‖`. -/
private theorem momRatio_drift_norms {U : Set (Vec d)} (T : Set (Vec d)) (hT : MeasurableSet T)
    {a : Vec d → Mat d} {b : Vec d → Vec d}
    (ha : AEStronglyMeasurable a (volume.restrict U))
    (hb : ∀ i, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U))
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ))
    (hU : MeasurableSet U) {N : ℝ}
    (hN : avgLpNorm (2 * d : ℕ) U (fun x => vecEuclideanNorm (b x)) ≤ ENNReal.ofReal N) :
    avgLpNorm (2 * d : ℕ) U (T.indicator fun x => vecEuclideanNorm (b x)) ≤
        ENNReal.ofReal N ∧
      avgLpNorm (2 * d : ℕ) U ((U \ T).indicator fun x =>
          Real.sqrt (vecDot (b x) (matVecMul (symmPart (a x))⁻¹ (b x)))) ≤
        ENNReal.ofReal ((Real.sqrt lam)⁻¹ * N) := by
  have hbm : AEStronglyMeasurable b (volume.restrict U) :=
    (AEMeasurable.of_eval fun i => (hb i).aestronglyMeasurable.aemeasurable)
      |>.aestronglyMeasurable
  have hnm : AEStronglyMeasurable (fun x => vecEuclideanNorm (b x)) (volume.restrict U) :=
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable hbm
  constructor
  · refine le_trans (eLpNorm_mono_ae ?_ ?_) hN
    · exact (hnm.indicator hT).smul_measure _
    · exact Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
  · have hLp : MemLp (fun x => vecEuclideanNorm (b x)) (2 * d : ℕ) (volume.restrict U) := by
      have h := Foundations.RoughDrift.memDriftLpOn_of_components hb
      have e : ((2 * d : ℕ) : ℝ≥0∞) = Foundations.RoughDrift.driftExponent d := by
        rw [Foundations.RoughDrift.driftExponent, ← ENNReal.ofReal_natCast]
        push_cast
        ring_nf
      rw [e]
      exact h.2
    have hF := Foundations.Truncation.memLp_fluxMagnitude (μ := volume.restrict U)
      (a := a) (F := b) (c := lam) (p := ((2 * d : ℕ) : ℝ≥0∞)) hlam
      (show AEStronglyMeasurable (β := Fin d → Fin d → ℝ) a
        (volume.restrict U) from ha).aemeasurable
      hbm hLp hell
    have hmono : avgLpNorm (2 * d : ℕ) U ((U \ T).indicator fun x =>
          Real.sqrt (vecDot (b x) (matVecMul (symmPart (a x))⁻¹ (b x)))) ≤
        ENNReal.ofReal (Real.sqrt lam)⁻¹ *
          avgLpNorm (2 * d : ℕ) U (fun x => vecEuclideanNorm (b x)) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ ?_ _
      · exact (hF.aestronglyMeasurable.indicator (hU.diff hT)).smul_measure _
      · refine Measure.ae_smul_measure (hell.mono fun x hx => ?_) _
        refine (norm_indicator_le_norm_self _ _).trans ?_
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact Foundations.Truncation.fluxMagnitude_le hlam hx (b x)
    refine hmono.trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_right hN _

/-- **`t.harnack`, pointwise oscillation form.** On `U = B_{2s}(x₀)`, with the labels of `ℋ`
meeting `U` of radius at most `s/10³`, a coefficient with `λ ≤ a` and the exterior bounds off
`closure(B_{1.60}[ℋ])`, and a continuous positive weak solution `v` of `∇·(aᵀ∇v + v b) = 0`:
for all `x, y ∈ B_{s/2}(x₀)`,
`|log v x - log v y| ≤ C_H (1 + s N + λ^{-(4d-3)/(8d-12)} s λ^{-1/2} N)` whenever
`‖b‖_{L̲^{2d}(U)} ≤ N`. -/
theorem momRatio_harnack_osc (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {CH : ℝ} (hS : HarnackAt CH S) {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) {x₀ : Vec d} {s : ℝ} (hs : 0 < s)
    (hlab : ∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall x₀ (2 * s)).Nonempty →
      β.radius ≤ s / 10 ^ 3)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    {a : Vec d → Mat d} {b : Vec d → Vec d} {v : Vec d → ℝ} {Dv : Vec d → Vec d}
    (ha : AEStronglyMeasurable a (volume.restrict (eBall x₀ (2 * s))))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂volume.restrict (eBall x₀ (2 * s)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ)
    (hell : ∀ᵐ x ∂volume.restrict (eBall x₀ (2 * s)), ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ))
    (hext : ∀ᵐ x ∂volume.restrict (eBall x₀ (2 * s)), x ∉ closure (ballUnion 1.60 H) →
      (∀ ξ : Vec d, vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) ∧
        ∀ ξ : Vec d, 1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ))
    (hb : ∀ i, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict (eBall x₀ (2 * s))))
    (hv : Continuous v) (hpos : ∀ x, 0 < v x)
    (hweak : HasWeakGradientOn (eBall x₀ (2 * s)) v Dv)
    (hDv : ∀ i, MemLp (fun x => Dv x i) 2 (volume.restrict (eBall x₀ (2 * s))))
    (heq : ∀ φ : WeakTestFunction (eBall x₀ (2 * s)),
      ∫ x in eBall x₀ (2 * s),
        vecDot (matVecMul (a x).transpose (Dv x) + v x • b x)
          (fun i => φ.partialDeriv i x) = 0)
    {N : ℝ} (hN0 : 0 ≤ N)
    (hN : avgLpNorm (2 * d : ℕ) (eBall x₀ (2 * s)) (fun x => vecEuclideanNorm (b x)) ≤
      ENNReal.ofReal N) :
    ∀ x ∈ eBall x₀ (s / 2), ∀ y ∈ eBall x₀ (s / 2),
      |Real.log (v x) - Real.log (v y)| ≤
        CH * (1 + s * N +
          lam ^ (-((4 * (d : ℝ) - 3) / (8 * d - 12))) * s * ((Real.sqrt lam)⁻¹ * N)) := by
  have hUo : IsOpen (eBall x₀ (2 * s)) := by
    rw [← harnack_euclideanBall_eq_eBall (by positivity : 0 < 2 * s)]
    exact isOpen_euclideanBall _ _
  have hBo : IsOpen (eBall x₀ (s / 2)) := by
    rw [← harnack_euclideanBall_eq_eBall (by positivity : 0 < s / 2)]
    exact isOpen_euclideanBall _ _
  have hsubK : eBall x₀ (2 * s) ⊆ euclideanClosedBall x₀ (2 * s) := by
    rw [← harnack_euclideanBall_eq_eBall (by positivity : 0 < 2 * s)]
    exact euclideanBall_subset_euclideanClosedBall _ _
  have hK := isCompact_euclideanClosedBall x₀ (by positivity : 0 ≤ 2 * s)
  have : IsFiniteMeasure (volume.restrict (eBall x₀ (2 * s))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hsubK).trans_lt hK.measure_lt_top⟩
  obtain ⟨V, hV⟩ := hK.bddAbove_image hv.norm.continuousOn
  have hvtop : MemLp v ∞ (volume.restrict (eBall x₀ (2 * s))) :=
    memLp_top_of_bound hv.aestronglyMeasurable V
      ((ae_restrict_mem hUo.measurableSet).mono fun x hx =>
        hV (mem_image_of_mem _ (hsubK hx)))
  have h2d : (2 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  let w : H1Function (eBall x₀ (2 * s)) :=
    ⟨v, Dv, hvtop.mono_exponent le_top, hDv, hweak⟩
  have hflux : MemVectorL2On (eBall x₀ (2 * s)) (fun x => matVecMul (a x).transpose (Dv x)) := by
    intro j
    exact memLp_finsetSum _ fun i _ =>
      ((hDv i).fun_mul (r := 2) (momRatio_entry_memLp ha hM i j)).ae_eq
        (Eventually.of_forall fun x => mul_comm (Dv x i) (a x i j))
  have hforce : MemVectorL2On (eBall x₀ (2 * s)) (fun x => v x • b x) := fun i =>
    (((hb i).mono_exponent h2d).fun_mul (r := 2) hvtop).ae_eq
      (Eventually.of_forall fun x => mul_comm (b x i) (v x))
  have hsol := momRatio_solution (a := a) (b := b) w hflux hforce heq
  have hsym : ∀ (x ξ : Vec d), vecDot ξ (matVecMul (symmPart (a x)) ξ) =
      vecDot ξ (matVecMul (a x) ξ) := fun x ξ =>
    Foundations.Truncation.vecDot_matVecMul_symmPart (a x) ξ
  have hell' : ∀ᵐ x ∂volume.restrict (eBall x₀ (2 * s)), ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ) :=
    hell.mono fun x hx ξ => (hx ξ).trans_eq (hsym x ξ).symm
  have hnorms := momRatio_drift_norms (U := eBall x₀ (2 * s))
    (closure (ballUnion 2.10 H))ᶜ isClosed_closure.isOpen_compl.measurableSet ha hb hlam hell'
    hUo.measurableSet hN
  obtain ⟨lo, hi, hband, hlog⟩ := hS n H hH x₀ s hs hlab lam hlam hlam1 a b w ha
    ⟨M, hM.mono fun x hx => harnack_matOpNorm_le_of hM0 hx⟩ hell'
    (hext.mono fun x hx hmem => ⟨harnack_matOpNorm_le_of (by norm_num) (hx hmem).1,
      fun ξ => ((hx hmem).2 ξ).trans_eq (hsym x ξ).symm⟩)
    hb (Eventually.of_forall hpos) hsol N ((Real.sqrt lam)⁻¹ * N) hN0
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hN0) hnorms.1 hnorms.2
  have hlogc : Continuous fun x => Real.log (v x) := hv.log fun x => (hpos x).ne'
  have hall := momRatio_mem_Icc_of_ae hBo hlogc.continuousOn hlog
  intro x hx y hy
  have h1 := hall x hx
  have h2 := hall y hy
  refine le_trans ?_ hband
  rw [abs_sub_le_iff]
  exact ⟨by linarith only [h1.2, h2.1], by linarith only [h2.2, h1.1]⟩

end IsotropicDrift.Construction

end
