/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.StageZero.Environment
import IsotropicDrift.Proofs.Contraction.Contraction
import IsotropicDrift.Proofs.Contraction.MeanProperties
import IsotropicDrift.Proofs.Contraction.Representative
import IsotropicDrift.Proofs.Contraction.Balanced
import IsotropicDrift.Foundations.RunObligations.Reference
import IsotropicDrift.Foundations.StageZero.GoodEvent
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # The stage-zero reference scalar and good-event probability -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology MatrixOrder

namespace IsotropicDrift.Construction

open Foundations IsotropicDrift.Proofs.Contraction

variable {d : ℕ}

private theorem meanCoarseGrained_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Set (PDE.Vec d)} {a : Ω → PDE.Vec d → PDE.Mat d} {A B : Mat2 d}
    (hA : IsMeanCoarseGrained P U a A) (hB : IsMeanCoarseGrained P U a B) : A = B := by
  obtain ⟨F, hF, _, rfl⟩ := hA
  obtain ⟨G, hG, _, rfl⟩ := hB
  have heq : F =ᵐ[P] G := by
    filter_upwards [hF, hG] with ω hf hg
    exact ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hf).unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hg)
  ext i j
  exact integral_congr_ae (heq.mono fun ω h => congrArg (fun M : Mat2 d => M i j) h)

private theorem shifted_mono (K : DimensionalConstants d) {α : ℝ} (S : ScaleParameters K α) :
    Monotone S.mShifted := by
  apply monotone_nat_of_le_succ
  intro j
  rw [ScaleParameters.mShifted]
  apply (Nat.cast_le (α := ℝ)).mp
  have ht := K.tau_pos S.one_lt_alpha
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [ht])).trans (Nat.le_ceil _)

private theorem stage_zero_event_equiv (p : ConstructionParams d) (run : Run d) (z : Fin d → ℤ)
    (ω : Realization d) :
    stageZeroGood p run z ω ↔
      (∀ (j : Fin 3) (y : Fin d → ℤ),
        cube (latticePoint y) ((3 : ℝ) ^ p.S.mShifted j) ⊆ cube (latticePoint z) (4 * p.S.r 0) →
        ExcessAtMost (cube (latticePoint y) ((3 : ℝ) ^ p.S.mShifted j)) ω.a (run.sigma 0)
          (ConstructionParams.epsFactor (2 - j.val) *
            (((3 : ℝ) ^ p.S.mShifted j) ^ (-p.K.tau p.α) / 10 ^ 4))) ∧
      (∀ x : PDE.Vec d, cube x (p.S.r 0) ⊆ cube (latticePoint z) (4 * p.S.r 0) →
        ENNReal.ofReal (p.S.r 0) * avgLpNorm (2 * d : ℕ) (cube x (p.S.r 0))
          (fun y => PDE.vecEuclideanNorm (ω.b (p.S.m 0) y)) ≤
          ENNReal.ofReal ((1 / 10 ^ 4) * p.S.eps 0 * p.S.bigL 0 ^ (-(5 / 4 : ℝ)))) := by
  unfold stageZeroGood
  rw [show p.S.eps 0 * p.S.bigL 0 ^ (-(5 / 4 : ℝ)) / 10 ^ 4 =
      (1 / 10 ^ 4) * p.S.eps 0 * p.S.bigL 0 ^ (-(5 / 4 : ℝ)) by ring]
  apply and_congr_left'
  constructor
  · intro h j y hy
    specialize h (2 - j.val) (by omega) y
    have hj : 2 - (2 - j.val) = j.val := by omega
    rw [hj] at h
    simpa only [ConstructionParams.epsLadder, ConstructionParams.epsShifted,
      ConstructionParams.rShifted, zero_add, hj] using h hy
  · intro h k hk y hy
    let j : Fin 3 := ⟨2 - k, by omega⟩
    have hj : 2 - j.val = k := by dsimp [j]; omega
    simpa only [ConstructionParams.epsLadder, ConstructionParams.epsShifted,
      ConstructionParams.rShifted, zero_add, hj] using h j y hy

private theorem mean_of_representative {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a c : Ω → PDE.Vec d → PDE.Mat d} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hm : Measurable (Function.uncurry c))
    (he : ∀ ω, ∀ᵐ x ∂volume, PDE.IsEllipticMatrix 1 (1 + c₀) (c ω x))
    (ha : c =ᵐ[P] a) (m : ℕ) :
    IsMeanCoarseGrained P (triadicCube d m) a
      (expectedMatrix (fun ω => coarseGrainedMatrix _ _ (cube_cgData hm he 0 (3 ^ m) ω)) P) := by
  let h (ω : Ω) := cube_cgData hm he 0 ((3 : ℝ) ^ m) ω
  refine ⟨fun ω => coarseGrainedMatrix _ _ (h ω), ha.mono fun ω hw => ?_,
    integrable_coarseGrainedMatrix_cube hm hc₀ hc₁ he 0 (by positivity) h, rfl⟩
  rw [← hw]
  exact (coarseGrainedMatrix_spec (h ω)).1

private theorem eta_threshold_pos {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) {Cb : ℝ} (hCb : 0 < Cb) :
    0 < ((1 / 10 ^ 4) * S.eps 0 * S.bigL 0 ^ (-(5 / 4 : ℝ))) /
      (3 * Cb * S.r 0 * ((S.m 0 : ℝ) ^ 2 + 1)) := by
  unfold ScaleParameters.eps ScaleParameters.bigL ScaleParameters.r
  positivity

private theorem scale_data_unique {K : DimensionalConstants d} {α : ℝ}
    (S T : ScaleParameters K α) (h : S.mBase = T.mBase) : S = T := by
  cases S
  cases T
  cases h
  rfl

/-- Under the construction prefix, the stage-zero reference scalar and failure bound hold
(Section 10). -/
theorem stage_zero_scalar_and_probability (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRunUpTo p kit P X run 0 →
      |run.sigma 0 - 1| ≤ 2 * p.K.cEff ∧
      ∀ z, P {ω | ¬ good p kit run 0 z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m 0 : ℝ) ^ 2))) := by
  obtain ⟨γ, C, cthr, hγ, _, hcthr, hcontract⟩ := contraction.{0} d hd
  obtain ⟨Cb, hCb, hprob⟩ := StageZero.stage_zero_h5 hd
  intro κ
  unfold EventuallyDim
  filter_upwards [(eventually_lt_nhds hγ).filter_mono nhdsWithin_le_nhds] with γA hγA
  refine Eventually.of_forall fun cEff => Eventually.of_forall fun rSep =>
    Eventually.of_forall fun cShell => Eventually.of_forall fun cB =>
    Eventually.of_forall fun cCap => Eventually.of_forall fun cDep => ?_
  filter_upwards [(eventually_lt_nhds hcthr).filter_mono nhdsWithin_le_nhds] with c0 hc0
  intro K hKγ _ _ _ hKc E _ _ _ α hα _
  let C' := max C 0
  obtain ⟨M, hM⟩ := hprob K C' (le_max_right _ _) α hα
  unfold EventuallyScales
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (1 : ℕ)] with m hm hm₁
  let S₀ : ScaleParameters K α := ⟨hα, m, hm₁⟩
  let T := ((1 / 10 ^ 4) * S₀.eps 0 * S₀.bigL 0 ^ (-(5 / 4 : ℝ))) /
    (3 * Cb * S₀.r 0 * ((S₀.m 0 : ℝ) ^ 2 + 1))
  have hT : 0 < T := eta_threshold_pos S₀ hCb
  filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds (lt_min K.c0_pos hT)).filter_mono
    nhdsWithin_le_nhds] with η hη hηmax
  intro S hS Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit _ run hrun
  have hS₀ : S = S₀ := scale_data_unique S S₀ hS
  have hEll := stage_zero_ellipticity_mono (zero_lt_one.trans_le hLam)
    (hLamη.trans (add_le_add_right ((lt_min_iff.mp hηmax).1.le) 1)) hell
  obtain ⟨c, hcm, hac, he⟩ := exists_elliptic_representative K.c0_pos.le henv.1 hEll
  have hc₁ : K.c0 ≤ 1 := K.c0_le.trans (by norm_num)
  let hData (x : PDE.Vec d) (R : ℝ) (_ : 0 < R) (ω : Ω) := cube_cgData hcm he x R ω
  let A (j : ℕ) := expectedMatrix (fun ω => coarseGrainedMatrix _ _
    (cube_cgData hcm he 0 ((3 : ℝ) ^ j) ω)) P
  have hmean (j : ℕ) : IsMeanCoarseGrained P (triadicCube d j) a (A j) :=
    mean_of_representative K.c0_pos.le hc₁ hcm he hac j
  have hsymc := stage_zero_symmetric_congr hsym hac
  have henvc : IsRandomEnvironment c bs := ⟨hcm, henv.2⟩
  obtain ⟨ξ₁, ξ₂, μ, hA⟩ := expected_cube_scalarBlocks hcm
    (stage_zero_coefficient_symmetric henvc hsymc) ((3 : ℝ) ^ S.m 0)
    (cube_cgData hcm he 0 ((3 : ℝ) ^ S.m 0))
  change A (S.m 0) = scalarBlocks ξ₁ ξ₂ μ at hA
  have hB := expected_cube_bounds (by omega : 0 < d) K.c0_pos.le he
    (by positivity : 0 < (3 : ℝ) ^ S.m 0) (cube_cgData hcm he 0 ((3 : ℝ) ^ S.m 0))
    (integrable_coarseGrainedMatrix_cube hcm K.c0_pos.le hc₁ he 0 (by positivity) _) hA
  obtain ⟨hRef, hσlo, hσhi, _⟩ :=
    reference_scalar_normalized_one_le (by omega : 0 < d) hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  have hσ : run.sigma 0 = Real.sqrt (ξ₁ / ξ₂) :=
    hrun.sigma_zero.unique hd ⟨A (S.m 0), hmean _, hA.symm ▸ hRef⟩
  rw [← hσ] at hσlo hσhi
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hσlo)]
    have hsmall : K.cEff ^ 2 / 64 ≤ 2 * K.cEff := by
      have hh := mul_le_mul_of_nonneg_left K.cEff_le K.cEff_pos.le
      linarith only [hh, K.cEff_pos.le]
    exact (sub_le_iff_le_add.mpr (by linarith only [hσhi])).trans
      (K.c0_le_cEff.trans hsmall)
  · have hccontr (j : Fin 3) : matrixExcess (A (S.mShifted j / 2)) (run.sigma 0) ≤
        C' * (3 : ℝ) ^ (-K.gammaA * ((S.mShifted j / 2 : ℕ) : ℝ)) * Real.sqrt K.c0 := by
      have hj : S.mShifted j / 2 ≤ S.m 0 :=
        (Nat.div_le_self _ _).trans (shifted_mono K S (show j.val ≤ 2 by omega))
      obtain ⟨Y, σ, hY, hRef', hbound⟩ := hcontract K.c0 K.c0_pos.le
        (hKc ▸ hc0.le) Ω P a henv.1 (stage_zero_coefficient_stationary henv hstat)
        (stage_zero_coefficient_symmetric henv hsym) (stage_zero_coefficient_indep hscale)
        hEll (S.mShifted j / 2) (S.m 0) hj
      rw [meanCoarseGrained_eq hY (hmean _), hRef'.unique hd hrun.sigma_zero] at hbound
      rw [← neg_mul] at hbound
      have hrate := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (show
          -γ * ((S.mShifted j / 2 : ℕ) : ℝ) ≤ -K.gammaA * ((S.mShifted j / 2 : ℕ) : ℝ) from
        mul_le_mul_of_nonneg_right (neg_le_neg (hKγ ▸ hγA.le)) (Nat.cast_nonneg _))
      exact hbound.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hrate (le_max_right _ _))) (Real.sqrt_nonneg _))
    have hsk := Eventually.of_forall (f := ae P) fun ω => (he ω).mono fun _ => ellipticMatrix_sk_bounds K.c0_pos.le
    intro z
    have htail := hM S (hS ▸ hm) η hη (hS₀ ▸ (lt_min_iff.mp hηmax).2.le)
      P c bs henvc (stage_zero_stationary_congr hstat hac) (stage_zero_scale_congr hscale hac)
      hData hsk z (run.sigma 0) hσlo hσhi hccontr
    rw [good_zero]
    convert htail using 1
    apply measure_congr
    filter_upwards [hac] with ω hω
    rw [stage_zero_event_equiv]
    simp only [realize, ← hω]

end IsotropicDrift.Construction

end
