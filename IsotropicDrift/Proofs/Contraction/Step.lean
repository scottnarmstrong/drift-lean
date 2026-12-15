/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Contraction.MeanProperties
public import IsotropicDrift.Foundations.Deficit.SignedField
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.FieldSigma
public import IsotropicDrift.Foundations.LABlocks.Deficits
public import Mathlib.Probability.Independence.Basic
import IsotropicDrift.Foundations.ContractionClaim.Claim
import IsotropicDrift.Proofs.Contraction.EmptyObstacle
import IsotropicDrift.Proofs.Contraction.ChildLaws
import IsotropicDrift.Proofs.Contraction.Subadditivity
import IsotropicDrift.Proofs.Contraction.Balanced
import IsotropicDrift.Foundations.LABlocks.NormSubOne
import PDEFoundation.Measure.AffineVolume

/-! # The unperforated contraction step

The coefficient laws, harmonic comparison, and constant current discharge
the hypotheses of the Claim at Section 10.
-/

public section

open PDE MeasureTheory ProbabilityTheory Matrix Set
open scoped MatrixOrder ContDiff

universe u

namespace IsotropicDrift.Proofs.Contraction

open Construction Foundations
open Foundations.ContractionClaim
open Foundations.PoincareForms

private theorem kappa_le_contrast {c₀ cEff : ℝ} (hc₀ : 0 ≤ c₀) (hEff : 0 ≤ cEff)
    (h : c₀ ≤ cEff ^ 2 / 4) :
    2 * Real.sqrt c₀ ≤ cEff := by
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hEff).mp
  rw [mul_pow, Real.sq_sqrt hc₀]
  linarith only [h]

private theorem contraction_smallness {C₁ c₀ : ℝ} (hC₁ : 1 ≤ C₁)
    (hc₀ : 0 ≤ c₀) (h : c₀ ≤ (32 * C₁)⁻¹) :
    c₀ ≤ 1 / 32 ∧ 8 * c₀ ≤ 1 / (4 * C₁) ∧
      C₁ * ((2 * Real.sqrt c₀) ^ 2 + c₀ ^ 2) ≤ 1 / 4 := by
  have hC : 0 < C₁ := zero_lt_one.trans_le hC₁
  have h32 : 0 < 32 * C₁ := by positivity
  have hs : c₀ ≤ 1 / 32 := h.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hC₁]))
  have hmul : c₀ * (32 * C₁) ≤ 1 := by
    rw [← one_div] at h
    exact (le_div_iff₀ h32).mp h
  refine ⟨hs, (le_div_iff₀ (by positivity)).mpr (by linarith only [hmul]), ?_⟩
  have hsq : c₀ ^ 2 ≤ c₀ := by
    rw [sq]
    exact mul_le_of_le_one_right hc₀ (hs.trans (by norm_num))
  rw [mul_pow, Real.sq_sqrt hc₀]
  calc
    C₁ * (2 ^ 2 * c₀ + c₀ ^ 2) ≤ C₁ * (5 * c₀) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsq]) hC.le
    _ ≤ 1 / 4 := by linarith only [hmul]

/-- At positive contrast the Claim gives the signed one-step estimate on
the actual coefficient field. The contrast threshold and scale depend only on
dimension. -/
theorem exists_unperforated_deficit_step (d : ℕ) (hd : 3 ≤ d) :
    ∃ (C₁ : ℝ) (k : ℕ) (cthr : ℝ), 1 ≤ C₁ ∧ 0 < k ∧ 0 < cthr ∧
      cthr ≤ 1 / 32 ∧ cthr ≤ (32 * C₁)⁻¹ ∧
      ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ cthr →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a c : Ω → CoeffField d),
        c =ᵐ[P] a →
        Stationarity P c (fun _ _ _ => 0) → SignedPermutationSymmetry P c (fun _ _ _ => 0) →
        (∀ U V : Set (Vec d), IsOpen U → IsOpen V →
          (∃ r : ℝ, 1 < r ∧ ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y) →
          Indep (fieldSigma a (fun _ _ _ => 0) 0 U) (fieldSigma a (fun _ _ _ => 0) 0 V) P) →
        ∀ (he : ∀ η, ∀ᵐ x ∂(volume : Measure (Vec d)),
          IsEllipticMatrix 1 (1 + c₀) (c η x)),
        ∀ (hm : Measurable (Function.uncurry c)),
        let M := fun j => expectedMatrix (fun η =>
          coarseGrainedMatrix (triadicCube d j) (c η) (cube_cgData hm he 0 (3 ^ j) η)) P
        ∀ (j : ℕ) (σ : ℝ) (t : Bool), σ ∈ Icc (1 / 2 : ℝ) 2 →
        ∀ aR bR mR aW bW mW : ℝ,
        M j = scalarBlocks aR bR mR → M (j + k) = scalarBlocks aW bW mW →
        let D := deficit aR bR mR σ (deficitSign t)
        let E := deficit aW bW mW σ (deficitSign t)
        let T := deficitT aR bR σ
        let ν := 1 / (4 * C₁)
        E ≤ (1 - 2 * ν) * D + 2 * (T - D) ^ 2 := by
  have hd' : 0 < d := by omega
  obtain ⟨Cₕ, hCₕ, hharm⟩ := exists_empty_obstacle_harmonic (d := d) hd'
  obtain ⟨C₁, k, q, hodd, hC₁, hscale, _, hclaim⟩ := contraction_claim d hd Cₕ hCₕ
  let cEff := (Real.sqrt (96 * C₁))⁻¹
  have hEff : 0 < cEff := by positivity
  let cthr := min (cEff ^ 2 / 4) ((32 * C₁)⁻¹)
  have hthr₀ : cthr ≤ (32 * C₁)⁻¹ := min_le_right _ _
  have hthr₁ : cthr ≤ 1 / 32 := by
    rw [one_div]
    exact hthr₀.trans (inv_anti₀ (by norm_num) (by linarith only [hC₁]))
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, pow_zero] at hscale
    have hs : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd')
    linarith only [hscale, hs]
  refine ⟨C₁, k, cthr, hC₁, hk, lt_min (by positivity) (by positivity), hthr₁, hthr₀, ?_⟩
  intro c₀ hc₀ hct Ω _ P _ a c hac hstat hsym hind he hm M j σ t hσ
    aR bR mR aW bW mW hMR hMW D E T ν
  obtain ⟨hc₁, _, hsmall⟩ := contraction_smallness hC₁ hc₀.le (hct.trans hthr₀)
  let κ := 2 * Real.sqrt c₀
  have hκ : 0 < κ := by positivity
  have hκEff := kappa_le_contrast hc₀.le hEff.le (hct.trans (min_le_left _ _))
  let R : ℝ := 3 ^ j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let ℓ := (3 : ℝ) ^ k * R
  have hℓ : 0 < ℓ := by positivity
  let W := cube (0 : Vec d) ℓ
  let z := childCenter (0 : Vec d) R q
  let Q := fun i => cube (z i) R
  let i₀ : Fin d → Fin (2 * q + 1) := fun _ => ⟨0, by omega⟩
  let hW := cube_cgData hm he (0 : Vec d) ℓ
  let hQ := fun i => cube_cgData hm he (z i) R
  let B := fun i η => coarseGrainedMatrix (Q i) (c η) (hQ i η)
  let A := fun η => coarseGrainedMatrix W (c η) (hW η)
  have heW : expectedMatrix A P = M (j + k) := by
    have hℓeq : ℓ = (3 : ℝ) ^ (j + k) := by
      dsimp only [ℓ, R]
      rw [pow_add, mul_comm]
    have hcongr {L₁ L₂ : ℝ} (hL : L₁ = L₂) :
        (fun η => coarseGrainedMatrix (cube 0 L₁) (c η) (cube_cgData hm he 0 L₁ η)) =
        fun η => coarseGrainedMatrix (cube 0 L₂) (c η) (cube_cgData hm he 0 L₂ η) :=
      hL ▸ rfl
    exact congrArg (fun F => expectedMatrix F P) (hcongr hℓeq)
  have hlaw₀ (i : Fin d → Fin (2 * q + 1)) :
      IdentDistrib (fun η => centeredCoefficientDatum (z i) R (c η))
        (fun η => centeredCoefficientDatum 0 R (c η)) P P := by
    rw [show z i = latticePoint (DriftLimit.tileCenter 0 j q i) from childCenter_zero_pow j q i]
    exact identDistrib_centeredCoefficientDatum hm hstat (DriftLimit.tileCenter 0 j q i) R
  have heQ : expectedMatrix (B i₀) P = M j := by
    have h := identDistrib_coarseGrainedMatrix_of_centered_law hRp (hQ i₀)
      (cube_cgData hm he 0 R) (hlaw₀ i₀)
    ext i l
    exact (h.comp (measurable_id.eval_matrix (i := i) (j := l))).integral_eq
  have hsep (i i' : Fin d → Fin (2 * q + 1))
      (hs : ∀ x ∈ Q i, ∀ y ∈ Q i', 64 * R ≤ dist x y) :
      IndepFun (fun η => centeredCoefficientDatum (z i) R (c η))
        (fun η => centeredCoefficientDatum (z i') R (c η)) P :=
    indepFun_centeredCoefficientDatum hac (hind _ _ (isOpen_cube _ _) (isOpen_cube _ _)
      ⟨64 * R, by linarith only [hR], hs⟩)
  have hIW := integrable_coarseGrainedMatrix_cube (P := P) hm hc₀.le
    (hc₁.trans (by norm_num)) he (0 : Vec d) hℓ hW
  have hIR := integrable_coarseGrainedMatrix_cube (P := P) hm hc₀.le
    (hc₁.trans (by norm_num)) he (z i₀) hRp (hQ i₀)
  have hOW := expected_cube_conj hm hsym ℓ hW
  have hOR (O : Mat d) (hO : Homogenization.IsSignedPermutationMatrix O) :
      diagBlock Oᵀ * expectedMatrix (B i₀) P * diagBlock O = expectedMatrix (B i₀) P := by
    rw [heQ]
    exact expected_cube_conj hm hsym R (cube_cgData hm he 0 R) O hO
  have hκa (η : Ω) : ∀ᵐ x ∂volume.restrict W, MatOpNormLE (c η x - 1) κ :=
    ((he η).filter_mono (ae_mono Measure.restrict_le_self)).mono fun x hx => by
      obtain ⟨h₁, h₂⟩ := ellipticMatrix_sk_bounds hc₀.le hx
      exact norm_sub_one_le hc₀.le (hc₁.trans (by norm_num)) h₁ h₂
  have hc_meas (η : Ω) : Measurable (c η) := hm.comp (measurable_const.prodMk measurable_id)
  have hcur (η : Ω) (i : Fin d → Fin (2 * q + 1)) (v : Vec d) :
      ∃ J : Vec d → Vec d, IsSolenoidalZero (cube 0 R) (fun x => J x - v) ∧
        (⨍ x in cube 0 R, vecEuclideanNorm (ellipticNormalizer (c η (z i + x)) *ᵥ J x - v) ^ 2)
          ≤ c₀ ^ 2 * vecEuclideanNorm v ^ 2 := by
    have hdom := isOpenBoundedConvexDomain_cube (0 : Vec d) R
    have he' : ∀ᵐ x ∂(volume : Measure (Vec d)), IsEllipticMatrix 1 (1 + c₀) (c η (z i + x)) := by
      simpa only [add_comm (z i)] using
        (measurePreserving_add_right (volume : Measure (Vec d)) (z i)).quasiMeasurePreserving.ae (he η)
    exact exists_constant_current hdom.isOpen hdom.isBoundedDomain.isBounded (cube_nonempty 0 hRp)
      hc₀.le (hc₁.trans (by norm_num)) ((hc_meas η).comp (measurable_const.add measurable_id))
      (he'.filter_mono (ae_mono Measure.restrict_le_self)) v
  have hκ₂ : κ ≤ 2 * cEff := hκEff.trans (by linarith only [hEff])
  have hzpow₁ : (0 : ℝ) ^ min (1 / 2 : ℝ) (2 / (d : ℝ)) = 0 :=
    Real.zero_rpow (ne_of_gt (lt_min (by norm_num) (by positivity)))
  have hzpow₂ : (0 : ℝ) ^ min (1 / 4 : ℝ) (1 / (d : ℝ)) = 0 :=
    Real.zero_rpow (ne_of_gt (lt_min (by norm_num) (by positivity)))
  have h₀small : C₁ * ((κ ^ 2 + (0 : ℝ) ^ min (1 / 2 : ℝ) (2 / (d : ℝ))) + c₀ ^ 2) ≤ 1 / 4 := by
    simpa only [hzpow₁, add_zero] using hsmall
  have hh := hclaim P 0 R hR σ hσ t cEff κ 0 (c₀ ^ 2) hκ hκ₂ le_rfl (sq_nonneg _)
  dsimp only at hh
  obtain ⟨aW', bW', mW', aR', bR', mR', hW', hR', hineq⟩ :=
    hh c hW (fun i => (hlaw₀ i).trans (hlaw₀ i₀).symm) hsep hIW hIR hOW hOR
      (fun η => by
        refine ⟨∅, exists_isFixedObstacleBalls_empty d, ?_⟩
        rw [obstacleSet_empty]
        refine ⟨(hκa η).mono fun _ hx _ => hx, by simp, by simp, by simp, ?_⟩
        intro v hv
        simpa only [compl_empty, indicator_univ, indicator_empty, Pi.zero_apply, add_zero, hzpow₂]
          using hharm 0 hℓ hκ.le t (c η) (hc_meas η) (hκa η) v hv)
      hcur h₀small
  have hEqW := scalarBlocks_injective hd' (hW'.symm.trans (heW.trans hMW))
  have hEqR := scalarBlocks_injective hd' (hR'.symm.trans (heQ.trans hMR))
  obtain ⟨haW, hbW, hmW⟩ := hEqW
  obtain ⟨haR, hbR, hmR⟩ := hEqR
  simpa only [haW, hbW, hmW, haR, hbR, hmR, D, E, T, ν] using hineq

end IsotropicDrift.Proofs.Contraction

end
