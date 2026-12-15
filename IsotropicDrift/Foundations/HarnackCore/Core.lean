/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Foundations.LABlocks.OpNorm
public import IsotropicDrift.Foundations.HarnackTools.Constants
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.H1.Pairing
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.HarnackCore.DriftBudgets
import IsotropicDrift.Foundations.HarnackCore.Flux
import IsotropicDrift.Foundations.HarnackCore.LocalSobolev
import IsotropicDrift.Foundations.HarnackCore.RegularizationLimit
import IsotropicDrift.Foundations.HarnackCore.Shift
import IsotropicDrift.Foundations.HarnackCore.ShiftedCore
import IsotropicDrift.Foundations.HarnackCore.SobolevSupport
import IsotropicDrift.Foundations.Truncation.CoefficientBounds

/-!
# The conditional Harnack estimate on the unit-scale ball

Steps 2–6 of Section 9, including the weak formulation
and the normalized drift norms of Section 4.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools Truncation RoughDrift

/-- The internal analytic estimate of Section 9.
The dimensional constants `CS` and `CP` are those of Step 1(b),(d).
The Step 1 hypotheses are the following estimates.

* `hStep1Sobolev`, the compact-test Sobolev estimate.
* `hStep1Lipschitz` and `hStep1Flat`, the cutoff bounds.
* `hStep1Inner`, `_hStep1Sublevel`, `hStep1Short`, and `hStep1Log`,
  the sublevel inclusions.
* `hStep1Volume`, the exterior half-volume bound.
* `hStep1Poincare`, the exterior Poincaré estimate.
* `hUniformElliptic`, `hExteriorElliptic`, `hExteriorBound`, and
  `_hSymmetricBound`, Section 4 and Section 9, the coefficient bounds.

Localizing `hStep1Sobolev` gives the measure domination needed to use the exterior
half-ellipticity on `E`. The final interval is the essential oscillation bound at
Section 9.
-/
theorem harnack_core {d : ℕ} (hd : 3 ≤ d) {CS CP : ℝ} (hCS : 0 ≤ CS) (hCP : 0 ≤ CP) :
    ∃ CH : ℝ, 0 ≤ CH ∧
    let U := eBall (0 : Vec d) 2
    let S := eBall (0 : Vec d) (1 / 2)
    ∀ {E Vext : Set (Vec d)}, MeasurableSet E → E ⊆ U →
    ∀ (hStep1Sobolev : ∀ f : H1Function U, HasCompactSupport f.toFun → tsupport f.toFun ⊆ U →
        eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict E) ≤
          ENNReal.ofReal CS * euclideanFieldELpNormOn (U ∩ Vext) 2 f.grad)
      (ψ : Vec d → ℝ) (hStep1Lipschitz : EucLip 1 ψ)
      (hStep1Flat : ∀ (g : ℝ → ℝ) (K : NNReal), LipschitzWith K g →
        ∀ᵐ x ∂volume.restrict U, x ∉ E → classicalGradient (g ∘ ψ) x = 0)
      (hStep1Inner : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 / 3 →
        eBall (0 : Vec d) σ ⊆ {x | ψ x < σ})
      (_hStep1Sublevel : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 / 3 →
        {x | ψ x < σ} ⊆ {x | ψ x ≤ 2 / 3})
      (hStep1Short : {x | ψ x ≤ 2 / 3} ⊆ eBall (0 : Vec d) 0.9)
      (hStep1Log : {x | ψ x ≤ 1.42} ⊆ eBall (0 : Vec d) 1.87)
      (hStep1Volume : ENNReal.ofReal (1 / 2) * volume S ≤ volume (S ∩ E))
      (hStep1Poincare : ∀ v : H1Function (eBall (0 : Vec d) 1.25), ∃ m : ℝ,
        (∫ x in eBall (0 : Vec d) 1 ∩ E, |v.toFun x - m|) ≤ CP *
          (euclideanFieldELpNormOn (eBall (0 : Vec d) 1.25 ∩ Vext) 2 v.grad).toReal),
    ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 →
    ∀ (A : Vec d → Mat d) (b : Vec d → Vec d) (h : Vec d → ℝ) (Dh : Vec d → Vec d),
      AEMeasurable A (volume.restrict U) →
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict U, MatOpNormLE (A x) M) →
    ∀ (hUniformElliptic : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v))
      (hExteriorElliptic : ∀ᵐ x ∂volume.restrict (U ∩ Vext), ∀ v : Vec d,
        1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v))
      (hExteriorBound : ∀ᵐ x ∂volume.restrict E, MatOpNormLE (A x) 2)
      (_hSymmetricBound : ∀ᵐ x ∂volume.restrict E, MatOpNormLE (symmPart (A x)) 2),
      (∀ i, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U)) →
      HasWeakGradientOn U h Dh →
      (∀ K : Set (Vec d), IsCompact K → K ⊆ U →
        MemLp h 2 (volume.restrict K) ∧ ∀ i : Fin d, MemLp (fun x => Dh x i) 2 (volume.restrict K)) →
      (∀ᵐ x ∂volume.restrict U, 0 < h x) →
      (∀ φ : WeakTestFunction U,
        IntegrableOn (fun x => vecDot (matVecMul (A x).transpose (Dh x) + h x • b x) (φ.grad x)) U ∧
        ∫ x in U, vecDot (matVecMul (A x).transpose (Dh x) + h x • b x) (φ.grad x) = 0) →
    ∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 ≤ N₂ →
      avgLpNorm (2 * d : ℕ) U (E.indicator fun x => vecEuclideanNorm (b x)) ≤ ENNReal.ofReal N₁ →
      avgLpNorm (2 * d : ℕ) U ((U \ E).indicator fun x => fluxMagnitude (A x) (b x)) ≤ ENNReal.ofReal N₂ →
      ∃ lo hi : ℝ, hi - lo ≤ CH * (1 + N₁ +
          lam ^ (-((4 * (d : ℝ) - 3) / (8 * d - 12))) * N₂) ∧
        ∀ᵐ x ∂volume.restrict S, lo ≤ Real.log (h x) ∧ Real.log (h x) ≤ hi := by
  let U₀ := eBall (0 : Vec d) 2
  let U := eBall (0 : Vec d) 1.9
  let S := eBall (0 : Vec d) (1 / 2)
  let B := euclideanBall (0 : Vec d) 1
  let G := euclideanBall (0 : Vec d) 1.25
  have hU₀ : IsOpen U₀ := isOpen_eBall _ (by norm_num)
  have hU : IsOpen U := isOpen_eBall _ (by norm_num)
  have hUfin : volume U ≠ ⊤ := volume_eBall_ne_top _ (by norm_num)
  have hUpos : 0 < volume U := volume_eBall_pos _ (by norm_num)
  have hUU₀ : U ⊆ U₀ := eBall_mono_radius _ (by norm_num)
  have hμ : volume.restrict U ≤ volume.restrict U₀ := Measure.restrict_mono_set _ hUU₀
  have hSU : S ⊆ U := eBall_mono_radius _ (by norm_num)
  have hSU₀ := hSU.trans hUU₀
  have hBU : B ⊆ U := by
    change euclideanBall (0 : Vec d) 1 ⊆ U
    rw [← eBall_eq_euclideanBall (0 : Vec d) zero_lt_one]
    exact eBall_mono_radius _ (by norm_num)
  have hGU : G ⊆ U := by
    change euclideanBall (0 : Vec d) 1.25 ⊆ U
    rw [← eBall_eq_euclideanBall (0 : Vec d) (by norm_num : (0 : ℝ) < 1.25)]
    exact eBall_mono_radius _ (by norm_num)
  have hUconv : IsOpenBoundedConvexDomain U := by
    change IsOpenBoundedConvexDomain (eBall (0 : Vec d) 1.9)
    rw [eBall_eq_euclideanBall _ (by norm_num)]
    exact isOpenBoundedConvexDomain_euclideanBall _ (by norm_num)
  have hUD : HasEuclideanDiameterLE U (2 * 1.9) := by
    change HasEuclideanDiameterLE (eBall (0 : Vec d) 1.9) _
    rw [eBall_eq_euclideanBall _ (by norm_num)]
    exact hasEuclideanDiameterLE_euclideanBall _ (by norm_num)
  obtain ⟨D, hD, hbudgets⟩ := exists_raw_drift_budgets hU₀.measurableSet
    (volume_eBall_pos (0 : Vec d) (by norm_num : 0 < (2 : ℝ)))
    (volume_eBall_ne_top (0 : Vec d) (by norm_num : 0 < (2 : ℝ)))
  obtain ⟨C, hC, hcomp⟩ := exists_shifted_comparison hd hCS hCP
  refine ⟨C * D, mul_nonneg hC (zero_le_one.trans hD), ?_⟩
  intro _U _S E Vext hE hEU₀ hSob ψ hψ hFlat hInner _hSub hShort hLog hmass hP
    lam hlam hlam₁ A b h Dh hA₀ hM₀ hEll₀ hExterior hExtBound _hSymm hb₀ hgrad hloc hpos hsol N₁ N₂ hN₁ hN₂ hBE hBI
  let E' := U ∩ E
  let F := U ∩ Vext
  have hE' : MeasurableSet E' := hU.measurableSet.inter hE
  have hEll := ae_mono hμ hEll₀
  have hExt := ae_mono (Measure.restrict_mono_set _ (inter_subset_inter_left Vext hUU₀)) hExterior
  have hEmeasure := restrict_le_of_exterior_sobolev hd hU₀ hE hEU₀ inter_subset_left hCS hSob
  have hEllE : ∀ᵐ x ∂volume.restrict E', ∀ v : Vec d,
      1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v) :=
    ae_mono ((Measure.restrict_mono_set _ (inter_subset_right : E' ⊆ E)).trans hEmeasure) hExterior
  have hAboundE : ∀ᵐ x ∂volume.restrict E', MatOpNormLE (A x) 2 := ae_mono (Measure.restrict_mono_set _ (inter_subset_right : E' ⊆ E)) hExtBound
  have hRO : (volume.restrict U).restrict E' = volume.restrict E' :=
    Measure.restrict_restrict_of_subset (inter_subset_left : E' ⊆ U)
  have hfE : ∀ᵐ x ∂volume.restrict U, x ∈ E' →
      (∀ v : Vec d, 1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) ∧
      (∀ v : Vec d, vecEuclideanNorm (matVecMul (A x) v) ≤ 2 * vecEuclideanNorm v) := by
    apply (ae_restrict_iff' hE').mp
    rw [hRO]
    exact (hEllE.and hAboundE)
  have hFlat' (g : ℝ → ℝ) (K : NNReal) (hg : LipschitzWith K g) :
      ∀ᵐ x ∂volume.restrict U, x ∉ E' → classicalGradient (g ∘ ψ) x = 0 := by
    filter_upwards [ae_mono hμ (hFlat g K hg), ae_restrict_mem hU.measurableSet] with x hx hu he
    exact hx (fun hxe => he ⟨hu, hxe⟩)
  have hME (T : Set (Vec d)) (hT : T ⊆ U) : T ∩ E' = T ∩ E := by
    dsimp only [E']
    rw [← inter_assoc, inter_eq_left.mpr hT]
  have hMass : volume.real S / 2 ≤ volume.real (S ∩ E') := by
    have hh := ENNReal.toReal_mono
      (ne_top_of_le_ne_top hUfin (measure_mono (inter_subset_left.trans hSU))) hmass
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hh
    rw [hME S hSU]
    change (volume S).toReal / 2 ≤ (volume (S ∩ E)).toReal
    change 1 / 2 * (volume S).toReal ≤ (volume (S ∩ E)).toReal at hh
    linarith only [hh]
  have hSob' (f : H10Function U) (hc : HasCompactSupport f.toFun) (hs : tsupport f.toFun ⊆ U) :
      eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict (U ∩ E')) ≤
        ENNReal.ofReal CS * euclideanFieldELpNormOn F 2 f.grad := by
    rw [inter_eq_right.mpr (inter_subset_left : E' ⊆ U)]
    have hh := compact_sobolev_restrict hU₀ hU hUU₀ hSob f hc hs
    rw [← inter_assoc, inter_eq_left.mpr hUU₀] at hh
    exact hh
  have hP' : ∀ v : H1Function G, ∃ m : ℝ,
      (∫ x in B ∩ E', |v.toFun x - m|) ≤ CP *
        (euclideanFieldELpNormOn (G ∩ F) 2 v.grad).toReal := by
    rw [eBall_eq_euclideanBall (0 : Vec d) (by norm_num : (0 : ℝ) < 1.25),
      eBall_eq_euclideanBall (0 : Vec d) zero_lt_one] at hP
    have hf : G ∩ F = G ∩ Vext := by
      dsimp only [F]
      rw [← inter_assoc, inter_eq_left.mpr hGU]
    rw [hME B hBU, hf]
    exact hP
  have hA := hA₀.mono_measure hμ
  have hb0 := memDriftLpOn_of_components hb₀
  have hb : MemDriftLpOn U b := ⟨hb0.1.mono_measure hμ, hb0.2.mono_measure hμ⟩
  obtain ⟨M₀, hM⟩ := hM₀
  let M := max 0 M₀
  have hMp : 0 ≤ M := le_max_left _ _
  have hM' : ∀ᵐ x ∂volume.restrict U, MatOpNormLE (A x) M₀ := ae_mono hμ hM
  have hBound : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (A x) v) ≤ M * vecEuclideanNorm v :=
    hM'.mono fun _ hx v => (hx v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (vecEuclideanNorm_nonneg _))
  obtain ⟨hh, hDh⟩ := hloc (closure U) (eBall_closure_compact _ (by norm_num))
    (eBall_closure_subset _ (by norm_num) (by norm_num))
  have hμcl := Measure.restrict_mono_set (volume : Measure (Vec d)) (subset_closure : U ⊆ closure U)
  let u : H1Function U := ⟨h, Dh, hh.mono_measure hμcl, fun i => (hDh i).mono_measure hμcl,
    hgrad.restrict hU hUU₀⟩
  have hu : u.toFun = h := rfl
  have huPos : ∀ᵐ x ∂volume.restrict U, 0 < h x := ae_mono hμ hpos
  have huPosS := ae_mono (Measure.restrict_mono_set _ hSU₀) hpos
  have hFlux := memVectorL2On_adjoint_flux hd hUconv hUD hUpos u hA hMp hBound hb
  have hEquation := adjoint_flux_test_restrict hU₀.measurableSet hUU₀ (fun φ => (hsol φ).2)
  have hbFlux := memLp_fluxMagnitude hlam hA hb.1 hb.2 hEll
  have hμE : volume.restrict (U ∩ E') ≤ volume.restrict U := Measure.restrict_mono_set _ inter_subset_left
  have hμI : volume.restrict (U ∩ E'ᶜ) ≤ volume.restrict U := Measure.restrict_mono_set _ inter_subset_left
  have hFIE : U ∩ E'ᶜ = U ∩ Eᶜ := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, fun he => hx.2 ⟨hx.1, he⟩⟩
    · exact fun hx => ⟨hx.1, fun he => hx.2 he.2⟩
  obtain ⟨hBE', hBI'⟩ := hbudgets hUU₀ hE A b
    ((hbFlux.mono_measure (Measure.restrict_mono_set _ inter_subset_left)).aestronglyMeasurable)
    hEllE N₁ N₂ hN₁ hN₂ hBE hBI
  have hBE₁ :
      eLpNorm (fun x => fluxMagnitude (A x) (b x)) (driftExponent d) (volume.restrict (U ∩ E')) ≤
        ENNReal.ofReal (D * N₁) := by rw [inter_eq_right.mpr (inter_subset_left : E' ⊆ U)]; exact hBE'
  let κ := harnackKappa d
  let ηE := D * N₁
  let ηI := D * (lam ^ (-((1 + κ) / 4)) * N₂)
  have hD₀ := zero_le_one.trans hD
  have hηE : 0 ≤ ηE := mul_nonneg hD₀ hN₁
  have hηI : 0 ≤ ηI := mul_nonneg hD₀ (mul_nonneg (Real.rpow_nonneg hlam.le _) hN₂)
  have hnormI : lam ^ ((1 + κ) / 4) * ηI = D * N₂ := by
    dsimp only [ηI]
    calc
      _ = D * (lam ^ ((1 + κ) / 4) * lam ^ (-((1 + κ) / 4))) * N₂ := by ring
      _ = D * N₂ := by rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, mul_one]
  have hBI₁ :
      eLpNorm (fun x => fluxMagnitude (A x) (b x)) (driftExponent d) (volume.restrict (U ∩ E'ᶜ)) ≤
        ENNReal.ofReal (lam ^ ((1 + κ) / 4) * ηI) := by rw [hFIE, hnormI]; exact hBI'
  have hcoefficient : C * (1 + ηE + ηI) ≤ C * D * (1 + N₁ +
      lam ^ (-((4 * (d : ℝ) - 3) / (8 * d - 12))) * N₂) := by
    have hd' : (3 / 2 : ℝ) < d := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [this]
    dsimp only [ηE, ηI, κ]
    rw [← harnackKappa_exponent hd', mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    have he : D * (1 + N₁ + lam ^ (-((1 + harnackKappa d) / 4)) * N₂) =
        D + D * N₁ + D * (lam ^ (-((1 + harnackKappa d) / 4)) * N₂) := by ring
    rw [he]
    linarith only [hD]
  apply exists_ae_log_interval_of_additive_regularization huPosS
  intro ε hε
  obtain ⟨uε, huε, hDuε⟩ := exists_h1_add_const hU hUfin u ε
  have hpos₀ : ∀ᵐ x ∂volume.restrict U, 0 ≤ h x := huPos.mono fun _ hx => hx.le
  let bε := regularizedDrift h b ε
  have hbε : MemDriftLpOn U bε := memDriftLpOn_regularized u.memL2.aemeasurable hpos₀ hε hb
  have hFε : (fun x => matVecMul (A x).transpose (uε.grad x) + uε.toFun x • bε x) =ᵐ[
      volume.restrict U] (fun x => matVecMul (A x).transpose (Dh x) + h x • b x) := by
    rw [huε, hDuε, hu]
    exact regularized_flux_ae_eq hpos₀ hε A Dh
  have hFluxε : MemVectorL2On U (fun x => matVecMul (A x).transpose (uε.grad x) + uε.toFun x • bε x) :=
    fun i => (memLp_congr_ae (hFε.mono fun x hx => congrFun hx i)).mpr (hFlux i)
  have hsolε (φ : WeakTestFunction U) :
      ∫ x in U, vecDot (matVecMul (A x).transpose (uε.grad x) + uε.toFun x • bε x) (φ.grad x) = 0 :=
    (integral_congr_ae (hFε.mono fun x hx => congrArg (fun f => vecDot f (φ.grad x)) hx)).trans (hEquation φ)
  have hεFloor : ∀ᵐ x ∂volume.restrict U, ε < uε.toFun x := by
    filter_upwards [huPos] with x hx
    rw [huε]
    exact lt_add_of_pos_left ε hx
  have hFluxNormε := memLp_fluxMagnitude hlam hA hbε.1 hbε.2 hEll
  have hBEε := (eLpNorm_fluxMagnitude_regularized_le (ae_mono hμE hpos₀) hε A
    (hFluxNormε.mono_measure hμE).aestronglyMeasurable).trans hBE₁
  have hBIε := (eLpNorm_fluxMagnitude_regularized_le (ae_mono hμI hpos₀) hε A
    (hFluxNormε.mono_measure hμI).aestronglyMeasurable).trans hBI₁
  have ht := hcomp hE' inter_subset_left inter_subset_left hMass hSob' hP' ψ hψ hFlat' hInner hShort hLog
    uε A bε hA hbε hε hlam hlam₁ hMp hεFloor hEll hExt hfE hBound hFluxε hsolε hηE hηI hBEε hBIε
  rw [huε, hu] at ht
  exact ht.mono fun _ hx => hx.mono fun _ hy => hy.trans hcoefficient

end IsotropicDrift.Foundations.HarnackCore

end
