/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.MeanMatrix
public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Foundations.LABlocks.Deficits
public import IsotropicDrift.Foundations.LABlocks.SigmaStar
public import IsotropicDrift.Foundations.Deficit.SignedField
public import IsotropicDrift.Proofs.ContrPremisesA.TileCov
public import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
import IsotropicDrift.Foundations.ContractionClaim.Claim
import IsotropicDrift.Proofs.ContrPremises.HarmonicPremise
import IsotropicDrift.Proofs.ContrPremises.FluxPremise
import IsotropicDrift.Proofs.ContrPremises.ObstaclePremise
import IsotropicDrift.Proofs.ContrPremisesA.ChildInputs
import IsotropicDrift.Proofs.ContrPremisesA.GluedInputs
import IsotropicDrift.Proofs.ContrPremisesA.Scales
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.ContrPremisesA.TileMatrices
import IsotropicDrift.Proofs.ContrPremisesA.GluedBounds
import IsotropicDrift.Proofs.ContrPremisesA.ChildData
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.RunExists.LabelWidth
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.ContrLocality.PendingMeasurable
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Contraction.Balanced
import IsotropicDrift.Proofs.Contraction.Subadditivity

/-!
# Step 3 of `p.contraction.step`: the contraction claim for the glued coefficient

Section 10. The coefficient `c'` equal to the stage coefficient `a_n^{∂Q_i}` on each
child `Q_i` of a cube `W = K_A R □₀` satisfies the premises (a), (b), (c) of the contraction claim,
so that the means of the coarse-grained matrices of `c'` on `W` and of the stage coefficient on a
cube of side `R` satisfy the contraction inequality `(e.contr.ineq)`.
-/

public section

open MeasureTheory ProbabilityTheory Set Matrix PDE
open scoped MatrixOrder

namespace IsotropicDrift.Construction

open Foundations Foundations.ContractionClaim

variable {d : ℕ}

theorem glued_claim_step (hd : 3 ≤ d) :
    ∃ (C₁ : ℝ) (k m : ℕ), ∃ _hodd : (3 : ℕ) ^ k = 2 * m + 1,
    1 ≤ C₁ ∧ 2080 * Real.sqrt d ≤ (3 : ℝ) ^ k ∧
    ForConstructionsK fun p kit Ω _ P X =>
      IsProbabilityMeasure P → ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      (∀ᵐ ω ∂P, InRealizationSpace p.Lam (X ω)) →
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
        ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (tileCoeff p run n x R ω) A →
          LoewnerLE A (B • bSigma (run.sigma n))) →
      (∀ ω, InRealizationSpace p.Lam ω → ∀ (y : PDE.Vec d) (L R : ℝ), 0 < L →
        p.S.r n ≤ R → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → PDE.Vec d),
        (∀ i, cube (z i) R ⊆ cube y L) →
        Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
        volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
        ∃ (c : PDE.Vec d → PDE.Mat d) (A B' : Mat2 d),
          (∀ i, EqOn (tileCoeff p run n (z i) R ω) c (cube (z i) R)) ∧
          IsCGData (cube y L) (tileCoeff p run n y L ω) ∧ IsCGData (cube y L) c ∧
          IsCoarseGrainedMatrix (cube y L) (tileCoeff p run n y L ω) A ∧
          IsCoarseGrainedMatrix (cube y L) c B' ∧
          ∀ v : Vec2 d, |v ⬝ᵥ (A - B') *ᵥ v| ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
            (v ⬝ᵥ bSigma (run.sigma n) *ᵥ v)) →
      ∀ i : ℕ, run.sigma (n + 1) ∈ Icc (1 / 2 : ℝ) 2 → ∀ ι : ℝ, ι = 1 ∨ ι = -1 →
      ∃ (c : Ω → PDE.Vec d → PDE.Mat d) (w₀ : Fin d → ℤ) (aW bW mW aR bR mR : ℝ),
        (∀ᵐ ω ∂P, ∀ j : Fin d → Fin (2 * m + 1),
          EqOn (c ω) (tileCoeff p run n (childCenter 0 (p.S.r n * 3 ^ i) m j)
            (p.S.r n * 3 ^ i) (X ω)) (cube (childCenter 0 (p.S.r n * 3 ^ i) m j)
            (p.S.r n * 3 ^ i))) ∧
        IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + k))) c (scalarBlocks aW bW mW) ∧
        IsMeanCoarseGrained P (cube (latticePoint w₀) (p.S.r n * 3 ^ i))
          (fun ω => tileCoeff p run n (latticePoint w₀) (p.S.r n * 3 ^ i) (X ω))
          (scalarBlocks aR bR mR) ∧
        deficit aW bW mW (run.sigma (n + 1)) ι ≤
          (1 - 2 * (1 / (4 * C₁))) * deficit aR bR mR (run.sigma (n + 1)) ι +
            2 * (deficitT aR bR (run.sigma (n + 1)) -
              deficit aR bR mR (run.sigma (n + 1)) ι) ^ 2 := by
  classical
  have hd' : 0 < d := by omega
  obtain ⟨κ₀, hharm⟩ := harmonic_clause hd
  obtain ⟨C₁, k, m, hodd, hC₁, hscale, -, hclaim⟩ :=
    contraction_claim.{0} d hd κ₀.C (by linarith only [κ₀.one_le_C])
  obtain ⟨Cflux, hflux⟩ := flux_premise hd
  have hobs := obstacle_premise hd (Λ₀ := 10) le_rfl
  have hCf : 0 ≤ max Cflux 0 := le_max_right _ _
  refine ⟨C₁, k, m, hodd, hC₁, hscale, ?_⟩
  have hΦ := existsrun_label_width.and ((pendingMaterial_local hd).and
    ((measurableSet_mem_pendingMaterial.{0} hd).and ((harnack_kit_standing hd κ₀).and
    ((forHierarchyScales_contraction_fraction hd C₁ (max Cflux 0) (by linarith only [hC₁])).and
    (forHierarchyScales_cEff_le (c := (8 * C₁)⁻¹) (by positivity))))))
  refine ForConstructionsK.of_env (hflux.and hobs) _ hΦ ?_
  intro κ p kit Ω _ P _ a bs hα hαd hη hη' hL1 hL2 hEnv hSt hEl hSc hSy hk
    ⟨hwidth', hlocal', hpend', hstand, hfrac, hcEff⟩ ⟨hFlux, hObs⟩ _ run n hRun hInd hReal B hB0 hB hglue i
    hσ ι hι
  have hwidth := hwidth' n
  have hlocal := hlocal' n
  have hpend := @hpend' n
  have hrpos : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ p.S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hRpos : 0 < p.S.r n * 3 ^ i := by positivity
  have hRge : p.S.r n ≤ p.S.r n * 3 ^ i :=
    le_mul_of_one_le_right hrpos.le (one_le_pow₀ (by norm_num))
  have hR1 : 1 ≤ p.S.r n * 3 ^ i := hr1.trans hRge
  have hRJ : p.S.r n * 3 ^ i = (3 : ℝ) ^ (p.S.m n + i) := by
    rw [pow_add]; rfl
  have h3k : ((2 * m + 1 : ℕ) : ℝ) = (3 : ℝ) ^ k := by exact_mod_cast hodd.symm
  obtain ⟨ω₁, hω₁⟩ := hReal.exists
  obtain ⟨t, ht⟩ : ∃ t : Bool, deficitSign t = ι := by
    rcases hι with rfl | rfl
    · exact ⟨false, by simp [deficitSign]⟩
    · exact ⟨true, by simp [deficitSign]⟩
  let ω₀ : Realization d := realize a bs ω₁
  let c : Ω → PDE.Vec d → PDE.Mat d :=
    gluedField p run n (childCenter 0 (p.S.r n * 3 ^ i) m) (p.S.r n * 3 ^ i) ω₀ (realize a bs)
  have hgrid := child_grid_tiles (0 : PDE.Vec d) hRpos m
  dsimp only at hgrid
  obtain ⟨hsub, hdisj, hfull⟩ := hgrid
  have hsub3 : ∀ q, cube (childCenter 0 (p.S.r n * 3 ^ i) m q) (p.S.r n * 3 ^ i) ⊆
      cube (0 : PDE.Vec d) ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i)) := by
    rw [← h3k]; exact hsub
  have hfull3 : volume (cube (0 : PDE.Vec d) ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i)) \
      ⋃ q, cube (childCenter 0 (p.S.r n * 3 ^ i) m q) (p.S.r n * 3 ^ i)) = 0 := by
    rw [← h3k]; exact hfull
  have hΛ : 10 * (p.S.r n * 3 ^ i) ≤ (3 : ℝ) ^ k * (p.S.r n * 3 ^ i) := by
    have h1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd')
    exact mul_le_mul_of_nonneg_right (by linarith only [hscale, h1]) hRpos.le
  have hcu : ∀ u : Ω, ∃ ω' : Realization d, InRealizationSpace p.Lam ω' ∧
      c u = gluedTileCoeff p run n (childCenter 0 (p.S.r n * 3 ^ i) m) (p.S.r n * 3 ^ i) ω' := by
    intro u
    by_cases h : InRealizationSpace p.Lam (realize a bs u)
    · exact ⟨_, h, gluedField_of_mem _ _ ω₀ _ h⟩
    · exact ⟨ω₀, hω₁, gluedField_of_notMem _ _ ω₀ _ h⟩
  have hObsAt := fun (ω' : Realization d) (hω' : InRealizationSpace p.Lam ω') =>
    hObs run n hRun hInd ω' hω' 0 (p.S.r n * 3 ^ i) ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i))
      hRpos hRge hΛ (childCenter 0 (p.S.r n * 3 ^ i) m) hsub3 hdisj hfull3
  have hCGraw3 : ∀ ω' : Realization d, InRealizationSpace p.Lam ω' →
      IsCGData (cube 0 ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i)))
        (gluedTileCoeff p run n (childCenter 0 (p.S.r n * 3 ^ i) m) (p.S.r n * 3 ^ i) ω') := by
    intro ω' hω'
    obtain ⟨-, -, hCG, -⟩ := hObsAt ω' hω'
    exact hCG
  have hc : ∀ u : Ω, IsCGData (cube 0 ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i))) (c u) := by
    intro u
    obtain ⟨ω', hω', e⟩ := hcu u
    rw [e]
    exact hCGraw3 ω' hω'
  have hf0 : 0 ≤ ∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8)) :=
    tsum_nonneg fun j => Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _
  have hfrac' : C₁ * ((∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) ^
        min (1 / 2 : ℝ) (2 / d) + max Cflux 0 * ∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8)))
      ≤ 1 / 8 := hfrac
  have hθ1 : (∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) ≤ 1 := by
    by_contra! h
    have h1 : 1 ≤ (∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) ^ min (1 / 2 : ℝ) (2 / d) :=
      Real.one_le_rpow h.le (le_min (by norm_num) (by positivity))
    have h2 : 0 ≤ max Cflux 0 * ∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8)) :=
      mul_nonneg hCf hf0
    nlinarith only [hfrac', h1, h2, hC₁]
  have hcpos := p.K.cEff_pos
  have hcsmall : 8 * C₁ * p.K.cEff ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hcEff (show 0 ≤ 8 * C₁ by linarith only [hC₁])
    rwa [mul_inv_cancel₀ (by linarith only [hC₁])] at h
  have hsmall : C₁ * (((2 * p.K.cEff) ^ 2 + (∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) ^
        min (1 / 2 : ℝ) (2 / d)) + ((2 * p.K.cEff) ^ 2 + max Cflux 0 *
          ∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8)))) ≤ 1 / 4 := by
    have h1 : C₁ * (8 * p.K.cEff ^ 2) ≤ 1 / 8 := by
      have : C₁ * (8 * p.K.cEff ^ 2) = (8 * C₁ * p.K.cEff) * p.K.cEff := by ring
      rw [this]
      have h8 : p.K.cEff ≤ 1 / 8 := by
        have : p.K.cEff ≤ (8 * C₁)⁻¹ := hcEff
        exact this.trans (by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hC₁]))
      nlinarith only [hcsmall, hcpos, h8]
    nlinarith only [h1, hfrac']
  have hκ : 0 < 2 * p.K.cEff := by linarith only [hcpos]
  have key := hclaim P 0 (p.S.r n * 3 ^ i) hR1 (run.sigma (n + 1)) hσ t p.K.cEff (2 * p.K.cEff)
    (∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8)))
    ((2 * p.K.cEff) ^ 2 + max Cflux 0 * ∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) hκ
    le_rfl hf0 (by positivity)
  dsimp only at key
  have hσn : 0 < run.sigma n := by
    have hh := (abs_le.mp hInd.h3_sigma).1
    linarith only [hh, p.K.cEff_le]
  have gInt := glued_integrable hRun hInd hL1 hwidth hlocal hpend hEnv hReal hσn hB0
    (p.S.r n ^ (-(1.6 * p.K.tau p.α))) (Real.rpow_nonneg hrpos.le _) hB hglue hRge m
  have gConj := glued_expected_conj hRun hInd hL1 hwidth hlocal hpend hEnv hSy hReal hRge m
  rw [h3k] at gInt gConj
  have hceq : ∀ᵐ u ∂P, c u = gluedTileCoeff p run n (childCenter 0 (p.S.r n * 3 ^ i) m)
      (p.S.r n * 3 ^ i) (realize a bs u) := hReal.mono fun u hu => gluedField_of_mem _ _ ω₀ _ hu
  have hAWspec : ∀ᵐ u ∂P, IsCoarseGrainedMatrix (cube 0 ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i)))
      (gluedTileCoeff p run n (childCenter 0 (p.S.r n * 3 ^ i) m) (p.S.r n * 3 ^ i)
        (realize a bs u))
      (coarseGrainedMatrix (cube 0 ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i))) (c u) (hc u)) := by
    filter_upwards [hceq] with u hu
    exact isCoarseGrainedMatrix_congr_ae' (c := c u)
      (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
      (Filter.Eventually.of_forall fun x _ => congrFun hu x) (coarseGrainedMatrix_spec (hc u)).1
  have hIntW := fun i j => gInt (fun ω => hCGraw3 ω.1 ω.2) hAWspec i j
  have hBspecY : ∀ y : PDE.Vec d, (∃ q, y = childCenter 0 (p.S.r n * 3 ^ i) m q) →
      ∀ hsubY : cube y (p.S.r n * 3 ^ i) ⊆ cube (0 : PDE.Vec d) ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i)),
      ∀ᵐ u ∂P, IsCoarseGrainedMatrix (cube y (p.S.r n * 3 ^ i))
        (tileCoeff p run n y (p.S.r n * 3 ^ i) (realize a bs u))
        (coarseGrainedMatrix (cube y (p.S.r n * 3 ^ i)) (c u)
          (IsCGData.restrict_domain (hc u) (Foundations.PoincareForms.isOpen_cube _ _) hsubY)) := by
    rintro y ⟨q, rfl⟩ hsubY
    filter_upwards [hceq] with u hu
    exact isCoarseGrainedMatrix_congr_ae' (c := c u)
      (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
      (Filter.Eventually.of_forall fun x hx =>
        (congrFun hu x).trans (gluedTileCoeff_eqOn _ hdisj _ q hx))
      (coarseGrainedMatrix_spec _).1
  have hA₀ : ∀ᵐ u ∂P, IsCoarseGrainedMatrix (cube (0 : PDE.Vec d) (p.S.r n * 3 ^ i))
      (tileCoeff p run n 0 (p.S.r n * 3 ^ i) (realize a bs u))
      (tileFunctional (p.S.r n * 3 ^ i) (tileDatum p run n 0 (p.S.r n * 3 ^ i) (realize a bs u))) := by
    filter_upwards [hReal] with u hu
    have h := isCGData_cubeCoeff_of_induction hRun hInd hL1 hu 0 (p.S.r n * 3 ^ i)
    have e := tileCG_eq_functional hRun hInd hL1 hu hRpos 0 (coarseGrainedMatrix_spec h).1
    rw [← e]
    exact (coarseGrainedMatrix_spec h).1
  have hInt₀ := tileCG_integrable hRun hInd hL1 hwidth hlocal hpend hEnv hReal hσn hB0 hB hRpos 0 hA₀
  have hshift : ∀ (y : PDE.Vec d) (hsubY : cube y (p.S.r n * 3 ^ i) ⊆
      cube (0 : PDE.Vec d) ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i))),
      (∃ q, y = childCenter 0 (p.S.r n * 3 ^ i) m q) → (∃ w, y = latticePoint w) →
      expectedMatrix (fun u => coarseGrainedMatrix (cube y (p.S.r n * 3 ^ i)) (c u)
        (IsCGData.restrict_domain (hc u) (Foundations.PoincareForms.isOpen_cube _ _) hsubY)) P =
      expectedMatrix (fun u => tileFunctional (p.S.r n * 3 ^ i)
        (tileDatum p run n 0 (p.S.r n * 3 ^ i) (realize a bs u))) P := by
    intro y hsubY hq ⟨w, hw⟩
    have hA := hBspecY y hq hsubY
    subst hw
    exact tileCG_expected_shift hRun hInd hL1 hwidth hlocal hpend hEnv hSt hReal hRpos w hA hA₀
  have hzc : ∀ q, childCenter (0 : PDE.Vec d) (p.S.r n * 3 ^ i) m q =
      latticePoint (DriftLimit.tileCenter 0 (p.S.m n + i) m q) := fun q => by
    rw [hRJ]; exact Proofs.Contraction.childCenter_zero_pow _ m q
  have hexpB : ∀ q, expectedMatrix (fun u => coarseGrainedMatrix
      (cube (childCenter 0 (p.S.r n * 3 ^ i) m q) (p.S.r n * 3 ^ i)) (c u)
      (IsCGData.restrict_domain (hc u) (Foundations.PoincareForms.isOpen_cube _ _) (hsub3 q))) P =
      expectedMatrix (fun u => tileFunctional (p.S.r n * 3 ^ i)
        (tileDatum p run n 0 (p.S.r n * 3 ^ i) (realize a bs u))) P :=
    fun q => hshift _ (hsub3 q) ⟨q, rfl⟩ ⟨_, hzc q⟩
  refine (fun hres => ?final) (key c hc ?hlaw ?hind ?hIW ?hIR ?hOW ?hOR ?hObs ?hCur hsmall)
  case hlaw =>
    exact fun q => identDistrib_gluedField_datum ω₀ hRun hInd hL1 hwidth hlocal hpend hEnv hSt hReal
      hRJ m q _
  case hind =>
    intro q q' hs
    exact indepFun_gluedField_datum ω₀ hRun hInd hL1 hwidth hlocal hpend (hSc (p.S.m n)).1 hReal
      hRge m q q' hs
  case hIW => exact hIntW
  case hIR =>
    exact tileCG_integrable hRun hInd hL1 hwidth hlocal hpend hEnv hReal hσn hB0 hB hRpos
      (childCenter 0 (p.S.r n * 3 ^ i) m (fun _ => ⟨0, by omega⟩))
      (hBspecY _ ⟨_, rfl⟩ (hsub3 _))
  case hOW =>
    intro O hO
    exact gConj (fun ω => hCGraw3 ω.1 ω.2) hAWspec hIntW hO
  case hOR =>
    intro O hO
    exact (congrArg (fun M => diagBlock Oᵀ * M * diagBlock O)
      (hexpB (fun _ => ⟨0, by omega⟩))).trans
      ((tileCG_expected_conj hRun hInd hL1 hwidth hlocal hpend hEnv hSy hReal hRpos hA₀ hInt₀ hO).trans
        (hexpB (fun _ => ⟨0, by omega⟩)).symm)
  case hObs =>
    intro u
    obtain ⟨ω', hω', e⟩ := hcu u
    obtain ⟨Bs, hBs, -, hNear0, hrad, hcov1, hcov2⟩ := hObsAt ω' hω'
    have hNear : IsNearIdentityOff p.K.cEff (cube (0 : PDE.Vec d) ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i)))
        (obstacleSet Bs) (c u) := by
      rw [e]; exact hNear0
    have hℓ : 0 < (3 : ℝ) ^ k * (p.S.r n * 3 ^ i) := by positivity
    have hbe (x : PDE.Vec d) (r : ℝ) (hr : 0 < r) : euclideanBall x r = eBall x r := by
      ext y; exact mem_euclideanBall_iff_vecEuclideanNorm_lt hr
    refine ⟨Bs, ⟨p, n, hBs⟩, ?_⟩
    let K := obstacleSet Bs
    let U₂ := eBall (0 : PDE.Vec d) (((3 : ℝ) ^ k * (p.S.r n * 3 ^ i)) / 8)
    let U₁ := eBall (0 : PDE.Vec d) (((3 : ℝ) ^ k * (p.S.r n * 3 ^ i)) / 10)
    have hKm : MeasurableSet K := isClosed_closure.measurableSet
    have hWm : MeasurableSet (cube (0 : PDE.Vec d) ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i))) :=
      (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    have hvol1 : volume.real (U₁ ∩ ⋃ β ∈ {β ∈ Bs | (closure (eBall β.center β.radius) ∩ U₂).Nonempty},
        eBall β.center (1.5 * β.radius)) ≤
        (∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) * volume.real U₁ := by
      refine le_trans (measureReal_mono ?_ (ne_top_of_le_ne_top (volume_eBall_ne_top _ _)
        (measure_mono inter_subset_left))) hcov1
      exact inter_subset_inter_right _ (iUnion₂_mono' fun β hβ => ⟨β, hβ.1, subset_rfl⟩)
    refine ⟨?_, fun β hβ _ => hrad β hβ, hvol1, ?_, ?_⟩
    · have h1 := (ae_restrict_iff' (hWm.diff hKm)).mp hNear.2.2.2
      refine (ae_restrict_iff' hWm).mpr (h1.mono fun x hx hxW hxK => hx ⟨hxW, hxK⟩)
    · have h16 : (1.6 : ℝ) * ((3 ^ k * (p.S.r n * 3 ^ i)) / 16) =
          (3 ^ k * (p.S.r n * 3 ^ i)) / 10 := by ring
      rw [h16, hbe _ _ (by positivity), hbe _ _ (by positivity)]
      exact hcov2
    · intro v hv
      exact hharm p (hstand p.E p.η p.Lam) n Bs hBs 0 _ _ t (c u) hℓ hf0 hθ1 hNear
        (fun β hβ _ => hrad β hβ) hvol1 v hv
  case hCur =>
    intro u q a
    obtain ⟨ω', hω', e⟩ := hcu u
    obtain ⟨J, hJ, hJb⟩ := hFlux run n hRun hInd ω' hω' (childCenter 0 (p.S.r n * 3 ^ i) m q)
      (p.S.r n * 3 ^ i) hRpos hRge a
    refine ⟨J, hJ, le_trans (le_of_eq ?_) (hJb.trans ?_)⟩
    · apply setAverage_congr_fun (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
      refine Filter.Eventually.of_forall fun x hx => ?_
      have hmem : childCenter 0 (p.S.r n * 3 ^ i) m q + x ∈
          cube (childCenter 0 (p.S.r n * 3 ^ i) m q) (p.S.r n * 3 ^ i) := by
        simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, Pi.add_apply,
          Pi.zero_apply] at hx ⊢
        exact fun j => ⟨by linarith only [(hx j).1], by linarith only [(hx j).2]⟩
      have h1 := gluedTileCoeff_eqOn (p := p) (run := run) (n := n)
        (childCenter 0 (p.S.r n * 3 ^ i) m) hdisj ω' q hmem
      show vecEuclideanNorm (ellipticNormalizer (c u _) *ᵥ J x - a) ^ 2 = _
      rw [e, h1]; rfl
    · exact mul_le_mul_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hf0) _) (sq_nonneg _)
  case final =>
    obtain ⟨aW', bW', mW', aR', bR', mR', hW', hR', hineq⟩ := hres
    have hz : latticePoint (0 : Fin d → ℤ) = (0 : PDE.Vec d) := funext fun _ => Int.cast_zero
    have hWL : p.S.r n * 3 ^ (i + k) = (3 : ℝ) ^ k * (p.S.r n * 3 ^ i) := by
      rw [pow_add]; ring
    refine ⟨c, 0, aW', bW', mW', aR', bR', mR', ?_, ?_, ?_, ?_⟩
    · filter_upwards [hceq] with u hu j
      intro x hx
      exact (congrFun hu x).trans (gluedTileCoeff_eqOn _ hdisj _ j hx)
    · rw [hWL]
      exact ⟨fun u => coarseGrainedMatrix (cube 0 ((3 : ℝ) ^ k * (p.S.r n * 3 ^ i))) (c u) (hc u),
        Filter.Eventually.of_forall fun u => (coarseGrainedMatrix_spec (hc u)).1, hIntW, hW'.symm⟩
    · rw [hz]
      refine ⟨fun u => tileFunctional (p.S.r n * 3 ^ i)
        (tileDatum p run n 0 (p.S.r n * 3 ^ i) (realize a bs u)), hA₀, hInt₀, ?_⟩
      exact ((hexpB (fun _ => ⟨0, by omega⟩)).symm.trans hR').symm
    · rw [← ht]
      exact hineq

end IsotropicDrift.Construction

end
