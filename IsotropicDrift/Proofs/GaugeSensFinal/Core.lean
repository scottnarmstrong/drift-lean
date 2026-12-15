/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensFinal.CrossDecomp
public import IsotropicDrift.Proofs.GaugeSensFinal.CrossEqs
public import IsotropicDrift.Proofs.GaugeSensFinal.FarTerm
public import IsotropicDrift.Proofs.GaugeSensFinal.DualTerm
public import IsotropicDrift.Proofs.GaugeSensFinal.CoreArith
public import IsotropicDrift.Proofs.GaugeSensFinal.CoreHelpers
public import IsotropicDrift.Proofs.GaugeSensFinal.EnergyL2
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.KitFill
import IsotropicDrift.Foundations.GaugeSens.GaugeCompactSupport
import IsotropicDrift.Foundations.GaugeSens.EnergyBound
import IsotropicDrift.Foundations.GaugeSens.Exteriors
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import PDEFoundation.Measure.VectorForcingZeroExtension

/-!
# The gauge sensitivity lemma for fixed kit constants

The paper, Section 12 (Lemma `l.S`). For fixed kit constants `κ`, a fill
specification and parameters satisfying the standing assumptions, the conclusion `e.lemmaS`
holds with the dimensional constant `c₀ = 48 (1 + C_S) C` in place of `Λ_n^{1/(n+1)}`.
-/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal Topology NNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`l.S` for fixed kit constants.** The base `c₀` depends only on `d` and the kit constants. -/
theorem gauge_core (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧
    ∀ {P : ConstructionParams d}
      {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
      {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d},
    FillISpec κ P Φ L Ls → κ.Standing P →
    (∀ (n : ℕ) (I : Set (Label d)) (Ω : Set (Vec d)), FillHypI P n I Ω → FillMeas L Ls I Ω) →
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy P.S n H →
    ∀ (x₀ : PDE.Vec d) (R σ : ℝ), 0 < R → 0 < σ →
    ∀ F : Set (PDE.Vec d), IsClosed F → F ⊆ closure (cube x₀ R) →
    ∀ aplus aminus : PDE.Vec d → PDE.Mat d,
      IsCGData (cube x₀ R) aplus → IsCGData (cube x₀ R) aminus →
    ∀ Im Iu : Finset (Label d), (Im : Set (Label d)) ⊆ H → (Iu : Set (Label d)) ⊆ H →
    -- (S1)
    (∀ β ∈ Im, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ F ∩ cube x₀ R) →
    (∀ β ∈ Iu, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ cube x₀ R \ F) →
    -- (S2)
    ∀ (M : ℝ) (Kplus Kminus : Set (PDE.Vec d)), 1 ≤ M → IsClosed Kplus → IsClosed Kminus →
      Kplus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
        closedEBall β.center (6 * (cRad d * β.radius))) →
      Kminus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
        closedEBall β.center (6 * (cRad d * β.radius))) →
    ∀ Aplus Aminus : Mat2 d, IsCoarseGrainedMatrix (cube x₀ R) aplus Aplus →
      IsCoarseGrainedMatrix (cube x₀ R) aminus Aminus →
      LoewnerLE Aplus (M • bSigma σ) → LoewnerLE Aminus (M • bSigma σ) →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kplus), matOpNorm (aplus x) ≤ 2) →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kminus), matOpNorm (aminus x) ≤ 2) →
      (∀ (c : PDE.Vec d → PDE.Mat d) (Kc : Set (PDE.Vec d)),
        (c = aplus ∧ Kc = Kplus) ∨ (c = aminus ∧ Kc = Kminus) →
        ∀ (p q : PDE.Vec d) (u v : PDE.H1Function (cube x₀ R)),
          IsCGPotentials (cube x₀ R) c p q u v →
          avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (cube x₀ R) ((cube x₀ R \ Kc).indicator fun x =>
              Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x) +
                PDE.vecNormSq (u.grad x + v.grad x) +
                PDE.vecNormSq (PDE.matVecMul (c x) (u.grad x) -
                  PDE.matVecMul (c x).transpose (v.grad x)))) ≤
            ENNReal.ofReal (M * Real.sqrt (loadEnergy σ p q))) →
    -- (S3)
    ∀ lamStar : ℝ, 0 < lamStar → lamStar ≤ 1 →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ F), ∀ ξ : PDE.Vec d,
        lamStar * PDE.vecNormSq ξ ≤
            PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aplus x)) ξ) ∧
          lamStar * PDE.vecNormSq ξ ≤
            PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aminus x)) ξ)) →
    ∀ (χ : PDE.Vec d → ℝ) (Dχ : PDE.Vec d → PDE.Vec d) (j : PDE.Vec d → PDE.Mat d)
      (Dj : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
      IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) χ Dχ →
      (∀ i k, IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) (fun x => j x i k) (Dj i k)) →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ F),
        0 < χ x ∧ (j x).transpose = -j x ∧ aplus x = χ x • aminus x - j x) →
    ∀ G : PDE.Vec d → PDE.Vec d,
      (G = fun x k => PDE.matVecMul (aminus x).transpose (Dχ x) k - ∑ i, Dj i k x i) →
      MemLp (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ) (volume.restrict (cube x₀ R \ F)) →
      MemLp (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
        (volume.restrict (cube x₀ R \ F)) →
    -- conclusion `e.lemmaS`
    ∀ p q : PDE.Vec d,
      ENNReal.ofReal |dotProduct (vec2 p q) (Matrix.mulVec (Aplus - Aminus) (vec2 p q))| ≤
        ENNReal.ofReal (c₀ ^ (n + 1) * M ^ 2 * loadEnergy σ p q) *
          (ENNReal.ofReal
              (((volume F).toReal / (volume (cube x₀ R)).toReal) ^ (1 - 1 / (2 * (d : ℝ)))) +
            avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) (cube x₀ R)
              (((cube x₀ R \ F) \ ⋃ β ∈ Iu,
                  closedEBall β.center (6 * (cRad d * β.radius))).indicator
                fun x => matOpNorm (aplus x - aminus x)) +
            ENNReal.ofReal lamStar⁻¹ *
              (eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ)
                  (volume.restrict (cube x₀ R \ F)) +
                eLpNorm (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
                  (volume.restrict (cube x₀ R \ F)))) := by
  obtain ⟨Cs, hCs⟩ := dual_term_bound hd
  refine ⟨48 * (1 + (Cs : ℝ)) * κ.C, ?_, ?_⟩
  · nlinarith only [κ.one_le_C, Cs.coe_nonneg]
  intro P Φ L Ls hspec hst hmeasAll n H hH x₀ R σ hR hσ F hF hFQ aplus aminus hap ham Im Iu hIm hIu
    hS1m hS1u M Kplus Kminus hM hKp hKm hKpS hKmS Aplus Aminus hAp hAm hLp hLm hbp hbm hpot
    lamStar hlam hlam1 hell χ Dχ j Dj hχ hj hrel G hG hGd hGdχ p q
  have hQo : IsOpen (cube x₀ R) := Foundations.PoincareForms.isOpen_cube x₀ R
  have hQ : MeasurableSet (cube x₀ R) := hQo.measurableSet
  have hQ0 : volume (cube x₀ R) ≠ 0 := (Foundations.PoincareForms.volume_cube_pos x₀ hR).ne'
  have hfin : volume (cube x₀ R) ≠ ⊤ := (Foundations.PoincareForms.volume_cube_lt_top x₀ hR).ne
  have hFm : MeasurableSet F := hF.measurableSet
  have hFfin : volume F ≠ ⊤ :=
    ((measure_mono hFQ).trans_lt (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube x₀ R
      ).isBoundedDomain.isBounded.closure.measure_lt_top).ne
  have hD : MeasurableSet (cube x₀ R \ F) := hQ.diff hFm
  have hDo : IsOpen (cube x₀ R \ F) := hQo.sdiff hF
  have hDQ : cube x₀ R \ F ⊆ cube x₀ R := sdiff_subset
  obtain ⟨hclm, hclu, hflatE, hmE⟩ :=
    Foundations.GaugeSens.marked_unmarked_exteriors hd Im Iu hS1m hS1u hKpS hKmS
  have hfb : ∀ (I : Finset (Label d)) (c : ℝ), fillBalls (↑I : Set (Label d)) c =
      ⋃ β ∈ I, eBall β.center (c * (cRad d * β.radius)) := fun I c => by
    ext x; simp [fillBalls]
  have hclm' : closure (fillBalls (↑Im : Set (Label d)) 9) ⊆ cube x₀ R ∩ F := by
    rw [hfb]; exact hclm.trans (inter_comm _ _).subset
  have hclu' : closure (fillBalls (↑Iu : Set (Label d)) 9) ⊆ cube x₀ R \ F := by
    rw [hfb]; exact hclu
  have hFillIm : FillHypI P n (↑Im : Set (Label d)) (cube x₀ R) :=
    ⟨Finset.finite_toSet Im, ⟨H, hH, hIm⟩, ⟨x₀, R, hR, rfl⟩, hclm'.trans inter_subset_left⟩
  have hFillIu : FillHypI P n (↑Iu : Set (Label d)) (cube x₀ R) :=
    ⟨Finset.finite_toSet Iu, ⟨H, hH, hIu⟩, ⟨x₀, R, hR, rfl⟩, hclu'.trans hDQ⟩
  have hmIm := hmeasAll n _ _ hFillIm
  have hmIu := hmeasAll n _ _ hFillIu
  have hposm : ∀ β ∈ (↑Im : Set (Label d)), 0 < β.radius := fun β hβ => (hH.1.1 β (hIm hβ)).1
  have hposu : ∀ β ∈ (↑Iu : Set (Label d)), 0 < β.radius := fun β hβ => (hH.1.1 β (hIu hβ)).1
  -- the potentials, the cross identity and the splitting
  obtain ⟨up, vp, um, vm, φp, φm, ψp, ψm, gp, gm, kp, km, hpotp, hpotm, hequp, hequm, hgp, hgm,
    hkp, hkm, hrp, hrm, hfp, hfm, hkp', hkm', hcross⟩ :=
    exists_filled_cross_eqs hd hspec hst hR hFillIm hmIm hap ham hAp hAm p q
  have hDP : 0 ≤ loadEnergy σ p q := by
    change 0 ≤ Sum.elim p q ⬝ᵥ (Foundations.bSigma σ *ᵥ Sum.elim p q)
    rw [Foundations.dotProduct_bSigma_mulVec]
    exact add_nonneg (mul_nonneg hσ.le (vecNormSq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hσ.le) (vecNormSq_nonneg _))
  have hΛ : 0 ≤ M * Real.sqrt (loadEnergy σ p q) :=
    mul_nonneg (zero_le_one.trans hM) (Real.sqrt_nonneg _)
  have S2p := hpot aplus Kplus (Or.inl ⟨rfl, rfl⟩) p q up vp hpotp
  have S2m := hpot aminus Kminus (Or.inr ⟨rfl, rfl⟩) p q um vm hpotm
  have hEE : ∀ᵐ x ∂volume, x ∈ (cube x₀ R ∩ F) \ fillBalls (↑Im : Set (Label d)) 6 →
      x ∈ cube x₀ R \ Kplus ∧ x ∈ cube x₀ R \ Kminus := by
    filter_upwards [hmE] with x hx hxS
    rw [hfb] at hxS
    exact hx hxS
  have hfar := far_term_bound hd hspec hst hQ hQ0 hfin hFillIm hposm hmIm hFm hFfin hclm' hap ham
    hKp.measurableSet hKm.measurableSet hEE hbp hbm up vp um vm φp φm ψp ψm gp gm kp km hgp hgm
    hrp hrm hfp hfm hkp' hkm' hΛ S2p S2m
  have hdec := cross_decomp hd hspec hst hFillIm hposm hmIm hFm (hclm'.trans inter_subset_right)
    hap ham hgp hgm hkp hkm hrp hrm hfp hfm hkp' hkm' hcross
  -- the gauge identities
  subst hG
  have hwk := fun (φ : H10Function (cube x₀ R)) (K : Set (Vec d)) (hK : IsCompact K) (hKD : K ⊆ _)
      (hφ : ∀ᵐ x ∂volume.restrict (cube x₀ R), x ∉ K → φ.toFun x = 0) =>
    Foundations.GaugeSens.gauge_sensitivity_weak_identities_of_ae_compact_support hd hDo hDQ hap ham
      hlam hell hχ hj hrel up um hequp hequm φ hK hKD hφ
  have hχpos : ∀ᵐ x ∂volume.restrict (cube x₀ R \ F), 0 < χ x := hrel.mono fun x h => h.1
  obtain ⟨-, -, μp, Mp, hep⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp hap
  obtain ⟨-, -, μm, Mm, hem⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp ham
  have hBm : AEStronglyMeasurable (fun x => aplus x - aminus x) (volume.restrict (cube x₀ R)) :=
    hep.aestronglyMeasurable.sub hem.aestronglyMeasurable
  have hBb : ∀ᵐ x ∂volume.restrict (cube x₀ R), matOpNorm (aplus x - aminus x) ≤ max (Mp + Mm) 0 := by
    filter_upwards [hep.bound, hem.bound] with x h1 h2
    exact matOpNorm_le_max_of_bound (norm_matVecMul_sub_le h1 h2)
  have hDfl : MeasurableSet ((cube x₀ R \ F) \ ⋃ β ∈ Iu,
      closedEBall β.center (6 * (cRad d * β.radius))) :=
    hD.diff (isClosed_biUnion_finset fun β _ =>
      isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  have hflat := flat_ae_eq hd (cube x₀ R \ F) Iu
  -- energy bounds
  have hellp : ∀ᵐ x ∂volume.restrict (cube x₀ R \ F), ∀ ξ : Vec d,
      lamStar * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aplus x)) ξ) :=
    hell.mono fun x h ξ => (h ξ).1
  have hellm : ∀ᵐ x ∂volume.restrict (cube x₀ R \ F), ∀ ξ : Vec d,
      lamStar * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aminus x)) ξ) :=
    hell.mono fun x h ξ => (h ξ).2
  obtain ⟨Nup, Nvp⟩ := eLpNorm_grad_le_of_energy hDQ up vp
    (Foundations.GaugeSens.setIntegral_potential_normSq_le hap hDQ hAp hLp hlam hellp hpotp)
  obtain ⟨Num, Nvm⟩ := eLpNorm_grad_le_of_energy hDQ um vm
    (Foundations.GaugeSens.setIntegral_potential_normSq_le ham hDQ hAm hLm hlam hellm hpotm)
  -- the gradient bounds on `D₀^♭`
  have hSEp : ∀ᵐ x ∂volume.restrict (cube x₀ R), x ∈ ((cube x₀ R \ F) \ ⋃ β ∈ Iu,
      closedEBall β.center (6 * (cRad d * β.radius))) → x ∈ cube x₀ R \ Kplus :=
    ae_of_all _ fun x hx => (hflatE hx).1
  have hSEm : ∀ᵐ x ∂volume.restrict (cube x₀ R), x ∈ ((cube x₀ R \ F) \ ⋃ β ∈ Iu,
      closedEBall β.center (6 * (cRad d * β.radius))) → x ∈ cube x₀ R \ Kminus :=
    ae_of_all _ fun x hx => (hflatE hx).2
  have hLup := avg_indicator_le_of_mixMag (c := aplus) (u := up) (v := vp) up.gradMemL2 hDfl hSEp
    (Eventually.of_forall fun x => (vecEuclideanNorm_le_mixMag aplus up vp x).1) S2p
  have hLvp := avg_indicator_le_of_mixMag (c := aplus) (u := up) (v := vp) vp.gradMemL2 hDfl hSEp
    (Eventually.of_forall fun x => (vecEuclideanNorm_le_mixMag aplus up vp x).2) S2p
  have hLum := avg_indicator_le_of_mixMag (c := aminus) (u := um) (v := vm) um.gradMemL2 hDfl hSEm
    (Eventually.of_forall fun x => (vecEuclideanNorm_le_mixMag aminus um vm x).1) S2m
  have hLvm := avg_indicator_le_of_mixMag (c := aminus) (u := um) (v := vm) vm.gradMemL2 hDfl hSEm
    (Eventually.of_forall fun x => (vecEuclideanNorm_le_mixMag aminus um vm x).2) S2m
  rw [vecEuclideanNorm_indicator] at hLup hLvp hLum hLvm
  -- the two mixed terms
  have hdual1 := hCs hspec hst hFillIu hposu hQ hQ0 hfin hmIu hD hDQ hclu' hDfl sdiff_subset hflat
    up vm (fun x => aplus x - aminus x) (fun x i => _ / χ x) hBm hBb
    (hGdχ.ae_eq (vecEuclideanNorm_div_ae hχpos).symm)
    (fun φ K hK hKD hφ => (hwk φ K hK hKD hφ).2) hLup hLvm Nup Nvm
  have hdual2 := hCs hspec hst hFillIu hposu hQ hQ0 hfin hmIu hD hDQ hclu' hDfl sdiff_subset hflat
    um vp (fun x => aplus x - aminus x) _ hBm hBb hGd
    (fun φ K hK hKD hφ => (hwk φ K hK hKD hφ).1) hLum hLvp Num Nvp
  have hvQ : (volume (cube x₀ R))⁻¹ = (ENNReal.ofReal (volume.real (cube x₀ R)))⁻¹ := by
    rw [measureReal_def, ENNReal.ofReal_toReal hfin]
  rw [hvQ, eLpNorm_congr_ae (vecEuclideanNorm_div_ae hχpos)] at hdual1
  rw [hvQ] at hdual2
  have hV : 0 < volume.real (cube x₀ R) := ENNReal.toReal_pos hQ0 hfin
  have hK1 : 1 ≤ κ.C ^ (n + 1) := one_le_pow₀ κ.one_le_C
  have hCn : 48 * (1 + (Cs : ℝ)) * κ.C ^ (n + 1) ≤ (48 * (1 + (Cs : ℝ)) * κ.C) ^ (n + 1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by nlinarith only [Cs.coe_nonneg]) (Nat.succ_ne_zero n))
      (pow_nonneg (zero_le_one.trans κ.one_le_C) _)
  refine le_trans ?_ (core_arith hV Cs hK1 hM hlam hlam1 hDP hCn _ _ _ _ _ _ _ hfar hdual1 hdual2)
  rw [hdec]
  exact ofReal_abs_split _ _ _ _

end IsotropicDrift.Construction

end
