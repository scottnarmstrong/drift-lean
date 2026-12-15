/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CellStripBound
public import IsotropicDrift.Foundations.ConstitutiveCore.StripGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.CubeBracket
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentSolution
import IsotropicDrift.Foundations.ConstitutiveCore.FaceEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.Pairing
import IsotropicDrift.Foundations.ConstitutiveCore.Residual
import IsotropicDrift.Foundations.ConstitutiveCore.SourceTerm
import IsotropicDrift.Foundations.ConstitutiveCore.TestGradient
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
import IsotropicDrift.Foundations.Deficit.FieldResponse
import PDEFoundation.Ambient.EllipticNormalization

/-!
# Signed mean on one retained cube

Combine the minimizer's residual, the saturated face strip, and the
source pairing (Section 11).
-/

public section

open Filter MeasureTheory Set Matrix PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

private theorem uStar_le_of_subset {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S N H) {A B : Set (Vec d)} (hAB : A ⊆ B) :
    uStar H A ≤ uStar H B := by
  let S := {r | ∃ β ∈ H, r = cRad d * β.radius ∧ (eBall β.center (10 * r) ∩ A).Nonempty}
  change sSup S ≤ _
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Real.sSup_empty]
    exact uStar_nonneg hH
  · refine csSup_le h ?_
    rintro r ⟨β, hβ, rfl, ⟨x, hB, hA⟩⟩
    exact expanded_radius_le_uStar hH hβ ⟨x, hB, hAB hA⟩

private theorem mul_three_terms_le {a b c L X u v w C K S : ℝ} (hL : 1 ≤ L) (hX : 0 ≤ X)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hC : 2 ≤ C) (hK : K ≤ C) (hS : S ≤ C)
    (ha : a ≤ 2 * X * u) (hb : b ≤ K * L * X * v) (hc : c ≤ S * L * X * w) :
    a + b + c ≤ C * L * X * (u + v + w) := by
  have hCL : C ≤ C * L := le_mul_of_one_le_right (by linarith only [hC]) hL
  have ha' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC.trans hCL) hX) hu
  have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (zero_le_one.trans hL)) hX) hv
  have hc' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hS (zero_le_one.trans hL)) hX) hw
  exact (add_le_add (add_le_add (ha.trans ha') (hb.trans hb')) (hc.trans hc')).trans_eq (by ring)

/-- The coordinate signed-mean estimate for each retained cube. Its
strip contribution is on the widened strip of Section 11; its source term
is precisely the source length in Section 11. -/
theorem exists_constitutive_cell_estimate (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {κ : KitConstants d} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {kit : Kit d},
      κ.Standing p → FillIISpec κ p kit.fillComp → FlatSpec κ kit.currentRep →
      IsAdmissibleHierarchy p.S N H →
      ∀ {g : ℝ}, 0 ≤ g → g ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ g * (cRad d * γ.radius)) →
      (∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
        closedEBall β.center (0.51 * (cRad d * β.radius))) →
      ∀ (xU xQ : Vec d) (LU l σ lam eps : ℝ), 0 < LU → 0 < l →
        1 / 2 ≤ σ → σ ≤ 2 → 0 < lam → lam ≤ 1 → 0 ≤ eps → eps ≤ 1 →
      let U := cube xU LU
      let Q := cube xQ l
      let u := uStar H U
      22 * u < l →
      Q ⊆ U → (∀ x ∈ Q, ∀ y ∈ frontier U, 2 * l ≤ dist x y) →
      ∀ (c : Vec d → Mat d) (F : Vec d → ℝ),
      (∀ᵐ x ∂volume.restrict Q, ∀ v : Vec d,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v)) →
      ExcessAtMost Q (fun x => (faceModified p.K H Q σ c x).transpose) σ eps →
      (∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), OpNormLe (c x - 1) (2 * p.K.cEff)) →
      ∀ G V W : H1Function U,
      IsW10pIn 2 U (V - G).toFun (V - G).grad →
      W.toFun = (fun x => G x + cutFill kit H U (fun y => V y - G y) x) →
      W.grad =ᵐ[volume.restrict (U ∩ fillBalls H 3.20)] 0 →
      VecMemLp 2 U (fun x => matVecMul (c x) (V.grad x)) →
      MemLp F 2 (volume.restrict U) →
      (∀ φ : H10Function U,
        ∫ x in U, vecDot (matVecMul (c x) (V.grad x)) (φ.grad x) = ∫ x in U, F x * φ x) →
      (∀ᵐ x ∂volume.restrict U, 0 ≤ vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) →
      ∀ i : Fin d,
      let qhat := constitutiveQhat kit H U (fun x => matVecMul (c x) (V.grad x)) F
      let μ := constitutiveDensity u c V.grad G.grad F
      let Mplus := U ∩ faceStrip Q ((p.K.rSep + 4) * u + 21 * u)
      |∫ x in Q, vecDot (basisVec i) (qhat x - σ • W.grad x)| ≤
        C * κ.C ^ (N + 1) * Real.sqrt (volume.real Q) *
          (Real.sqrt eps * Real.sqrt (∫ x in Q, μ x) +
            lam ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ x in Mplus, μ x) +
            (l + u * lam ^ (-(1 / 2 : ℝ))) * (eLpNorm F 2 (volume.restrict Q)).toReal) := by
  obtain ⟨S, hS, hSrc⟩ := exists_source_pairing_le (show 2 ≤ d by omega)
  let K := 16 * (1 + Real.sqrt (1 + 8 * (d : ℝ) ^ 2))
  let C := max 2 (max K (24 * S))
  have hC : 2 ≤ C := le_max_left _ _
  have hKC : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hSC : 24 * S ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, (by norm_num : (0 : ℝ) < 2).trans_le hC, ?_⟩
  intro κ p N H kit hstand hfill hflat hH g hg hg' hgap hsupp xU xQ LU l σ lam eps hLU hl
    hσ hσ' hlam hlam' he he' U Q u hu hQU hdepth c F hflo hexcess hclose G V W hw hW hW₀ hq hF heq
    hpos i qhat density Mplus
  classical
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let a := fun x => (faceModified p.K H Q σ c x).transpose
  let s := (p.K.rSep + 4) * u
  let E := saturateTen H (Q ∩ faceStrip Q s)
  let M := Q ∩ E
  let X := Real.sqrt (volume.real Q)
  let r := lam ^ (-(1 / 2 : ℝ))
  have hU : IsFillWindow U := ⟨PoincareForms.isOpen_cube xU LU, Or.inl ⟨xU, LU, hLU, rfl⟩⟩
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube xU LU).isBoundedDomain.isBounded
  have hQo := PoincareForms.isOpen_cube xQ l
  have hQb := (PoincareForms.isOpenBoundedConvexDomain_cube xQ l).isBoundedDomain.isBounded
  have hfin := finite_labelsInside_fillComponents hH hUb hg hg' hgap
  have hE : IsOpen E := isOpen_saturateTen (hQo.inter (isOpen_biUnion fun _ _ => Metric.isOpen_ball))
  have hMp := saturateTen_subset_faceStrip hH hg hg' hgap hu hQU hdepth (s := s)
  have hEMU : E ⊆ U := hMp.1.trans inter_subset_left
  have hMQ : M ⊆ Q := inter_subset_left
  have hME : M ⊆ E := inter_subset_right
  have hfQ := hF.mono_measure (Measure.restrict_mono_set volume hQU)
  have hQne : Q.Nonempty := ⟨xQ, PoincareForms.center_mem_cube xQ hl⟩
  obtain ⟨h, j, hj, hAvgσ, hAvg, hRes⟩ :=
    exists_constitutive_minimizer hQne hσ hσ' he he' hexcess i
  let e := basisVec i
  let J := fun x => σ • e + j x
  let Dw := fun x => e + h.grad x
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQb.measure_lt_top.ne
  have hDw : MemVectorL2On Q Dw := fun k => (memLp_const (e k)).add (h.gradMemL2 k)
  have hJ : MemVectorL2On Q J := fun k => (memLp_const ((σ • e) k)).add (hj.1 k)
  obtain ⟨_, _, m, L₀, hA⟩ := isCGData_iff_exists_ellipticOn.mp hexcess.1
  obtain ⟨hf₁, hf₂⟩ := faceModified_transpose_energy hH hQU hσ hσ' hlam hlam' hflo hclose
  have hA' : EllipticOn Q a (lam / 2) L₀ := ⟨hA.aestronglyMeasurable, by positivity, hA.bound, hf₁⟩
  have hExt : (vecLpNorm 2 (Q \ fillBalls H 3.20) h.grad).toReal ≤ 6 * X := by
    have hh := test_gradient_bound hA' hQb (E := Q \ fillBalls H 3.20) sdiff_subset
      one_pos le_rfl (hf₂.mono fun _ hx => hx.2) i h hJ hAvg
    simpa only [Real.one_rpow, one_mul] using hh
  have hFull : (vecLpNorm 2 Q h.grad).toReal ≤ r * (6 * X) :=
    test_gradient_bound hA' hQb Subset.rfl hlam hlam' hf₁ i h hJ hAvg
  have huQ := uStar_le_of_subset hH hQU
  have hu₀ : 0 ≤ u := uStar_nonneg hH
  have hSrcQ := hSrc hstand hfill hH hg hg' hgap xQ hl hlam
    (huQ.trans (by linarith only [hu, hu₀])) h
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hExt hFull F hfQ
  let L := κ.C ^ (N + 1)
  have hL : 1 ≤ L := one_le_pow₀ κ.one_le_C
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hr : 0 ≤ r := Real.rpow_nonneg hlam.le _
  have hSource : |∫ x in Q, F x * h.toFun x| ≤ (24 * S) * L * X *
      ((l + u * r) * (eLpNorm F 2 (volume.restrict Q)).toReal) := by
    have hlen : l + uStar H Q * r ≤ l + u * r :=
      add_le_add_right (mul_le_mul_of_nonneg_right huQ hr) l
    have hposL := zero_le_one.trans hL
    have hcoef : (2 * S) * (L + 1) ≤ (4 * S) * L := by
      have hh := mul_le_mul_of_nonneg_left (show L + 1 ≤ 2 * L by linarith only [hL])
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS.le)
      exact hh.trans_eq (by ring)
    have hterm : (2 * S) * (L + 1) * (l + uStar H Q * r) ≤ (4 * S) * L * (l + u * r) :=
      mul_le_mul hcoef hlen (add_nonneg hl.le (mul_nonneg (uStar_nonneg hH) hr))
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hS.le) hposL)
    refine hSrcQ.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hterm (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hX)) ENNReal.toReal_nonneg).trans_eq ?_)
    ring
  obtain ⟨aff, haffg⟩ := exists_h1_linear hQo hQb ((PoincareForms.isOpenBoundedConvexDomain_cube xQ l).convex) e
  let w := aff + h.toH1Function
  have hwa : w.grad = Dw := by rw [H1Function.add_grad, haffg]
  have hweak := constitutiveQhat_weak_and_local_pairing hH hU.1 hUb hsupp hflat hq hF heq
  have hpair := setIntegral_constitutive_pair hQb e σ h (W.restrict hQo hQU)
    (fun k => (hweak.1 k).mono_measure (Measure.restrict_mono_set volume hQU)) hj
    (setIntegral_weak_current_restrict hU.1 hQo hQU hweak.2.1)
  have hsplit := setIntegral_constitutive_bracket_split hstand hfill hH hU hUb hfin hsupp hflat
    G V W hw hW hF hq heq (σ := σ) hQU w (σ • e) hj
  let Int₀ := ∫ x in Q \ M, vecDot (V.grad x) (matVecMul (a x) (Dw x) - J x)
  let Int₁ := ∫ x in M, vecDot (qhat x) (Dw x) - vecDot (J x) (W.grad x)
  let IntF := ∫ x in Q, F x * h.toFun x
  have heqfin : (∫ x in Q, vecDot e (qhat x - σ • W.grad x)) = Int₀ + Int₁ - IntF := by
    rw [hwa] at hsplit
    change (∫ x in Q, vecDot (qhat x) (Dw x) - vecDot (J x) (W.grad x)) = Int₀ + Int₁ at hsplit
    simp only [H1Function.restrict_grad] at hpair
    change (∫ x in Q, vecDot e (qhat x - σ • W.grad x)) =
      (∫ x in Q, vecDot (qhat x) (Dw x) - vecDot (J x) (W.grad x)) - IntF at hpair
    rwa [hsplit] at hpair
  have hstrip := setIntegral_constitutive_strip_le hstand hfill hH hU hUb hfin hsupp hflat
    G V W hw hW hW₀ hq hF heq hclose hpos hE.measurableSet hEMU hMp.2 hMQ hME hlam hlam'
    hA' hQb hDw hJ hAvg hf₂
  let en := fun x => vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
  have hen : IntegrableOn en U := by
    have hEt : en = fun x => vecDot (matVecMul (c x) (V.grad x)) (V.grad x) := by
      funext x
      dsimp only [en]
      rw [vecDot_symmPart_matVecMul, vecDot_comm]
    rw [hEt]
    exact integrableOn_vecDot_of_memVectorL2On hq V.gradMemL2
  have hgI := integrableOn_vecNormSq_of_memVectorL2On G.gradMemL2
  have hfI : IntegrableOn (fun x => u ^ 2 * F x ^ 2) U := hF.integrable_sq.const_mul _
  have hden : IntegrableOn density U := (hen.add hgI).add hfI
  have hden₀ : ∀ᵐ x ∂volume.restrict U, 0 ≤ density x := hpos.mono fun _ hp =>
    add_nonneg (add_nonneg hp (vecNormSq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hde {Y Z : Set (Vec d)} (hYZ : Y ⊆ Z) (hZU : Z ⊆ U) :
      (∫ x in Y, density x) ≤ ∫ x in Z, density x :=
    setIntegral_mono_set (hden.mono_set hZU) (ae_mono (Measure.restrict_mono_set volume hZU) hden₀)
      (Eventually.of_forall hYZ)
  have hEqOn : EqOn (fun x => cgSymmNormSq (a x) (V.grad x)) en (Q \ M) := by
    intro x hx
    dsimp only [en, a]
    rw [cgSymmNormSq, symmPart_transpose_eq,
      faceModified_eq_of_away_from_frontier hH hQU fun y hy => le_of_not_gt fun hd =>
        hx.2 ⟨hx.1, Or.inl ⟨hx.1, mem_iUnion₂.mpr ⟨y, hy, hd⟩⟩⟩]
    rfl
  have hMe : MeasurableSet (Q \ M) := hQo.measurableSet.diff (hQo.inter hE).measurableSet
  have hev : IntegrableOn (fun x => cgSymmNormSq (a x) (V.grad x)) (Q \ M) := by
    refine (hen.mono_set (sdiff_subset.trans hQU)).congr ?_
    filter_upwards [ae_restrict_mem hMe] with x hx
    exact (hEqOn hx).symm
  have hres := setIntegral_minimizer_residual_le hA' hQb sdiff_subset hDw hJ hev he hRes
  rw [setIntegral_congr_fun hMe hEqOn] at hres
  have hEn : (∫ x in Q \ M, en x) ≤ ∫ x in Q, density x := by
    refine (setIntegral_mono_set (hen.mono_set hQU)
      (ae_mono (Measure.restrict_mono_set volume hQU) hpos) (Eventually.of_forall sdiff_subset)).trans ?_
    exact integral_mono (hen.mono_set hQU) (hden.mono_set hQU) fun _ =>
      (le_add_of_nonneg_right (vecNormSq_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h₀ : |Int₀| ≤ 2 * X * (Real.sqrt eps * Real.sqrt (∫ x in Q, density x)) :=
    (hres.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEn) (by positivity))).trans_eq (by ring)
  have h₁ : |Int₁| ≤ K * L * X * (r * Real.sqrt (∫ x in Mplus, density x)) := by
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hde hMp.1 inter_subset_left))
      (show 0 ≤ K * L * r * X from by dsimp only [K]; positivity)
    exact (hstrip.trans hh).trans_eq (by ring)
  rw [heqfin]
  refine ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
  exact mul_three_terms_le hL hX
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg hr (Real.sqrt_nonneg _))
    (mul_nonneg (add_nonneg hl.le (mul_nonneg hu₀ hr)) ENNReal.toReal_nonneg)
    hC hKC hSC h₀ h₁ hSource

end IsotropicDrift.Foundations.ConstitutiveCore
