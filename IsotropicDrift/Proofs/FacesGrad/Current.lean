/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import PDEFoundation.Ambient.EllipticNormalization
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Scaling.Affine
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Faces.Trial
import IsotropicDrift.Proofs.FacesGrad.CurrentEstimate
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Measure.AffineVolume

/-! # The centered trial current for the contraction claim

The face trial at load (0,q) and the coverage bound of Lemma l.hierarchy(c)
give the normalizer-weighted current estimate in Section 10.
-/

public section

open MeasureTheory Set Matrix PDE
open scoped ENNReal Pointwise

namespace IsotropicDrift.Construction

open Foundations PoincareForms

variable {d : ℕ}

private theorem fillBalls_subset_cube {K : DimensionalConstants d} {n : ℕ}
    {H I : Set (Label d)} (hH : IsHierarchy n H) (hI : I ⊆ H)
    {z : Vec d} {R : ℝ} (hdet : ∀ β ∈ I, eBall β.center (K.rSep * β.radius) ⊆ cube z R) :
    fillBalls I 7 ⊆ cube z R := by
  intro x hx
  obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
  have hr := (hH.1 β (hI hβ)).1
  apply hdet β hβ
  refine (show vecEuclideanNorm (x - β.center) < _ from hxβ).trans_le ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((show 7 * cRad d ≤ 24 * cRad d by
    linarith only [cRad_pos d]).trans K.rSep_ge) hr.le

private theorem fillBalls_six_subset_seven {n : ℕ} {I : Set (Label d)} (hI : IsHierarchy n I) :
    fillBalls I 6 ⊆ fillBalls I 7 := by
  intro x hx
  obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨β, hβ, (show vecEuclideanNorm (x - β.center) < _ from hxβ).trans_le
    (mul_le_mul_of_nonneg_right (by norm_num) (mul_pos (cRad_pos d) (hI.1 β hβ).1).le)⟩

private theorem radius_power_summable {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (hd : 0 < d) :
    Summable (fun j => S.r j ^ (-((d : ℝ) * K.tau α / 8))) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
  obtain ⟨hsum, _⟩ := Scales.summable_radius_rpow_neg hτ S.one_le_mBase
    (show 0 < (d : ℝ) * K.tau α / 8 by positivity)
  simpa only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent, Scales.radius] using
    (summable_nat_add_iff 2).mpr hsum

private theorem fillBalls_volume_le {K : DimensionalConstants d} {α : ℝ}
    (hd : 3 ≤ d) {S : ScaleParameters K α} {n : ℕ} {H I : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hI : I ⊆ H) {z : Vec d} {R : ℝ} (hR : 0 < R)
    (hscale : S.r n ≤ R) (hUQ : fillBalls I 7 ⊆ cube z R)
    (hcover : ∀ k ≥ 9, S.r k ≤ Real.sqrt d * R →
      coveredFraction H z (Real.sqrt d * R) k ≤
        ENNReal.ofReal (S.r (k - 9) ^ (-((d : ℝ) * K.tau α / 8)))) :
    volume.real (fillBalls I 7) ≤
      ((2 * Real.sqrt d) ^ d * (∑' j, S.r j ^ (-((d : ℝ) * K.tau α / 8)))) *
        volume.real (cube z R) := by
  let s := Real.sqrt d * R
  let B := eBall z s
  let w (j : ℕ) := S.r j ^ (-((d : ℝ) * K.tau α / 8))
  let E (k : ℕ) := B ∩ ⋃ β ∈ {β ∈ H | β.generation = k},
    eBall β.center (6 * cAttach d * (cRad d * β.radius))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsqrt : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hd')
  have hsR : R ≤ s := le_mul_of_one_le_left hR.le hsqrt
  have hs : 0 < s := hR.trans_le hsR
  have hQB : cube z R ⊆ B := by
    intro x hx
    rw [cube_eq_metric_ball z hR, Metric.mem_ball, dist_eq_norm] at hx
    exact (vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - z)).trans_lt
      (mul_lt_mul_of_pos_left (hx.trans (half_lt_self hR)) (zero_lt_one.trans_le hsqrt))
  have hdim : 7 ≤ 6 * cAttach d := by
    have hc : (8 : ℝ) ≤ cRad d := by
      unfold cRad
      linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 12) (n := d)]
    have hi := hc.trans
      ((cRad_lt_mAttach_pow_lt_cAttach hd).1.le.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2.le)
    linarith only [hi]
  have hsub : fillBalls I 7 ⊆ ⋃ k ∈ Finset.Icc 9 n, E k := by
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    obtain ⟨hr, hβlo, hβhi⟩ := hH.1.1 β (hI hβ)
    refine mem_iUnion₂.mpr ⟨β.generation, Finset.mem_Icc.mpr ⟨hβlo, hβhi⟩,
      hQB (hUQ hx), mem_iUnion₂.mpr ⟨β, ⟨hI hβ, rfl⟩, ?_⟩⟩
    exact (show vecEuclideanNorm (x - β.center) < _ from hxβ).trans_le (mul_le_mul_of_nonneg_right hdim (mul_pos (cRad_pos d) hr).le)
  have hE (k : ℕ) (hk : k ∈ Finset.Icc 9 n) :
      volume.real (E k) ≤ w (k - 9) * volume.real B := by
    have hv := hcover k (Finset.mem_Icc.mp hk).1
      (((holeScale_radius_mono S) (Finset.mem_Icc.mp hk).2).trans (hscale.trans hsR))
    change volume (E k) / volume B ≤ ENNReal.ofReal (w (k - 9)) at hv
    have hBt := volume_eBall_ne_top z s
    have hEn := (ENNReal.div_le_iff_le_mul (Or.inl (volume_eBall_pos z hs)) (Or.inl hBt)).mp hv
    have hw : 0 ≤ w (k - 9) := Real.rpow_nonneg (hierarchy_radius_pos S _).le _
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) hEn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw] at ht
  have hsum : ∑ k ∈ Finset.Icc 9 n, volume.real (E k) ≤ (∑' j, w j) * volume.real B := by
    refine (Finset.sum_le_sum hE).trans ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    classical
    let jMap : {k // k ∈ Finset.Icc 9 n} → ℕ := fun k => k.val - 9
    have hinj : Function.Injective jMap := by
      intro i j h
      apply Subtype.ext
      have hi := (Finset.mem_Icc.mp i.property).1
      have hj := (Finset.mem_Icc.mp j.property).1
      change i.val - 9 = j.val - 9 at h
      omega
    let F := (Finset.Icc 9 n).attach.image jMap
    have heq : ∑ k ∈ Finset.Icc 9 n, w (k - 9) = ∑ j ∈ F, w j := by
      rw [Finset.sum_image (fun _ _ _ _ e => hinj e)]
      exact (Finset.sum_attach (Finset.Icc 9 n) (fun k => w (k - 9))).symm
    rw [heq]
    exact (radius_power_summable S (by omega)).sum_le_tsum F
      (fun j _ => Real.rpow_nonneg (hierarchy_radius_pos S j).le _)
  have hBvol : volume.real B ≤ (2 * Real.sqrt d) ^ d * volume.real (cube z R) := by
    have hBsub : B ⊆ cube z (2 * s) := by
      intro x hx
      rw [cube_eq_metric_ball z (by positivity : 0 < 2 * s), Metric.mem_ball, dist_eq_norm,
        mul_div_cancel_left₀ s two_ne_zero]
      exact (norm_le_vecEuclideanNorm (x - z)).trans_lt (show vecEuclideanNorm (x - z) < s from hx)
    have hm := measureReal_mono hBsub (volume_cube_lt_top z (by positivity : 0 < 2 * s)).ne
    unfold Measure.real at hm ⊢
    rw [volume_cube z (by positivity : 0 < 2 * s), ENNReal.toReal_ofReal (by positivity)] at hm
    rw [volume_cube z hR, ENNReal.toReal_ofReal (by positivity), ← mul_pow]
    exact hm.trans_eq (by congr 1; dsimp [s]; ring)
  have hm := (measure_mono hsub).trans (measure_biUnion_finset_le (μ := volume) (Finset.Icc 9 n) E)
  have ht (k : ℕ) (_ : k ∈ Finset.Icc 9 n) : volume (E k) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_eBall_ne_top z s) (measure_mono inter_subset_left)
  have hm' := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr ht) hm
  rw [ENNReal.toReal_sum ht] at hm'
  have hw : 0 ≤ ∑' j, w j := tsum_nonneg fun j => Real.rpow_nonneg (hierarchy_radius_pos S j).le _
  exact hm'.trans (hsum.trans ((mul_le_mul_of_nonneg_left hBvol hw).trans_eq (by ring)))

private theorem affineDomain_cube_one (z w : Vec d) (R : ℝ) :
    Scaling.affineDomain z 1 (cube w R) = cube (w + z) R := by
  ext x
  rw [Scaling.mem_affineDomain_iff one_ne_zero, inv_one, one_smul]
  constructor <;> intro h i hi <;> specialize h i hi <;>
    simp only [Pi.add_apply, Pi.sub_apply] at h ⊢ <;>
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem current_on_centered_cube (z : Vec d) (R : ℝ)
    {g : Vec d → Vec d} (hg : IsSolenoidalZero (cube z R) g) :
    IsSolenoidalZero (cube 0 R) (fun x => g (z + x)) := by
  have he := affineDomain_cube_one z (0 : Vec d) R
  rw [zero_add] at he
  have ht : translateSet z (cube (0 : Vec d) R) = cube z R := by
    simpa only [Scaling.affineDomain, one_smul] using he
  have hmp := measurePreserving_addRight_restrict_translateSet z (cube 0 R)
  rw [ht] at hmp
  have hg' : IsSolenoidalZero (cube 0 R) (fun x => g (x + z)) := by
    refine ⟨fun i => (hg.1 i).comp_measurePreserving hmp, fun ψ => ?_⟩
    let ψ' := Scaling.castH1 he (Scaling.affineH1 ψ z one_pos)
    have hgrad (x : Vec d) : ψ'.grad (x + z) = ψ.grad x := by
      simp only [ψ', Scaling.castH1_grad, Scaling.affineH1_grad, inv_one, one_smul, add_sub_cancel_right]
    have hi := Scaling.setIntegral_comp_affine (U := cube (0 : Vec d) R) z one_pos
      (fun x => vecDot (g x) (ψ'.grad x))
    rw [he, one_pow, inv_one, one_mul, hg.2 ψ'] at hi
    simpa only [one_smul, hgrad] using hi
  simpa only [add_comm z] using hg'

/-- The trial current at load (0,q) satisfies the centered current premise
of the contraction claim, with the contrast squared plus a dimensional
multiple of the hierarchy tail (Section 10). -/
theorem faces_centered_current (hd : 3 ≤ d) :
    ∃ C : ℝ, ForHierarchyScales d fun K α S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (z : Vec d) (R : ℝ), 0 < R → S.r n ≤ R → ∀ IQ ⊆ H,
      (∀ β ∈ IQ, eBall β.center (K.rSep * β.radius) ⊆ cube z R) →
      ∀ ρ : Label d → ℝ, (∀ β ∈ IQ, β.radius ≤ ρ β ∧ ρ β ≤ 2 * cRad d * β.radius) →
      ∀ t₁ t₂ : ℝ, 1.05 ≤ t₁ → t₁ < t₂ → t₂ ≤ 2.50 → 1 / 50 ≤ (t₂ - t₁) / (2 * t₁) →
      ∀ a : Vec d → Mat d,
      IsNearIdentityOff K.cEff (cube z R)
        (closure (fixedObstacle t₁ ((fun β => (⟨β, β.center, ρ β⟩ : LBall d)) '' IQ))) a →
      ∀ q : Vec d, ∃ J : Vec d → Vec d,
        IsSolenoidalZero (cube 0 R) (fun x => J x - q) ∧
        (⨍ x in cube 0 R, vecEuclideanNorm (ellipticNormalizer (a (z + x)) *ᵥ J x - q) ^ 2) ≤
          ((2 * K.cEff) ^ 2 + C * (∑' j, S.r j ^ (-((d : ℝ) * K.tau α / 8)))) *
            vecEuclideanNorm q ^ 2 := by
  obtain ⟨C₀, hTrial⟩ := p_faces_trial hd
  let C₁ := max C₀ 0
  refine ⟨(2 * C₁ + 1) ^ 2 * (2 * Real.sqrt d) ^ d, ?_⟩
  apply (hTrial.and (hierarchy_covered_fraction hd)).mono
  intro K α S ⟨htrial, hcov⟩ n H hH z R hR hscale IQ hIQ hdet ρ hρ t₁ t₂ ht₁ hlt ht₂ hgap a ha q
  let B₁ := closure (fixedObstacle t₁ ((fun β => (⟨β, β.center, ρ β⟩ : LBall d)) '' IQ))
  let U := fillBalls IQ 7
  have hUQ : U ⊆ cube z R := fillBalls_subset_cube hH.1 hIQ hdet
  have hU : MeasurableSet U := by
    exact (isOpen_iUnion fun β => isOpen_iUnion fun hβ : β ∈ IQ =>
      HarnackCore.isOpen_eBall β.center (mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β (hIQ hβ)).1))).measurableSet
  have h67 : fillBalls IQ 6 ⊆ U :=
    fillBalls_six_subset_seven ⟨fun β hβ => hH.1.1 β (hIQ hβ),
      fun T hT => (hH.1.2 T hT).subset (fun _ hx => ⟨hIQ hx.1, hx.2⟩)⟩
  have hs : 0 < Real.sqrt d * R := mul_pos
    (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))) hR
  obtain ⟨kmax, hkmax, _⟩ := kMax_existsUnique_at_scales hd S _ hs
  have hvol := fillBalls_volume_le hd hH hIQ hR hscale hUQ
    (fun k hk hs' => (hcov n H hH z _ hs kmax hkmax).1 k hk (Or.inr hs'))
  obtain ⟨I, _, A, _, hB₁, ht⟩ := htrial n H hH z R hR IQ hIQ hdet ρ hρ t₁ t₂ ht₁ hlt ht₂ hgap a ha
  obtain ⟨w, _, D, _, _, _, hsol, hout, hbound, _, _, _, _, hzero⟩ := ht 0 q
  let J := colDiv D
  have hJ : IsSolZero (cube z R) (fun x => J x - q) := hsol
  have hz : ∀ᵐ x ∂volume.restrict B₁, J x = 0 :=
    ae_mono (Measure.restrict_mono hB₁ le_rfl) (hzero.mono fun _ hx => hx.2)
  have hb : ∀ᵐ x ∂volume.restrict (cube z R), vecEuclideanNorm (J x) ≤ C₁ * vecEuclideanNorm q := by
    filter_upwards [hbound] with x hx
    have h0 : vecNormSq (0 : Vec d) = 0 := by
      rw [← vecEuclideanNorm_sq, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      norm_num
    rw [h0, zero_add] at hx
    exact (le_add_of_nonneg_left (vecEuclideanNorm_nonneg (w.grad x))).trans
      (hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg q)))
  have hbAvg := face_current_average_bound (K := B₁) isClosed_closure hU hUQ (hB₁.trans h67)
    (volume_cube_pos z hR).ne' (volume_cube_lt_top z hR).ne K.cEff_pos.le K.cEff_le
    (le_max_right C₀ 0) ha q J hJ (hout.mono fun _ hx => hx.2) hz hb hvol
  refine ⟨fun x => J (z + x),
    current_on_centered_cube z R ((isSolZero_iff_isSolenoidalZero _).mp hJ), ?_⟩
  have he := affineDomain_cube_one (-z) z R
  rw [add_neg_cancel] at he
  have havg := Scaling.integralAverage_comp_affineInv (-z) one_pos (cube z R)
    (fun x => vecEuclideanNorm (ellipticNormalizer (a x) *ᵥ J x - q) ^ 2)
  rw [he] at havg
  simp only [inv_one, one_smul, sub_neg_eq_add, add_comm _ z] at havg
  rw [setAverage_eq, smul_eq_mul, Measure.real, ← integralAverage, havg]
  rw [integralAverage, ← Measure.real, ← smul_eq_mul, ← setAverage_eq]
  exact hbAvg.trans_eq (by ring)

end IsotropicDrift.Construction

end
