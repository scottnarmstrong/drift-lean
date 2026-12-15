/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UnitB.HarnackCenter
public import PDEFoundation.PDE.WeakDivergenceForm
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.UnitB.HarnackAlg
import IsotropicDrift.Proofs.UnitB.HarnackClosure
import IsotropicDrift.Proofs.UnitB.HarnackGeom

/-!
# The Harnack inequality on the annulus balls (Section 13)

Harnack's inequality on `B_{2s}(x)`, `s = 0.08 ρ_i`, for positive solutions of the adjoint
equation with drift `F`, where `F` vanishes on the old obstacle and `s ‖F‖ ≤ 1`.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Core of the annulus input on a ball presented as `eBall x (2 s)`. -/
theorem harnack_ann_core {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α} {CH : ℝ}
    (hS : HarnackAt CH S) {n : ℕ} {old : Set (Label d)} (hold : IsAdmissibleHierarchy S n old)
    {x : Vec d} {s : ℝ} (hs : 0 < s) {V : Set (Vec d)} (hV : V = eBall x (2 * s))
    {a : CoeffField d} {κ M : ℝ} (hκ : 0 < κ) (ha : AEStronglyMeasurable a (volumeOn V))
    (hM : ∀ᵐ w ∂volumeOn V, ∀ ξ, vecEuclideanNorm (matVecMul (a w) ξ) ≤ M * vecEuclideanNorm ξ)
    (hEll : ∀ᵐ w ∂volumeOn V, ∀ ξ, κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a w) ξ))
    (hSharp : ∀ᵐ w ∂volumeOn V, w ∉ ballUnion 1.60 old → ∀ ξ,
      (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a w) ξ) ∧
      vecEuclideanNorm (matVecMul (a w) ξ) ≤ 2 * vecEuclideanNorm ξ)
    {F : Vec d → Vec d} (hF : ∀ i : Fin d, MemLp (fun w => F w i) (2 * d : ℕ) (volumeOn V))
    (hrad : ∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty →
      β.radius ≤ 0.001 * s)
    (hF0 : ∀ᵐ w ∂volumeOn (V ∩ ballUnion 2.10 old), F w = 0)
    (hFs : s * (avgLpNorm (2 * d : ℕ) V (fun w => vecEuclideanNorm (F w))).toReal ≤ 1)
    (v : H1Function V) (hpos : ∀ᵐ w ∂volumeOn V, 0 < v w)
    (hsol : IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) V v 0
      (fun w => v w • F w)) :
    ∃ lo hi : ℝ, hi - lo ≤ CH * (1 + s * (1 / s)) ∧
      ∀ᵐ w ∂volume.restrict (eBall x (s / 2)), lo ≤ Real.log (v w) ∧ Real.log (v w) ≤ hi := by
  subst hV
  have hs2 : 0 < 2 * s := by linarith
  have hFM := Foundations.RoughDrift.memDriftLpOn_of_components hF
  have hexp : ((2 * d : ℕ) : ℝ≥0∞) = Foundations.RoughDrift.driftExponent d := by
    rw [Foundations.RoughDrift.driftExponent, ← ENNReal.ofReal_natCast]
    push_cast
    ring_nf
  have hmem : MemLp (fun w => vecEuclideanNorm (F w)) ((2 * d : ℕ) : ℝ≥0∞)
      (volumeOn (eBall x (2 * s))) := hexp ▸ hFM.2
  have hAfin : avgLpNorm (2 * d : ℕ) (eBall x (2 * s)) (fun w => vecEuclideanNorm (F w)) < ∞ :=
    harnack_avgLpNorm_lt_top_of_memLp (harnack_volume_eBall_pos hs2) hmem
  have hAle : avgLpNorm (2 * d : ℕ) (eBall x (2 * s)) (fun w => vecEuclideanNorm (F w)) ≤
      ENNReal.ofReal (1 / s) := by
    rw [← ENNReal.ofReal_toReal hAfin.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hs]
    linarith
  have hnorm : AEStronglyMeasurable (fun w => vecEuclideanNorm (F w))
      (volumeOn (eBall x (2 * s))) := hmem.aestronglyMeasurable
  have hN₁ : avgLpNorm (2 * d : ℕ) (eBall x (2 * s))
      ((closure (ballUnion 2.10 old))ᶜ.indicator fun w => vecEuclideanNorm (F w)) ≤
        ENNReal.ofReal (1 / s) := by
    refine le_trans ?_ hAle
    unfold avgLpNorm
    refine eLpNorm_mono_ae (hnorm.indicator isClosed_closure.measurableSet.compl |>.smul_measure _)
      (Eventually.of_forall fun w => ?_)
    exact norm_indicator_le_norm_self _ _
  have hclos := harnack_ae_closure_ballUnion hold.1 hs2 hrad hF0
  have hclos' : ∀ᵐ w ∂volume, w ∈ eBall x (2 * s) ∩ closure (ballUnion 2.10 old) → F w = 0 :=
    (ae_restrict_iff' ((harnack_isOpen_eBall x hs2).measurableSet.inter
      isClosed_closure.measurableSet)).1 hclos
  have hN₂ : avgLpNorm (2 * d : ℕ) (eBall x (2 * s))
      ((eBall x (2 * s) \ (closure (ballUnion 2.10 old))ᶜ).indicator fun w =>
        Real.sqrt (vecDot (F w) (matVecMul (symmPart (a w))⁻¹ (F w)))) ≤ ENNReal.ofReal 0 := by
    have hz : ∀ᵐ w ∂volumeOn (eBall x (2 * s)),
        ((eBall x (2 * s) \ (closure (ballUnion 2.10 old))ᶜ).indicator fun w =>
          Real.sqrt (vecDot (F w) (matVecMul (symmPart (a w))⁻¹ (F w)))) w = 0 := by
      refine (ae_restrict_iff' (harnack_isOpen_eBall x hs2).measurableSet).2 ?_
      filter_upwards [hclos'] with w hw hwV
      by_cases hm : w ∈ eBall x (2 * s) \ (closure (ballUnion 2.10 old))ᶜ
      · have h0 : F w = 0 := hw ⟨hwV, by simpa using hm.2⟩
        rw [indicator_of_mem hm]
        simp [h0, vecDot]
      · exact indicator_of_notMem hm _
    unfold avgLpNorm
    rw [eLpNorm_congr_ae (Measure.ae_smul_measure hz _)]
    simp
  have hSharp' : ∀ᵐ w ∂volume.restrict (eBall x (2 * s)),
      w ∈ (closure (ballUnion 1.60 old))ᶜ → matOpNorm (a w) ≤ 2 ∧ ∀ ξ : Vec d,
        1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a w)) ξ) := by
    filter_upwards [hSharp] with w hw hmem
    have h := hw (fun h => hmem (subset_closure h))
    exact ⟨harnack_matOpNorm_le_of (by norm_num) fun ξ => (h ξ).2,
      fun ξ => by rw [harnack_vecDot_symmPart]; exact (h ξ).1⟩
  obtain ⟨lo, hi, hband, hlog⟩ := hS n old hold x s hs (by
      intro β hβ hne
      have := hrad β hβ hne
      linarith) (min κ 1) (lt_min hκ one_pos) (min_le_right _ _) a F v ha
    ⟨max M 0, hM.mono fun w hw => harnack_matOpNorm_le_of (le_max_right _ _) fun ξ =>
      (hw ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _))⟩
    (hEll.mono fun w hw ξ => by
      rw [harnack_vecDot_symmPart]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (vecNormSq_nonneg _)).trans (hw ξ))
    hSharp' hF hpos hsol (1 / s) 0 (by positivity) le_rfl hN₁ hN₂
  refine ⟨lo, hi, ?_, hlog⟩
  simpa using hband

theorem harnack_norm_eq_of_mem_euclideanSphere {y x : Vec d} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∈ euclideanSphere y R) : vecEuclideanNorm (x - y) = R := by
  have : vecNormSq (x - y) = R ^ 2 := hx
  rw [vecEuclideanNorm, this, Real.sqrt_sq hR]

theorem harnack_one_le_cRad (d : ℕ) : 1 ≤ cRad d := by
  unfold cRad
  have h : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [h]

/-- Second Harnack input of `unit_trace_core`. -/
@[expose] def HarnackAnnStmt {K : DimensionalConstants d} {α : ℝ} (CH : ℝ)
    (S : ScaleParameters K α) : Prop :=
  ∀ n : ℕ, ∀ old : Set (Label d), IsAdmissibleHierarchy S n old →
    ∀ (z : Vec d) (R : ℝ) (N J : ℕ) (y : Fin N → Vec d) (ρ : Fin N → ℝ)
      (c : Fin J → Vec d) (t : Fin J → ℝ) (f : Fin N → Fin J),
    0 < R → (∀ i, 0 < ρ i) → (∀ j, 0 < t j) →
    (∀ i, euclideanBall (y i) (S.r n ^ (0.20 * K.tau α) * ρ i) ⊆
      euclideanClosedBall (c (f i)) (t (f i))) →
    (∀ j, euclideanClosedBall (c j) (4 * (cRad d * t j)) ⊆ euclideanClosedBall z R) →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ →
      AEStronglyMeasurable a (volumeOn (euclideanBall z (2 * R))) →
      (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)),
        ∀ ξ, vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ) →
      (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)),
        ∀ ξ, κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
      (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)), x ∉ ballUnion 1.60 old → ∀ ξ,
        (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
    ∀ F : Vec d → Vec d,
      (∀ i : Fin d, MemLp (fun x => F x i) (2 * d : ℕ) (volumeOn (euclideanBall z (2 * R)))) →
    ∀ i, ∀ x ∈ euclideanSphere (y i) (3.5 * ρ i),
      let s := 0.08 * ρ i
      let V := euclideanBall x (2 * s)
      (∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.001 * s) →
      (∀ᵐ w ∂volumeOn (V ∩ ballUnion 2.10 old), F w = 0) →
      s * (avgLpNorm (2 * d : ℕ) V (fun w => vecEuclideanNorm (F w))).toReal ≤ 1 →
      ∀ v : H1Function V, (∀ᵐ w ∂volumeOn V, 0 < v w) →
        IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) V v 0 (fun w => v w • F w) →
        ∃ lo hi, hi - lo ≤ 2 * CH ∧
          ∀ᵐ w ∂volumeOn (euclideanBall x (s / 2)), Real.log (v w) ∈ Icc lo hi

theorem harnack_ann {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α} {CH : ℝ}
    (hS : HarnackAt CH S) (hr4 : ∀ n, 4 < S.r n ^ (0.20 * K.tau α)) :
    HarnackAnnStmt CH S := by
  intro n old hold z R N J y ρ c t f hR hρ ht hcore hcand a κ M hκ ha hM hEll hSharp F hF i x hx
    s V hrad hF0 hFs v hpos hsol
  have hρi := hρ i
  have hs : 0 < s := by simp only [s]; positivity
  have hx' := harnack_norm_eq_of_mem_euclideanSphere (by positivity) hx
  have hVW : V ⊆ euclideanBall z (2 * R) := by
    intro w hw
    have hw' : vecEuclideanNorm (w - x) < 2 * s :=
      (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hw
    have hdy : vecEuclideanNorm (w - y i) < 4 * ρ i := by
      have h := vecEuclideanNorm_add_le (w - x) (x - y i)
      rw [show (w - x) + (x - y i) = w - y i by abel] at h
      simp only [s] at hw'
      linarith
    have hw2 : w ∈ euclideanBall (y i) (S.r n ^ (0.20 * K.tau α) * ρ i) := by
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by linarith [hr4 n]) hρi)]
      nlinarith [hr4 n]
    have hw3 := hcore i hw2
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (ht _).le] at hw3
    have hA := harnack_one_le_cRad d
    have hw4 : w ∈ euclideanClosedBall (c (f i)) (4 * (cRad d * t (f i))) := by
      rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by have := ht (f i); positivity)]
      nlinarith [ht (f i)]
    have hw5 := hcand (f i) hw4
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le] at hw5
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)]
    linarith
  have hVeq : V = eBall x (2 * s) := harnack_euclideanBall_eq_eBall (by positivity)
  have hmono := Measure.restrict_mono_set volume hVW
  obtain ⟨lo, hi, hband, hlog⟩ := harnack_ann_core hS hold hs hVeq hκ (ha.mono_measure hmono)
    (ae_mono hmono hM) (ae_mono hmono hEll) (ae_mono hmono hSharp)
    (fun j => (hF j).mono_measure hmono) hrad hF0 hFs v hpos hsol
  refine ⟨lo, hi, ?_, ?_⟩
  · have : 1 + s * (1 / s) = 2 := by field_simp; norm_num
    rw [this] at hband
    linarith
  · rw [harnack_euclideanBall_eq_eBall (x := x) (r := s / 2) (by positivity)]
    exact hlog

end IsotropicDrift.Construction

end
