/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Foundations.Flattening.Weights
public import IsotropicDrift.Frozen.Defs.IsSolZero
import IsotropicDrift.Foundations.FacesCore.Obstacles
import IsotropicDrift.Foundations.FacesCore.Sampling
import IsotropicDrift.Foundations.FacesCore.Trial
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # Flattened trial fields for the face estimates -/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.Flattening Foundations.FacesCore

variable {d : ℕ} {Q : Set (Vec d)}

private theorem exists_isW1pMat_faceSkew (q : Vec d) (w : Fin d → H1Function Q) :
    ∃ D : Fin d → Fin d → Vec d → Vec d,
      IsW1pMat 2 Q (fun x => faceSkew q (fun k => w k x)) D ∧
        ∀ x, colDiv D x = faceCurrent q (fun k => (w k).grad x) := by
  let H (i j : Fin d) : H1Function Q := ((d : ℝ) - 1)⁻¹ • (q j • w i - q i • w j)
  have he (i j : Fin d) : (fun x => faceSkew q (fun k => w k x) i j) = (H i j).toFun := by
    funext x
    simp only [H, H1Function.smul_toFun, H1Function.sub_toFun, faceSkew, div_eq_mul_inv]
    ring
  refine ⟨fun i j => (H i j).grad, ⟨fun i j => he i j ▸ (H i j).memL2,
    fun i j => he i j ▸ (H i j).hasWeakGradient, fun i j => (H i j).gradMemL2⟩, ?_⟩
  intro x
  ext j
  simp only [colDiv, faceCurrent, H, H1Function.smul_grad, H1Function.sub_grad,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem fillBalls_eq_iUnion (I : Set (Label d)) (c : ℝ) :
    fillBalls I c = ⋃ β : I, eBall β.val.center (c * (cRad d * β.val.radius)) := by
  rw [fillBalls, iUnion_subtype]

/-- **`p.faces`(i)** (Section 8). Flatten the identity on the sampling balls to
obtain the admissible trial pair `(∇(p·Ψ), ∇·L_q(Ψ))` used in the contraction proof
(Section 10). -/
theorem p_faces_trial (hd : 3 ≤ d) :
    ∃ C : ℝ, ForFacePairs d fun _ _ _ Q IQ K₁ _ _ =>
      ∃ I : Finset (Label d), (I : Set (Label d)) = IQ ∧
      ∃ A : Foundations.Flattening.SamplingFamily d ↥I Q 16,
        (∀ β : ↥I, A.center β = β.val.center ∧
          A.radius β = 8 * (cRad d * β.val.radius) ∧
          A.generation β = β.val.generation ∧
          A.core β = eBall β.val.center (6 * (cRad d * β.val.radius)) ∧
          tsupport (A.cutoff β) ⊆ eBall β.val.center (7 * (cRad d * β.val.radius))) ∧
        K₁ ⊆ fillBalls IQ 6 ∧
        let Ψ : PDE.Vec d → PDE.Vec d := fun x i => A.flat (fun y => y i) x
        ∀ p q : PDE.Vec d, ∃ (w : PDE.H1Function Q) (φ : PDE.H10Function Q)
          (D : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
          w.toFun = (fun x => PDE.vecDot p (Ψ x)) ∧
          (∀ᵐ x ∂volume.restrict Q, w.grad x = p + φ.grad x) ∧
          IsW1pMat 2 Q (fun x => faceSkew q (Ψ x)) D ∧
          let Y := colDiv D
          let L := fun x => faceSkew q (Ψ x - x)
          IsSolZero Q (fun x => Y x - q) ∧
          (∀ᵐ x ∂volume.restrict (Q \ fillBalls IQ 7), w.grad x = p ∧ Y x = q) ∧
          (∀ᵐ x ∂volume.restrict Q,
            PDE.vecEuclideanNorm (w.grad x) + PDE.vecEuclideanNorm (Y x) ≤
              C * Real.sqrt (PDE.vecNormSq p + PDE.vecNormSq q)) ∧
          HasCompactSupport L ∧ tsupport L ⊆ Q ∧ (∀ x, IsSkew (L x)) ∧
          (∃ DL : Fin d → Fin d → PDE.Vec d → PDE.Vec d,
            IsW1pMat 2 Q L DL ∧ (∀ᵐ x ∂volume.restrict Q, Y x - q = colDiv DL x)) ∧
          (∀ᵐ x ∂volume.restrict (fillBalls IQ 6), w.grad x = 0 ∧ Y x = 0) := by
  classical
  obtain ⟨C, _, hTrial⟩ := face_trial_on_sampling d hd
  refine ⟨C, ?_⟩
  have hFixed := fixed_sandwich hd
  unfold ForFixedLists at hFixed
  have hScale := (holeScale_small (d := d) (e := 1 / 10000) (by norm_num)).mono
    (fun _ _ _ ht => ht.1)
  apply ((exists_faceSamplingFamily hd).and (hFixed.and hScale)).mono
  intro K α S ⟨hSampling, hfixed, hsmall⟩ n H hH y h hh IQ hIH hdet ρ hρ t₁ t₂ ht₁ ht₁₂ ht₂ _ a _
  obtain ⟨I, hI⟩ : ∃ I : Finset (Label d), (I : Set (Label d)) = IQ := by
    obtain ⟨_, ⟨inst⟩, _⟩ := hSampling n H IQ hH hIH y h hh hdet
    let : Fintype IQ := inst
    exact ⟨IQ.toFinset, Set.coe_toFinset IQ⟩
  subst IQ
  obtain ⟨A, _, hA⟩ := hSampling n H (I : Set (Label d)) hH hIH y h hh hdet
  let L := faceObstacleList (I : Set (Label d)) ρ
  have hr (β : Label d) (hb : β ∈ (I : Set (Label d))) : 0 < β.radius :=
    (hH.1.1 _ (hIH hb)).1
  have hcRad : 1 ≤ 2 * cRad d := by
    unfold cRad
    have hp : 0 ≤ (12 : ℝ) ^ d := by positivity
    linarith only [hp]
  have hcAttach : 2 * cRad d ≤ 2 * cAttach d := by
    have hc := cRad_lt_mAttach_pow_lt_cAttach hd
    exact mul_le_mul_of_nonneg_left (hc.1.trans hc.2).le (by norm_num)
  have hRes : IsRescaledList (I : Set (Label d)) (2 * cRad d) L :=
    isRescaledList_faceObstacleList hH hIH hρ
  have hResH : IsRescaledList H (2 * cRad d) L :=
    ⟨hRes.1, fun b hb => ⟨hIH (hRes.2 b hb).1, (hRes.2 b hb).2⟩⟩
  have hK : closure (fixedObstacle t₁ L) ⊆ fillBalls (I : Set (Label d)) 6 := by
    rw [fillBalls_eq_iUnion]
    exact faceObstacle_subset_cores hr hρ hsmall.le ((by norm_num : (0 : ℝ) ≤ 1.05).trans ht₁)
      (ht₁₂.le.trans ht₂)
      (hfixed n H hH (2 * cRad d) hcRad hcAttach L hResH t₁ ht₁ (ht₁₂.le.trans ht₂)).2
  refine ⟨I, rfl, A, hA, hK, ?_⟩
  dsimp only
  intro p q
  let hQ := PoincareForms.isOpenBoundedConvexDomain_cube y h
  let Ψ (i : Fin d) := A.flatH1 hQ.1 (faceCoordinate hQ i)
  let W (i : Fin d) := Ψ i - faceCoordinate hQ i
  obtain ⟨w, φ, hW, _, hgrad, hsol, _, _, hc, hs, hout, hin, hnorm⟩ := hTrial hQ A p q
  have hΨ (i : Fin d) (x : Vec d) : Ψ i x = A.flat (fun y => y i) x := by
    rw [show Ψ i x = _ from A.flatH1_apply hQ.1 (faceCoordinate hQ i) x]
    rw [show (faceCoordinate hQ i).toFun = (fun y => y i) from funext (faceCoordinate_apply hQ i)]
  have hL : (fun x => faceSkew q (fun i => W i x)) =
      (fun x => faceSkew q (fun i => A.flat (fun y => y i) x - x i)) := by
    funext x
    congr 1
    funext i
    rw [show W i x = Ψ i x - faceCoordinate hQ i x from rfl, hΨ, faceCoordinate_apply]
  have hSkew : (fun x => faceSkew q (fun i => Ψ i x)) =
      (fun x => faceSkew q (fun i => A.flat (fun y => y i) x)) := by
    funext x
    congr 1
    exact funext fun i => hΨ i x
  simp only [SamplingFamily.flatH1_apply,
    show ∀ i, (faceCoordinate hQ i).toFun = (fun y => y i) from
      fun i => funext (faceCoordinate_apply hQ i)] at hc hs
  have hCore : A.coreUnion = fillBalls (I : Set (Label d)) 6 := by
    rw [fillBalls_eq_iUnion]
    exact iUnion_congr fun i => (hA i).2.2.2.1
  have hCoreQ : fillBalls (I : Set (Label d)) 6 ⊆ cube y h := by
    rw [fillBalls_eq_iUnion]
    exact faceCores_subset_cube hr hdet
  have hSupport₇ : (⋃ i, tsupport (A.cutoff i)) ⊆ fillBalls (I : Set (Label d)) 7 := by
    rw [fillBalls_eq_iUnion]
    exact iUnion_mono fun i => (hA i).2.2.2.2
  have hSupportQ : (⋃ i, tsupport (A.cutoff i)) ⊆ cube y h :=
    iUnion_subset fun i => (A.support_subset i).trans (A.ball_subset i)
  obtain ⟨D, hDmat, hCurrent⟩ := exists_isW1pMat_faceSkew q Ψ
  obtain ⟨DL, hDLmat, hCurrentL⟩ := exists_isW1pMat_faceSkew q W
  refine ⟨w, φ, D, funext hW, Eventually.of_forall hgrad, hSkew ▸ hDmat, ?_⟩
  simp_rw [hCurrent]
  refine ⟨(isSolZero_iff_isSolenoidalZero _).mpr hsol, ?_, hnorm, hc, hs.trans hSupportQ,
    ?_, ⟨DL, hL ▸ hDLmat, ?_⟩, ?_⟩
  · have hm : MeasurableSet (fillBalls (I : Set (Label d)) 7) := by
      rw [fillBalls_eq_iUnion]
      exact (isOpen_iUnion fun i => isOpen_lt
        (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
    rw [sdiff_eq_compl_inter, ← Measure.restrict_restrict hm.compl]
    exact (ae_restrict_iff' hm.compl).mpr
      (hout.mono fun _ hx hx₇ => hx fun hxS => hx₇ (hSupport₇ hxS))
  · intro x
    ext i j
    exact faceSkew_apply_eq_neg q _ j i
  · apply Eventually.of_forall
    intro x
    rw [hCurrentL]
    have hD : (fun i => (W i).grad x) = (fun i => (Ψ i).grad x) - basisVec := by
      funext i
      simp only [W, H1Function.sub_grad, Pi.sub_apply, faceCoordinate_grad]
    rw [hD, faceCurrent_sub, faceCurrent_basis (by omega)]
  · have hm : MeasurableSet (fillBalls (I : Set (Label d)) 6) := by
      rw [fillBalls_eq_iUnion]
      exact (isOpen_iUnion fun i => isOpen_lt
        (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
    rw [← Set.inter_eq_self_of_subset_left hCoreQ, ← Measure.restrict_restrict hm]
    rw [hCore] at hin
    exact (ae_restrict_iff' hm).mpr hin

end IsotropicDrift.Construction

end
