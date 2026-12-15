/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.Trial
public import IsotropicDrift.Foundations.FacesCore.Obstacles
public import IsotropicDrift.Foundations.PoincareForms.Domains
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.CgEnergy
public import IsotropicDrift.Frozen.Defs.VecPair
public import PDEFoundation.Ambient.EllipticNormalization
public import PDEFoundation.Measure.NormalizedLp
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import IsotropicDrift.Foundations.FacesCore.AnalyticCore
import IsotropicDrift.Foundations.FacesCore.Energy
import IsotropicDrift.Foundations.FacesCore.Sampling
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ClosureAdmissible
import IsotropicDrift.Proofs.Holes.ReflectionTiles
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Provider.CoarseGrainedMatrixSpec

/-!
# Cube energies up to the faces

The conditional form of Proposition p.faces (Section 8).
-/

public section

open Filter Matrix MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction Flattening

/-- Proposition p.faces (Section 8). The inputs are the fixed
obstacle sandwich (Section 7), the reflection equality in l.closure
(Section 7), and the ball estimate t.gradient(i) at exponent
`4d` (Section 8). The obstacle pair uses d.obstacle(b)
(Section 8). The `4d` bound is volume normalized. -/
theorem faces_core (d : ℕ) (hd : 3 ≤ d)
    (hFixed : ForFixedLists d fun _ _ S _ _ _ L t =>
      listUnion t L ⊆ fixedObstacle t L ∧
        fixedObstacle t L ⊆ listUnion ((1 + 10 * Real.sqrt (gHole S)) * t) L)
    (hClosure : ForClosureLists d fun _ _ _ _ y h I =>
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cAttach d →
      ∀ L : Set (LBall d), IsRescaledList I A L →
      ∀ t : ℝ, 1.05 ≤ t → t ≤ 2.50 →
      fixedObstacle t (reflectedList y h L) = faceReflectedSet y h (fixedObstacle t L))
    (hGradient : ∃ Cg : ℝ, 0 < Cg ∧ ForHierarchyScales d fun K _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cAttach d →
      ∀ L : Set (LBall d), IsRescaledList H A L →
      ∀ t₁ t₂ : ℝ, 1.05 ≤ t₁ → t₁ < t₂ → t₂ ≤ 2.50 → 1 / 50 ≤ (t₂ - t₁) / (2 * t₁) →
      let K₁ := closure (fixedObstacle t₁ L)
      let K₂ := closure (fixedObstacle t₂ L)
      K₁ ⊆ K₂ →
      ∀ (z : Vec d) (r : ℝ), 0 < r →
      let O := euclideanBall z (2 * r)
      ∀ (a : Vec d → Mat d) (u : H1Function O) (F : Vec d → Vec d),
      IsNearIdentityOff K.cEff O K₁ a →
      (∀ φ : WeakTestFunction O, (∫ x in O, vecDot (a x *ᵥ u.grad x + F x) (φ.grad x)) = 0) →
      MemLp (toHilbertVecField F) (4 * (d : ℝ≥0∞)) (volumeOn O) →
      eLpMeanNormOn (euclideanBall z r) (4 * (d : ℝ≥0∞))
        (K₂ᶜ.indicator (fun x => vecEuclideanNorm (u.grad x))) ≤ ENNReal.ofReal Cg *
        (eLpMeanNormOn O 2 (K₁ᶜ.indicator (fun x => vecEuclideanNorm (u.grad x))) +
          eLpMeanNormOn O (4 * (d : ℝ≥0∞))
            (fun x => vecEuclideanNorm (matVecMul (ellipticNormalizer (a x)) (F x))))) :
    ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun K _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (y : Vec d) (h : ℝ), 0 < h → ∀ I ⊆ H,
      (∀ β ∈ I, eBall β.center (K.rSep * β.radius) ⊆ cube y h) →
      ∀ ρ : Label d → ℝ, (∀ β ∈ I, β.radius ≤ ρ β ∧ ρ β ≤ 2 * cRad d * β.radius) →
      ∀ t₁ t₂ : ℝ, 1.05 ≤ t₁ → t₁ < t₂ → t₂ ≤ 2.50 → 1 / 50 ≤ (t₂ - t₁) / (2 * t₁) →
      let Q := cube y h
      let L := faceObstacleList I ρ
      let K₁ := closure (fixedObstacle t₁ L)
      let K₂ := closure (fixedObstacle t₂ L)
      let B₆ := ⋃ b : I, eBall b.val.center (6 * (cRad d * b.val.radius))
      let B₇ := ⋃ b : I, eBall b.val.center (7 * (cRad d * b.val.radius))
      K₁ ⊆ K₂ → ∀ (a : Vec d → Mat d), IsNearIdentityOff K.cEff Q K₁ a → ∀ p q : Vec d,
      let N := vecNormSq p + vecNormSq q
      ∃ (_inst : Fintype I) (A : SamplingFamily d I Q 16),
        (∀ b : I, A.center b = b.val.center ∧ A.radius b = 8 * (cRad d * b.val.radius) ∧
          A.generation b = b.val.generation ∧ A.core b = eBall b.val.center (6 * (cRad d * b.val.radius)) ∧
          tsupport (A.cutoff b) ⊆ eBall b.val.center (7 * (cRad d * b.val.radius))) ∧
        let Ψ := fun i => A.flatH1 (PoincareForms.isOpen_cube y h)
          (faceCoordinate (PoincareForms.isOpenBoundedConvexDomain_cube y h) i)
        let Y := fun x => faceCurrent q fun i => (Ψ i).grad x
        ∃ (w : H1Function Q) (φ : H10Function Q),
          (∀ x, w x = vecDot p (fun i => Ψ i x)) ∧
          (∀ x, w x = vecDot p x + φ.toH1Function x) ∧
          (∀ x, w.grad x = p + φ.grad x) ∧ IsSolenoidalZero Q (fun x => Y x - q) ∧
          SobolevAdapt.HasColumnDivergenceOn Q (fun x => faceSkew q fun i => Ψ i x) Y ∧
          SobolevAdapt.HasColumnDivergenceOn Q (fun x => faceSkew q fun i => Ψ i x - x i)
            (fun x => Y x - q) ∧
          HasCompactSupport (fun x => faceSkew q fun i => Ψ i x - x i) ∧
          tsupport (fun x => faceSkew q fun i => Ψ i x - x i) ⊆ Q ∧
          (∀ᵐ x ∂volumeOn Q, x ∉ B₇ → w.grad x = p ∧ Y x = q) ∧
          (∀ᵐ x ∂volumeOn Q, x ∈ B₆ → w.grad x = 0 ∧ Y x = 0) ∧ K₁ ⊆ B₆ ∧
          (∀ᵐ x ∂volumeOn Q, vecEuclideanNorm (w.grad x) + vecEuclideanNorm (Y x) ≤ C * Real.sqrt N) ∧
          ∃ cg : IsCGData Q a,
            let M := coarseGrainedMatrix Q a cg
            vec2 p q ⬝ᵥ (M *ᵥ vec2 p q) ≤ C * N ∧
            (LabelCountFive S I →
              ∃ (ψ : H10Function Q) (g : Vec d → Vec d), IsSolenoidalZero Q g ∧
                (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (M *ᵥ vec2 p q)) =
                  cgEnergy Q a (fun x => p + ψ.grad x) (fun x => q + g x) ∧
                ∃ u v : H1Function Q,
                  (∀ᵐ x ∂volumeOn Q, p + ψ.grad x = u.grad x + v.grad x) ∧
                  (∀ᵐ x ∂volumeOn Q, q + g x = a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x) ∧
                  eLpMeanNormOn Q (4 * (d : ℝ≥0∞))
                    (K₂ᶜ.indicator (fun x => Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x)))) ≤
                      ENNReal.ofReal (C * Real.sqrt N)) := by
  classical
  obtain ⟨Cg, _, hgrad⟩ := hGradient
  obtain ⟨T, hT, hTrial⟩ := face_trial_on_sampling d hd
  obtain ⟨C, hC, hTC, hAna⟩ := exists_faces_analytic_bound d hd hT (ENNReal.ofReal Cg) ENNReal.ofReal_ne_top
  refine ⟨C, hC, ?_⟩
  unfold ForFixedLists at hFixed
  unfold ForClosureLists at hClosure
  have hAdm := closure_admissible hd
  unfold ForClosureLists at hAdm
  have hScale := (holeScale_small (d := d) (e := 1 / 10000) (by norm_num)).mono
    (fun _ _ _ ht => ht.1)
  apply ((exists_faceSamplingFamily hd).and
    (hFixed.and (hClosure.and (hAdm.and (hgrad.and hScale))))).mono
  intro K α S hData n H hH y h hh I hIH hdet ρ hρ t₁ t₂ ht₁ ht₁₂ ht₂ hgap
  dsimp only
  intro hK₁₂ a ha p q
  obtain ⟨hSampling, hfixed, hclosure, hadm, hgradient, hsmall⟩ := hData
  obtain ⟨A, ⟨instI⟩, hA⟩ := hSampling n H I hH hIH y h hh hdet
  let _ : Fintype I := instI
  let Q := cube y h
  let L := faceObstacleList I ρ
  let K₁ := closure (fixedObstacle t₁ L)
  let K₂ := closure (fixedObstacle t₂ L)
  let B₆ := ⋃ b : I, eBall b.val.center (6 * (cRad d * b.val.radius))
  let B₇ := ⋃ b : I, eBall b.val.center (7 * (cRad d * b.val.radius))
  have hr (β : Label d) (hb : β ∈ I) : 0 < β.radius := (hH.1.1 _ (hIH hb)).1
  have hcRad : 1 ≤ 2 * cRad d := by
    unfold cRad
    have hp : 0 ≤ (12 : ℝ) ^ d := by positivity
    linarith only [hp]
  have hcAttach : 2 * cRad d ≤ 2 * cAttach d := by
    have hd' := cRad_lt_mAttach_pow_lt_cAttach hd
    exact mul_le_mul_of_nonneg_left (hd'.1.trans hd'.2).le (by norm_num)
  have hRes : IsRescaledList I (2 * cRad d) L := isRescaledList_faceObstacleList hH hIH hρ
  have hResH : IsRescaledList H (2 * cRad d) L :=
    ⟨hRes.1, fun b hb => ⟨hIH (hRes.2 b hb).1, (hRes.2 b hb).2⟩⟩
  have hObstacle (t : ℝ) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50) : closure (fixedObstacle t L) ⊆ B₆ :=
    faceObstacle_subset_cores hr hρ hsmall.le ((by norm_num : (0 : ℝ) ≤ 1.05).trans ht) ht'
      (hfixed n H hH (2 * cRad d) hcRad hcAttach L hResH t ht ht').2
  have hK₁ : K₁ ⊆ B₆ := hObstacle t₁ ht₁ (ht₁₂.le.trans ht₂)
  have hK₂ : K₂ ⊆ B₆ := hObstacle t₂ (ht₁.trans ht₁₂.le) ht₂
  have hB₆Q : B₆ ⊆ Q := faceCores_subset_cube hr hdet
  let hQ := PoincareForms.isOpenBoundedConvexDomain_cube y h
  obtain ⟨w, φ, hW, hWaff, hWgrad, hY, hDiv, hDiv₀, hCompact, hSupport, hOutside, hInside, hNorm⟩ :=
    hTrial hQ A p q
  have hCore : A.coreUnion = B₆ := iUnion_congr fun b => (hA b).2.2.2.1
  rw [hCore] at hInside
  have hSupport₇ : (⋃ b, tsupport (A.cutoff b)) ⊆ B₇ := iUnion_mono fun b => (hA b).2.2.2.2
  have hSupportQ : (⋃ b, tsupport (A.cutoff b)) ⊆ Q :=
    iUnion_subset fun b => (A.support_subset b).trans (A.ball_subset b)
  have hb : Bornology.IsBounded Q := by
    change Bornology.IsBounded (cube y h)
    rw [PoincareForms.cube_eq_metric_ball y hh]
    exact Metric.isBounded_ball
  let cg := isCGData_of_isNearIdentityOff (PoincareForms.isOpen_cube y h) hb ha
  have hM := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (Provider.coarseGrainedMatrix_spec cg).1
  have hZero := hInside.mono fun _ hx hk => hx (hK₁ hk)
  obtain ⟨hEnergy, hBound⟩ := hAna y hh K.cEff_pos.le (by linarith only [K.cEff_le])
    (isClosed_closure.measurableSet : MeasurableSet K₁) (isClosed_closure.measurableSet : MeasurableSet K₂)
    (hK₁.trans hB₆Q) (hK₂.trans hB₆Q) ha hM p q w φ hWgrad hY hZero hNorm
  refine ⟨instI, A, hA, w, φ, ?_, hWaff, hWgrad, hY, hDiv, hDiv₀, hCompact, hSupport.trans hSupportQ,
    hOutside.mono (fun _ hx hx' => hx fun hm => hx' (hSupport₇ hm)), hInside, hK₁,
    hNorm.mono (fun _ hx => hx.trans (mul_le_mul_of_nonneg_right hTC (Real.sqrt_nonneg _))), cg, hEnergy, ?_⟩
  · intro x
    rw [hW]
    simp only [SamplingFamily.flatH1_apply]
    congr 1
    funext i
    rw [show (faceCoordinate hQ i).toFun = (fun x => x i) from funext (faceCoordinate_apply hQ i)]
  · intro hcount
    have hHrefl := hadm n H hH y h hh I hIH hdet hcount
    have hCenter (b : Label d) (hb : b ∈ I) : b.center ∈ Q := by
      apply hB₆Q
      refine mem_iUnion.mpr ⟨⟨b, hb⟩, ?_⟩
      change vecEuclideanNorm (b.center - b.center) < 6 * (cRad d * b.radius)
      rw [sub_self, (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0)]
      have hb' := hr b hb
      have hc : 0 < cRad d := by linarith only [hcRad]
      positivity
    let R := reflectedList y h L
    have hR : IsRescaledList (reflectedLabels y h I) (2 * cRad d) R := reflectPoint_rescaled hh hCenter hRes
    have hReflect (t : ℝ) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50) :
        closure (fixedObstacle t R) = faceReflectedSet y h (closure (fixedObstacle t L)) := by
      change closure (fixedObstacle t (reflectedList y h L)) = _
      rw [hclosure n H hH y h hh I hIH hdet hcount (2 * cRad d) hcRad hcAttach L hRes t ht ht',
        closure_faceReflectedSet]
    have hR₁ : closure (fixedObstacle t₁ R) = faceReflectedSet y h K₁ := hReflect t₁ ht₁ (ht₁₂.le.trans ht₂)
    have hR₂ : closure (fixedObstacle t₂ R) = faceReflectedSet y h K₂ := hReflect t₂ (ht₁.trans ht₁₂.le) ht₂
    have hR₁₂ : closure (fixedObstacle t₁ R) ⊆ closure (fixedObstacle t₂ R) := by
      rw [hR₁, hR₂]
      exact iUnion_mono fun _ => Set.image_mono hK₁₂
    have hLocal := hgradient n (reflectedLabels y h I) hHrefl (2 * cRad d) hcRad hcAttach R hR
      t₁ t₂ ht₁ ht₁₂ ht₂ hgap hR₁₂
    dsimp only at hLocal
    rw [hR₁, hR₂] at hLocal
    apply hBound
    intro z O hO
    subst O
    have hloc := hLocal z (h / 16) (by positivity)
    rw [show 2 * (h / 16) = h / 8 by ring] at hloc
    exact hloc

end IsotropicDrift.Foundations.FacesCore
