/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
public import IsotropicDrift.Foundations.GradientCore.FixedMoment
import IsotropicDrift.Foundations.GradientCore.AdmissibleOutput
import IsotropicDrift.Foundations.GradientCore.CoefficientSampling
import IsotropicDrift.Foundations.GradientCore.IncreasingMoment
import IsotropicDrift.Foundations.GradientCore.IncreasingOutput
import IsotropicDrift.Foundations.GradientCore.RetainedGeometry
import PDEFoundation.Sobolev.H1.ZeroExtension

/-! # The gradient estimates conditional on the fixed-obstacle inputs -/

public section

open PDE MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

private theorem isOpen_ballsUnion (L : Set (LBall d)) : IsOpen (ballsUnion L) :=
  isOpen_iUnion fun B => isOpen_iUnion fun _ => isOpen_eBall B.center B.radius

private theorem weak_flux_restrict {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {J : Vec d → Vec d}
    (he : ∀ φ : H10Function U, ∫ x in U, vecDot (J x) (φ.grad x) = 0) :
    ∀ φ : H10Function V, ∫ x in V, vecDot (J x) (φ.grad x) = 0 := by
  intro φ
  have htest := he (φ.zeroExtend hU hV hVU)
  rw [H10Function.zeroExtend_grad] at htest
  have hp (x : Vec d) : vecDot (J x) (V.indicator φ.grad x) =
      V.indicator (fun y => vecDot (J y) (φ.grad y)) x := by
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  simp only [hp] at htest
  rwa [integral_indicator hV.measurableSet, Measure.restrict_restrict_of_subset hVU] at htest

private theorem vecMemLp_two_on_ball {x : Vec d} {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : 0 < m) {F : Vec d → Vec d} (hF : VecMemLp (2 * (m : ℝ≥0∞)) (eBall x r) F) :
    VecMemLp 2 (eBall x r) F := by
  have : IsFiniteMeasure (volume.restrict (eBall x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top x hr).lt_top⟩
  have hm' : (1 : ℝ≥0∞) ≤ m := by exact_mod_cast hm
  exact fun i => (hF i).mono_exponent
    (by simpa only [mul_one] using mul_le_mul_right hm' (2 : ℝ≥0∞))

private theorem sampled_density_integrable {U Z : Set (Vec d)}
    (hU : MeasurableSet U) (hZ : MeasurableSet Z) (hZU : Z ⊆ U) (u : H1Function U) :
    Integrable (fun x => vecNormSq (vecIndicator Z u.grad x)) volume := by
  have hi : IntegrableOn (fun x => vecNormSq (vecIndicator Z u.grad x)) U := by
    simpa only [vecEuclideanNorm_sq, IntegrableOn, volumeOn] using
      (vecIndicator_memVectorL2 hZ u.gradMemL2).memLp_vecEuclideanNorm.integrable_sq
  apply (hi.integrable_indicator hU).congr
  apply ae_of_all
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    have h : vecIndicator Z u.grad x = 0 := by
      classical
      exact ite_eq_right (fun h => hx (hZU h))
    change 0 = vecNormSq (vecIndicator Z u.grad x)
    rw [h]
    simp [vecNormSq_eq_sum_sq]

private theorem half_of_dimensional_contrast (D : DimensionalConstants d) : D.cEff ≤ 1 / 4 :=
  D.cEff_le.trans (by norm_num)

private theorem cAttach_bounds (d : ℕ) :
    1 ≤ (1.51 : ℝ) * cAttach d ∧ (1.51 : ℝ) * cAttach d ≤ 2 * cAttach d ∧
      1 ≤ cRad d ∧ 1 ≤ cRad d * cAttach d := by
  have hA : 1 ≤ cAttach d := by
    unfold cAttach mAttach
    exact one_le_pow₀ (by linarith only [Real.sqrt_nonneg (2 * ((d : ℝ) + 1))])
  have hR : 1 ≤ cRad d := by
    unfold cRad
    linarith only [show (0 : ℝ) ≤ 12 ^ d by positivity]
  exact ⟨one_le_mul_of_one_le_of_one_le (by norm_num) hA,
    mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hA),
    hR, one_le_mul_of_one_le_of_one_le hR hA⟩

private theorem insertion_preserves_label (t : ℝ) (L : Set (LBall d)) (n k : ℕ) :
    ∀ Q ∈ insertionSteps t L n k, ∃ B ∈ L, Q.ball.label = B.label := by
  induction k with
  | zero =>
    intro Q hQ
    rw [insertionSteps] at hQ
    exact hQ.elim
  | succ k ih =>
    intro Q hQ
    rw [insertionSteps] at hQ
    rcases hQ with hQ | ⟨_, B, hB, _, hQ⟩
    · exact ih Q hQ
    · exact ⟨B, hB, hQ.1⟩

private theorem retained_label_source (t : ℝ) (L : Set (LBall d)) {A : LBall d}
    (hA : A ∈ obstacleBalls t L) : ∃ B ∈ L, A.label = B.label := by
  obtain ⟨Q, ⟨n, _, hQ⟩, rfl⟩ := hA
  exact insertion_preserves_label t L n (n + 1) Q hQ

/-- The two normalized gradient estimates of t.gradient
(Section 8), conditional on the following source inputs.

* The retained-ball rescaling (Section 7),
  the inner sandwich (Section 7), and the buffer (Section 7) of p.fixed.
* The rescaled list and buffer of the increasing pair (Section 7).
* The smooth representative in p.harmonic (Section 8), including its
  actual gradient. Its extension input is p.extension (Section 8),
  with the clearing geometry from p.clearing (Section 8).

The constant and the four dimensional thresholds are chosen before all
scale, stage, obstacle, equation, and ball data. -/
theorem gradient_core (hd : 3 ≤ d) (Cₕ : ℝ) (hCₕ : 0 ≤ Cₕ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∃ cStar ρStar gStar vStar : ℝ, 0 < cStar ∧ 4 ≤ ρStar ∧ 0 < gStar ∧ 0 < vStar ∧
      ∀ {D : DimensionalConstants d} {α : ℝ},
      ρStar ≤ D.rSep / (2 * cRad d * cAttach d) - 1 → 1 < α →
      ∃ N : ℕ, ∀ (S : ScaleParameters D α), N ≤ S.mBase →
        D.cEff ≤ cStar → gHole S ≤ gStar →
        Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * D.tau α / 8))) →
        (∑' j : ℕ, S.r j ^ (-((d : ℝ) * D.tau α / 8))) ≤ vStar →
        (∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
          ∀ (A : ℝ) (L : Set (LBall d)), 1 ≤ A → A ≤ 2 * cAttach d → IsRescaledList H A L →
            ∀ t : ℝ, 1.05 ≤ t → t ≤ 2.50 →
              IsRescaledList H (cRad d * cAttach d) (obstacleBalls t L)) →
        (∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
          ∀ (A : ℝ) (L : Set (LBall d)), 1 ≤ A → A ≤ 2 * cAttach d → IsRescaledList H A L →
            ∀ t : ℝ, 1.05 ≤ t → t ≤ 2.50 → listUnion t L ⊆ fixedObstacle t L) →
        (∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
          ∀ (A : ℝ) (L : Set (LBall d)), 1 ≤ A → A ≤ 2 * cAttach d → IsRescaledList H A L →
            ∀ t₁ t₂ : ℝ, 1.05 ≤ t₁ → t₁ < t₂ → t₂ ≤ 2.50 → t₁ / 25 ≤ t₂ - t₁ →
              ∀ B ∈ obstacleBalls t₁ L, eBall B.center (1.02 * B.radius) ⊆ fixedObstacle t₂ L) →
        (∀ n (H : Set (Label d)), IsAdmissibleHierarchy S (n + 1) H →
          ∀ i : Fin 8, IsRescaledList H (1.51 * cAttach d) (wBalls n H i)) →
        (∀ n (H : Set (Label d)), IsAdmissibleHierarchy S (n + 1) H →
          ∀ i j : Fin 8, i.val + 1 = j.val →
            ∀ B ∈ wBalls n H i,
              eBall B.center ((1 + muStage d n / 4) * B.radius) ⊆ ballsUnion (wBalls n H j)) →
        (∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
          ∀ (A : ℝ) (L : Set (LBall d)), 1 ≤ A → A ≤ 2 * cAttach d → IsRescaledList H A L →
            ∀ t : ℝ, 1.05 ≤ t → t ≤ 2.50 →
            let K := closure (fixedObstacle t L)
            ∀ (a : Vec d → Mat d) (x : Vec d) (s : ℝ), 0 < s →
              IsNearIdentityOff D.cEff (eBall x (4 * s)) K a →
              (∀ B ∈ obstacleBalls t L, (B.ball ∩ eBall x (2 * s)).Nonempty →
                B.radius ≤ etaExt d * s) →
              ∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 →
                volume (eBall x (1.6 * s) ∩
                    ⋃ B ∈ ballsMeeting (eBall x (2 * s)) (obstacleBalls t L), eBall B.center (1.5 * B.radius)) ≤
                  ENNReal.ofReal ω * volume (eBall x (1.6 * s)) →
                ∀ h : H1Function (eBall x (4 * s)),
                  (∀ φ : H10Function (eBall x (4 * s)), ∫ w in eBall x (4 * s),
                    vecDot (matVecMul (a w) (h.grad w)) (φ.grad w) = 0) →
                  ∃ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
                    let W := eBall x (1.55 * s)
                    let Nₕ := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal
                    ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
                    (∀ w ∈ W, euclideanCoordLaplacian g w = 0) ∧
                    (∀ w ∈ W, Dg w = fun i => euclideanCoordDeriv i g w) ∧
                    AEStronglyMeasurable Dg (volume.restrict W) ∧
                    (∀ w ∈ eBall x (1.51 * s), vecEuclideanNorm (Dg w) ≤ Cₕ * Nₕ) ∧
                    Real.sqrt (integralAverage (eBall x (1.45 * s)) (fun w =>
                      Kᶜ.indicator (fun z => vecNormSq (h.grad z - Dg z)) w +
                      K.indicator (fun z => vecDot (h.grad z)
                        (matVecMul (symmPart (a z)) (h.grad z))) w)) ≤
                      Cₕ * (2 * D.cEff + ω ^ min (1 / 4 : ℝ) (1 / d)) * Nₕ) →
        ∀ (y : Vec d) (R : ℝ), 0 < R →
          let P := eBall y (2 * R)
          ∀ (a : Vec d → Mat d) (F : Vec d → Vec d) (u : H1Function P),
            (∀ φ : H10Function P, ∫ x in P,
              vecDot (matVecMul (a x) (u.grad x) + F x) (φ.grad x) = 0) →
            (∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
              ∀ (A : ℝ) (L : Set (LBall d)), 1 ≤ A → A ≤ 2 * cAttach d → IsRescaledList H A L →
              ∀ t₁ t₂ : ℝ, 1.05 ≤ t₁ → t₁ < t₂ → t₂ ≤ 2.50 → 1 / 50 ≤ (t₂ - t₁) / (2 * t₁) →
                let K₁ := closure (fixedObstacle t₁ L)
                let K₂ := closure (fixedObstacle t₂ L)
                K₁ ⊆ K₂ → IsNearIdentityOff D.cEff P K₁ a →
                ∀ m ∈ ({d, 2 * d} : Set ℕ), VecMemLp (2 * (m : ℝ≥0∞)) P F →
                  VecMemLp (2 * (m : ℝ≥0∞)) (eBall y R) (vecIndicator K₂ᶜ u.grad) ∧
                  vecAvgLpNorm (2 * (m : ℝ≥0∞)) (eBall y R) (vecIndicator K₂ᶜ u.grad) ≤
                    ENNReal.ofReal C * (vecAvgLpNorm 2 P (vecIndicator K₁ᶜ u.grad) +
                      avgLpNorm (2 * (m : ℝ≥0∞)) P (sourceSize a F))) ∧
            (∀ n, 8 ≤ n → ∀ (H : Set (Label d)), IsAdmissibleHierarchy S (n + 1) H →
              ∀ i j : Fin 8, i.val + 1 = j.val →
                let U := ballsUnion (wBalls n H i)
                let V := ballsUnion (wBalls n H j)
                U ⊆ V → IsNearIdentityOff D.cEff P U a → VecMemLp (2 * (d : ℝ≥0∞)) P F →
                VecMemLp (2 * (d : ℝ≥0∞)) (eBall y R) (vecIndicator Vᶜ u.grad) ∧
                vecAvgLpNorm (2 * (d : ℝ≥0∞)) (eBall y R) (vecIndicator Vᶜ u.grad) ≤
                  ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2)) *
                    (vecAvgLpNorm 2 P (vecIndicator Uᶜ u.grad) +
                      avgLpNorm (2 * (d : ℝ≥0∞)) P (sourceSize a F))) := by
  obtain ⟨M, hM, cStar, ρStar, gStar, vStar, hc, hρ, hg, hv, hρc, hfixed⟩ :=
    fixed_gradient_moment hd Cₕ hCₕ
  obtain ⟨Lloss, hstages⟩ := increasing_gradient_moment_of_parent_bound hd hM
  let Nrm := max 1 (ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal M)
  have hNrm : Nrm ≠ ⊤ := by
    apply lt_top_iff_ne_top.mp
    exact max_lt_iff.mpr ⟨by norm_num, lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩
  let C := max Nrm.toReal ((Lloss + d : ℕ) : ℝ)
  have hC₁ : 1 ≤ C := by
    apply le_trans _ (le_max_left _ _)
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hNrm (le_max_left _ _)
  have hCi : Nrm ≤ ENNReal.ofReal C :=
    (ENNReal.ofReal_toReal hNrm).symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  let g := min gStar 1
  refine ⟨C, hC₁, cStar, ρStar, g, vStar, hc, hρ, lt_min hg zero_lt_one, hv, ?_⟩
  intro D α hSep hα
  obtain ⟨N₀, hMoment⟩ := hfixed hSep hα
  obtain ⟨N₁, hGeo⟩ := gradient_geometry (α := α) hd ((by norm_num : (0 : ℝ) ≤ 4).trans hρ) hSep
  refine ⟨max N₀ N₁, ?_⟩
  intro S hBase hContrast hGap hsum htail hRes hSand hBuffer hIncRes hIncBuffer hHarm y R hR
  dsimp only
  intro a F u hsol
  let P := eBall y (2 * R)
  have hP := isOpen_eBall y (2 * R)
  have hBase₀ := (le_max_left N₀ N₁).trans hBase
  have hBase₁ := (le_max_right N₀ N₁).trans hBase
  have hGap₀ := hGap.trans (min_le_left gStar (1 : ℝ))
  constructor
  · intro n H hH A L hA hA' hL t₁ t₂ ht₁ ht₁₂ ht₂ hdelta hK ha m hm hF
    let K₁ := closure (fixedObstacle t₁ L)
    let K₂ := closure (fixedObstacle t₂ L)
    let Z := P \ K₁
    have ht₁' := ht₁₂.le.trans ht₂
    have hm₀ : 0 < m := by
      rcases (show m = d ∨ m = 2 * d from hm) with rfl | rfl <;> omega
    have hZ := hP.measurableSet.diff (isClosed_closure (s := fixedObstacle t₁ L)).measurableSet
    have hF₂ := vecMemLp_two_on_ball (by positivity : 0 < 2 * R) hm₀ hF
    have hHmem := sourceSize_memLp ha hF
    have hσ := half_ellipticity_off hP.measurableSet isClosed_closure.measurableSet
      (half_of_dimensional_contrast D) ha
    obtain ⟨I, hI, hMom⟩ := hMoment S hBase₀ hContrast hGap₀ hsum htail n H hH L t₁
      (hRes n H hH A L hA hA' hL t₁ ht₁ ht₁') y R hR Z a F hZ subset_rfl sdiff_subset ha hF₂ hσ
      (fun x s hs hsub => hHarm n H hH A L hA hA' hL t₁ ht₁ ht₁' a x s hs (nearIdentityOn_subset ha hsub))
      u hsol
    have hδ : t₁ / 25 ≤ t₂ - t₁ := by
      have ht : 0 < 2 * t₁ := by linarith only [ht₁]
      have he := (le_div_iff₀ ht).1 hdelta
      linarith only [he]
    have hbuf (B : LBall d) (hB : B ∈ I) : eBall B.center (1.02 * B.radius) ⊆ K₂ := by
      have hh : B ∈ ballsMeeting P (obstacleBalls t₁ L) := hI ▸ (show B ∈ (↑I : Set (LBall d)) from hB)
      exact (hBuffer n H hH A L hA hA' hL t₁ t₂ ht₁ ht₁₂ ht₂ hδ B hh.1).trans subset_closure
    obtain ⟨hout, hnorm⟩ := admissible_pair_output hd hm₀ y hR
      isClosed_closure.measurableSet isClosed_closure.measurableSet hK I hbuf u (sourceSize a F)
      hHmem _ ENNReal.ofReal_ne_top (hMom m hm hHmem)
    exact ⟨hout, hnorm.trans (mul_le_mul_left hCi _)⟩
  · intro n hn H hH i j hij hUV ha hF
    let Us := wBalls n H i
    let U := ballsUnion Us
    let V := ballsUnion (wBalls n H j)
    let Z := P \ U
    let p := vecIndicator Z u.grad
    let G := fun x => ENNReal.ofReal (sourceSize a F x ^ (2 * d))
    let A₁ := 1.51 * cAttach d
    let Cₐ := cRad d * cAttach d
    obtain ⟨hA₁, hA₂, hCr, hCa⟩ := cAttach_bounds d
    have hA₃ : A₁ ≤ 2 * cRad d * cAttach d := by
      have h := mul_le_mul_of_nonneg_right hCr (show 0 ≤ 2 * cAttach d by
        unfold cAttach mAttach; positivity)
      calc
        A₁ ≤ 2 * cAttach d := hA₂
        _ ≤ cRad d * (2 * cAttach d) := by simpa only [one_mul] using h
        _ = _ := by ring
    have hUL := hIncRes n H hH i
    have hU := (isOpen_ballsUnion Us).measurableSet
    have hV := (isOpen_ballsUnion (wBalls n H j)).measurableSet
    have hp := sampled_density_integrable hP.measurableSet (hP.measurableSet.diff hU) sdiff_subset u
    have hHmem := sourceSize_memLp ha hF
    have hG : AEMeasurable G (volume.restrict P) := (hHmem.aemeasurable.pow_const _).ennreal_ofReal
    have hpos (B : LBall d) (hB : B ∈ Us) : 0 < B.radius :=
      (hH.1.1 B.label (hUL.2 B hB).1).1.trans_le (hUL.2 B hB).2.1
    have hgen (B : LBall d) (hB : B ∈ Us) : B.label.generation ∈ Icc 9 (n + 1) :=
      (hH.1.1 B.label (hUL.2 B hB).1).2
    obtain ⟨hcross, hsep⟩ := hGeo S hBase₁ (n + 1) H hH A₁ g hA₁ hA₃ hGap Us hUL
    have horder (B : LBall d) (hB : B ∈ Us) (D' : LBall d) (hD' : D' ∈ Us)
        (hk : B.label.generation < D'.label.generation) : B.radius ≤ D'.radius :=
      (hcross B hB D' hD' hk).trans (mul_le_of_le_one_left (hpos D' hD').le (min_le_right _ _))
    have hsep' (B : LBall d) (hB : B ∈ Us) (D' : LBall d) (hD' : D' ∈ Us)
        (hne : B ≠ D') (heq : B.label.generation = D'.label.generation) :
        (6 * Cₐ + 2) * (B.radius + D'.radius) ≤ vecEuclideanNorm (B.center - D'.center) :=
      (mul_le_mul_of_nonneg_right hρc (add_nonneg (hpos B hB).le (hpos D' hD').le)).trans
        (hsep B hB D' hD' hne heq)
    have hfin (o : Vec d) (s : ℝ) (hs : 0 < s) : (ballsMeeting (eBall o (2 * s)) Us).Finite :=
      finite_rescaled_ballsMeeting hH (zero_le_one.trans hA₁) hUL o (by positivity)
    have hmass := hstages n hn y R hR Us V p G hV hp hG hpos hgen (hIncBuffer n H hH i j hij)
      horder hsep' hfin
    have hparent (o : Vec d) (s : ℝ) (hs : 0 < s) (hsub : eBall o (2 * s) ⊆ P) :
        ∃ I : Finset (LBall d),
          (∀ A ∈ I, 0 < A.radius ∧ ∃ B ∈ ballsMeeting (eBall o (2 * s)) Us,
            A.radius ≤ 2 * Cₐ * B.radius ∧ vecEuclideanNorm (A.center - B.center) ≤ 3 * Cₐ * B.radius) ∧
          (∫⁻ x in eBall o (1.5 * s), (truncatedBallMaximal ((eBall o (2 * s)).indicator p)
            (obstacleCutoff I LBall.center LBall.radius) x) ^ d) ≤
            ENNReal.ofReal M * (volume (eBall o s) * ballEnergy p o (2 * s) ^ d +
              ∫⁻ x in eBall o (2 * s), G x) := by
      let P' := eBall o (2 * s)
      let L := ballsMeeting P' Us
      let K' := closure (fixedObstacle 1.05 L)
      let Z' := P' \ U
      have hP' := isOpen_eBall o (2 * s)
      have hL : IsRescaledList H A₁ L :=
        ⟨hUL.1.mono (fun _ h => h.1), fun B h => hUL.2 B h.1⟩
      have hret := hRes (n + 1) H hH A₁ L hA₁ hA₂ hL 1.05 le_rfl (by norm_num)
      have hcover : P' ∩ U ⊆ K' := by
        intro x hx
        obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx.2
        have hBL : B ∈ L := ⟨hB, ⟨x, hxB, hx.1⟩⟩
        apply subset_closure (hSand (n + 1) H hH A₁ L hA₁ hA₂ hL 1.05 le_rfl (by norm_num) ?_)
        refine mem_iUnion₂.mpr ⟨B, hBL, ?_⟩
        exact (show vecEuclideanNorm (x - B.center) < B.radius from hxB).trans_le
          (le_mul_of_one_le_left (hpos B hB).le (by norm_num))
      have hloc := nearIdentityOn_subset ha hsub
      have ha' := nearIdentityOn_larger_obstacle hloc hcover
      have hZ' : MeasurableSet Z' := hP'.measurableSet.diff hU
      have hσ := half_ellipticity_off hP'.measurableSet hU (half_of_dimensional_contrast D) hloc
      have hZK : P' \ K' ⊆ Z' := fun x hx => ⟨hx.1, fun hu => hx.2 (hcover ⟨hx.1, hu⟩)⟩
      have hF' : VecMemLp (2 * (d : ℝ≥0∞)) P' F :=
        fun k => (hF k).mono_measure (Measure.restrict_mono hsub le_rfl)
      have hF₂ := vecMemLp_two_on_ball (by positivity : 0 < 2 * s) (show 0 < d by omega) hF'
      let u' := u.restrict hP' hsub
      have hu' : ∀ φ : H10Function P', ∫ x in P',
          vecDot (matVecMul (a x) (u'.grad x) + F x) (φ.grad x) = 0 :=
        weak_flux_restrict hP hP' hsub hsol
      obtain ⟨I, hI, hMom⟩ := hMoment S hBase₀ hContrast hGap₀ hsum htail (n + 1) H hH L 1.05
        hret o s hs Z' a F hZ' hZK sdiff_subset ha' hF₂ hσ
        (fun x t ht htP => hHarm (n + 1) H hH A₁ L hA₁ hA₂ hL 1.05 le_rfl (by norm_num) a x t ht
          (nearIdentityOn_subset ha' htP)) u' hu'
      refine ⟨I, ?_, ?_⟩
      · intro A hA
        have hA' : A ∈ obstacleBalls 1.05 L := (show A ∈ ballsMeeting P' (obstacleBalls 1.05 L) from
          hI ▸ (show A ∈ (↑I : Set (LBall d)) from hA)).1
        obtain ⟨B, hB, hAB⟩ := retained_label_source 1.05 L hA'
        obtain ⟨hAH, hAr₀, hAr₁, hAD⟩ := hret.2 A hA'
        obtain ⟨_, hBr, _, hBD⟩ := hL.2 B hB
        have hAr := (hH.1.1 A.label hAH).1.trans_le hAr₀
        have hCaB : 0 ≤ Cₐ * B.radius := mul_nonneg (zero_le_one.trans hCa) (hpos B hB.1).le
        have hA₄ : A₁ ≤ 2 * Cₐ := by simpa only [Cₐ, mul_assoc] using hA₃
        have h₁ : Cₐ * A.label.radius ≤ Cₐ * B.radius := by
          rw [hAB]
          exact mul_le_mul_of_nonneg_left hBr (zero_le_one.trans hCa)
        have h₂ : A₁ * B.label.radius ≤ 2 * Cₐ * B.radius := by
          exact (mul_le_mul_of_nonneg_left hBr (zero_le_one.trans hA₁)).trans
            (mul_le_mul_of_nonneg_right hA₄ (hpos B hB.1).le)
        rw [hAB] at hAD
        have ht := norm_sub_triangle A.center B.label.center B.center
        rw [vecEuclideanNorm_sub_comm B.label.center B.center] at ht
        refine ⟨hAr, B, hB, by linarith only [hAr₁, h₁, hCaB], ?_⟩
        rw [hAB] at h₁
        linarith only [ht, hAD, hBD, h₂, h₁]
      · have hEq : vecIndicator Z' u'.grad = P'.indicator p := by
          funext x
          classical
          by_cases hx : x ∈ P'
          · rw [indicator_of_mem hx]
            by_cases hu : x ∈ U
            · exact (ite_eq_right (show x ∉ Z' from fun h => h.2 hu)).trans
                (ite_eq_right (show x ∉ Z from fun h => h.2 hu)).symm
            · rw [vecIndicator, ite_eq_left (show x ∈ Z' from ⟨hx, hu⟩)]
              exact (ite_eq_left (show x ∈ Z from ⟨hsub hx, hu⟩)).symm
          · exact (ite_eq_right (show x ∉ Z' from fun h => hx h.1)).trans
              (indicator_of_notMem hx _).symm
        have hE : ballEnergy (P'.indicator p) o (2 * s) = ballEnergy p o (2 * s) := by
          unfold ballEnergy
          congr 1
          apply setLIntegral_congr_fun hP'.measurableSet
          intro x hx
          change ENNReal.ofReal (vecNormSq (P'.indicator p x)) = _
          rw [indicator_of_mem hx]
        have hh := hMom d (by simp only [mem_insert_iff, true_or])
          (hHmem.mono_measure (Measure.restrict_mono hsub le_rfl))
        rw [hEq, hE] at hh
        exact hh
    obtain ⟨hout, hnorm⟩ := increasing_pair_output hd y hR hU hV hUV n Lloss u (sourceSize a F)
      hHmem (hmass hparent)
    have hpow : (2 : ℝ) ^ (((Lloss + d : ℕ) : ℝ) * ((n : ℝ) + 10) ^ 2) ≤
        (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    exact ⟨hout, hnorm.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _)⟩

end IsotropicDrift.Foundations.GradientCore

end
