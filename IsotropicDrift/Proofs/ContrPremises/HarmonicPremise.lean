/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Foundations.Deficit.SignedField
public import IsotropicDrift.Foundations.LABlocks.OpNorm
public import PDEFoundation.Sobolev.Mean
public import PDEFoundation.Sobolev.ClassicalGradient
public import PDEFoundation.Sobolev.ClassicalLaplacian
import IsotropicDrift.Proofs.CloseHarmonic.Harmonic
import IsotropicDrift.Proofs.ContrPremises.HarmonicConvert
import IsotropicDrift.Proofs.ContrPremises.HarmonicNear
import IsotropicDrift.Foundations.Deficit.FieldResponse
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The harmonic approximation clause of the claim, from `p.harmonic` (Section 10)

The contraction claim (Section 10) asks, for the glued coefficient `c'` on the parent cube
`W = B_ℓ`-cube, of a weak solution `v` of the equation with coefficient `(c'^ι)ᵗ` on `W`, a smooth
harmonic `g` on `B_{1.55 s}(w)`, `s = ℓ/16`, with the gradient and Hessian bounds and the error
`‖1_{K^c}(∇v - ∇g)‖ + ‖1_K s^{1/2}∇v‖ ≤ C (κ + θ^{min(1/4,1/d)}) N`. This is `p.harmonic`
(`p_harmonic`, Section 8) applied on `B_{4s}(w) ⊆ W` to the restriction of `v`.
-/

public section

open MeasureTheory Set Matrix PDE
open scoped ENNReal ContDiff MatrixOrder

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem euclideanBall_eq_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    euclideanBall x r = eBall x r := by
  ext y
  exact mem_euclideanBall_iff_vecEuclideanNorm_lt hr

private theorem restrict_h10_flux' {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (F : Vec d → Vec d)
    (h : ∀ ψ : H10Function U, ∫ x in U, vecDot (F x) (ψ.grad x) = 0)
    (ψ : H10Function V) : ∫ x in V, vecDot (F x) (ψ.grad x) = 0 := by
  have htest := h (ψ.zeroExtend hU hV hVU)
  rw [H10Function.zeroExtend_grad] at htest
  have hpoint (x : Vec d) : vecDot (F x) (V.indicator ψ.grad x) =
      V.indicator (fun y => vecDot (F y) (ψ.grad y)) x := by
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp [vecDot]
  simp only [hpoint] at htest
  rwa [integral_indicator hV.measurableSet, Measure.restrict_restrict_of_subset hVU] at htest

/-- **The harmonic clause of the claim from `p.harmonic`** (Section 10, Section 8). -/
theorem harmonic_clause (hd : 3 ≤ d) :
    ∃ κ₀ : KitConstants d, ∀ p : ConstructionParams d, κ₀.Standing p →
      ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ (w : Vec d) (ℓ θ : ℝ) (t : Bool) (c : Vec d → Mat d), 0 < ℓ → 0 ≤ θ → θ ≤ 1 →
      IsNearIdentityOff p.K.cEff (cube w ℓ) (obstacleSet Bs) c →
      (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall w (ℓ / 8)).Nonempty →
        β.radius ≤ etaExt d * (ℓ / 16)) →
      volume.real (eBall w (ℓ / 10) ∩
        ⋃ β ∈ {β ∈ Bs | (closure (eBall β.center β.radius) ∩ eBall w (ℓ / 8)).Nonempty},
          eBall β.center (1.5 * β.radius)) ≤ θ * volume.real (eBall w (ℓ / 10)) →
      ∀ v : H1Function (cube w ℓ),
        (∀ ψ : H10Function (cube w ℓ),
          ∫ x in cube w ℓ, vecDot ((Foundations.deficitCoefficient t c x)ᵀ *ᵥ v.grad x) (ψ.grad x) = 0) →
        let s := ℓ / 16
        let K := obstacleSet Bs
        let N := Real.sqrt (integralAverage (euclideanBall w (4 * s))
          (Kᶜ.indicator fun x => vecEuclideanNorm (v.grad x) ^ 2))
        ∃ g : Vec d → ℝ,
          ContDiffOn ℝ (⊤ : ℕ∞) g (euclideanBall w (1.55 * s)) ∧
          (∀ x ∈ euclideanBall w (1.55 * s), euclideanCoordLaplacian g x = 0) ∧
          (∀ x ∈ euclideanBall w (1.51 * s), vecEuclideanNorm (classicalGradient g x) ≤ κ₀.C * N) ∧
          (∀ x ∈ euclideanBall w s, ∀ v₀ : Vec d,
            vecEuclideanNorm (fderiv ℝ (classicalGradient g) x v₀) ≤
              κ₀.C * s⁻¹ * N * vecEuclideanNorm v₀) ∧
          Real.sqrt (integralAverage (euclideanBall w (1.45 * s)) (fun x =>
            Kᶜ.indicator (fun y => vecEuclideanNorm (v.grad y - classicalGradient g y) ^ 2) x +
            K.indicator (fun y => vecEuclideanNorm (CFC.sqrt (symmPart (c y)) *ᵥ v.grad y) ^ 2) x)) ≤
            κ₀.C * (2 * p.K.cEff + θ ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N := by
  obtain ⟨κ₀, hH⟩ := p_harmonic hd
  refine ⟨κ₀, fun p hp n Bs hBs w ℓ θ t c hℓ hθ0 hθ1 hnear hrad hvol v hsol => ?_⟩
  have hs : 0 < ℓ / 16 := by positivity
  have h4 : 0 < 4 * (ℓ / 16) := by positivity
  have hVeq : euclideanBall w (4 * (ℓ / 16)) = eBall w (4 * (ℓ / 16)) :=
    euclideanBall_eq_eBall w h4
  have hV : IsOpen (eBall w (4 * (ℓ / 16))) := hVeq ▸ isOpen_euclideanBall _ _
  have hW : IsOpen (cube w ℓ) := Foundations.PoincareForms.isOpen_cube _ _
  have hVU : eBall w (4 * (ℓ / 16)) ⊆ cube w ℓ := by
    rw [← hVeq]
    rw [Foundations.PoincareForms.cube_eq_metric_ball w hℓ]
    exact (euclideanBall_subset_supBall h4).trans (Metric.ball_subset_ball (by linarith only [hℓ]))
  let a : Vec d → Mat d := fun x => (Foundations.deficitCoefficient t c x)ᵀ
  have hcA : IsNearIdentityOff p.K.cEff (cube w ℓ) (obstacleSet Bs) a := by
    cases t
    · exact hnear.transpose p.K.cEff_pos.le
    · exact hnear
  have hnearV : NearIdentityOff p (eBall w (4 * (ℓ / 16))) (obstacleSet Bs) a := hcA.mono hVU
  have h16 : (1.6 : ℝ) * (ℓ / 16) = ℓ / 10 := by ring
  have h28 : 2 * (ℓ / 16) = ℓ / 8 := by ring
  have hrad' : ∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall w (2 * (ℓ / 16))).Nonempty →
      β.radius ≤ etaExt d * (ℓ / 16) := by
    rw [h28]
    exact hrad
  have hfin : volume (eBall w (ℓ / 10)) ≠ ⊤ := by
    have : eBall w (ℓ / 10) ⊆ cube w (2 * (ℓ / 10)) := by
      rw [← euclideanBall_eq_eBall w (by positivity : 0 < ℓ / 10)]
      rw [Foundations.PoincareForms.cube_eq_metric_ball w (by positivity)]
      exact (euclideanBall_subset_supBall (by positivity)).trans
        (Metric.ball_subset_ball (by linarith only [hℓ]))
    exact ne_top_of_le_ne_top (Foundations.PoincareForms.volume_cube_lt_top w
      (by positivity)).ne (measure_mono this)
  have hvol' : volume (eBall w (1.6 * (ℓ / 16)) ∩ ⋃ β ∈ labelsMeeting (eBall w (2 * (ℓ / 16))) Bs,
      eBall β.center (1.5 * β.radius)) ≤ ENNReal.ofReal θ * volume (eBall w (1.6 * (ℓ / 16))) := by
    rw [h16, h28]
    have hsub : eBall w (ℓ / 10) ∩ ⋃ β ∈ labelsMeeting (eBall w (ℓ / 8)) Bs,
        eBall β.center (1.5 * β.radius) ⊆ eBall w (ℓ / 10) ∩
        ⋃ β ∈ {β ∈ Bs | (closure (eBall β.center β.radius) ∩ eBall w (ℓ / 8)).Nonempty},
          eBall β.center (1.5 * β.radius) := by
      rintro x ⟨hx, hxu⟩
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hxu
      refine ⟨hx, mem_iUnion₂.mpr ⟨β, ⟨hβ.1, ?_⟩, hxβ⟩⟩
      obtain ⟨y, hy1, hy2⟩ := hβ.2
      exact ⟨y, subset_closure hy1, hy2⟩
    have hle := measureReal_mono hsub (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
    have hA : volume (eBall w (ℓ / 10) ∩ ⋃ β ∈ labelsMeeting (eBall w (ℓ / 8)) Bs,
        eBall β.center (1.5 * β.radius)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_toReal hfin]
    rw [← ENNReal.ofReal_mul hθ0]
    exact ENNReal.ofReal_le_ofReal ((hle.trans hvol))
  have hsol' : ∀ ψ : H10Function (eBall w (4 * (ℓ / 16))),
      ∫ y in eBall w (4 * (ℓ / 16)), vecDot (matVecMul (a y)
        ((v.restrict hV hVU).grad y)) (ψ.grad y) = 0 :=
    restrict_h10_flux' hW hV hVU _ hsol
  obtain ⟨g, Dg, hg, hlap, hDg, _, _, _, hgrad, hhess, herr⟩ := hH p hp n Bs hBs w (ℓ / 16)
    (2 * p.K.cEff) θ a hs (by have := p.K.cEff_pos; positivity) le_rfl hθ0 hθ1 hnearV
    hnearV.2.2.2 hrad' hvol' (v.restrict hV hVU) hsol'
  dsimp only
  have hKm : MeasurableSet (obstacleSet Bs) := isClosed_closure.measurableSet
  have hV0 : 0 < volume (eBall w (4 * (ℓ / 16))) := pos_iff_ne_zero.mpr (volume_eBall_pos w h4)
  have hVt : volume (eBall w (4 * (ℓ / 16))) ≠ ⊤ := volume_eBall_ne_top w _
  have hNeq : (vecAvgLpNorm 2 (eBall w (4 * (ℓ / 16)))
      (vecIndicator (obstacleSet Bs)ᶜ (v.restrict hV hVU).grad)).toReal =
      Real.sqrt (integralAverage (euclideanBall w (4 * (ℓ / 16)))
        ((obstacleSet Bs)ᶜ.indicator fun x => vecEuclideanNorm (v.grad x) ^ 2)) := by
    rw [hVeq]
    exact vecAvgLpNorm_two_toReal_eq hV0 hVt hKm
      (GradMemLpOn.memLp_vecEuclideanNorm (v.restrict hV hVU).gradMemL2)
  have hball (r : ℝ) (hr : 0 < r) : euclideanBall w (r * (ℓ / 16)) = eBall w (r * (ℓ / 16)) :=
    euclideanBall_eq_eBall w (by positivity)
  have hsub (r : ℝ) (hr : r ≤ 1.55) :
      eBall w (r * (ℓ / 16)) ⊆ eBall w (1.55 * (ℓ / 16)) :=
    eBall_mono_radius w (mul_le_mul_of_nonneg_right hr hs.le)
  have hop : IsOpen (eBall w (1.55 * (ℓ / 16))) := by
    rw [← hball 1.55 (by norm_num)]
    exact isOpen_euclideanBall _ _
  rw [hball 1.55 (by norm_num), hball 1.51 (by norm_num), hball 1.45 (by norm_num)]
  refine ⟨g, hg, hlap, ?_, ?_, ?_⟩
  · intro x hx
    have hDx : Dg x = classicalGradient g x := hDg x (hsub 1.51 (by norm_num) hx)
    have := hgrad x hx
    rw [hDx, hNeq] at this
    exact this
  · intro x hx v₀
    have hx1 : x ∈ eBall w (ℓ / 16) := by
      rwa [euclideanBall_eq_eBall w hs] at hx
    have hx' : x ∈ eBall w (1.55 * (ℓ / 16)) := eBall_mono_radius w (by linarith only [hs]) hx1
    rw [← hNeq]
    exact (norm_fderiv_classicalGradient_le hop hg hx' (hhess x hx1) v₀).trans_eq (by ring)
  · obtain ⟨_, _, ⟨μ, hμ, hco⟩, _⟩ := hnear
    have hB145 : eBall w (1.45 * (ℓ / 16)) ⊆ eBall w (4 * (ℓ / 16)) :=
      eBall_mono_radius w (by linarith only [hs])
    have hmeas : MeasurableSet (eBall w (1.45 * (ℓ / 16))) := by
      rw [← hball 1.45 (by norm_num)]
      exact (isOpen_euclideanBall _ _).measurableSet
    have hpsd : ∀ᵐ x ∂volume.restrict (eBall w (1.45 * (ℓ / 16))),
        (symmPart (c x)).PosSemidef := by
      have h1 := ae_mono (Measure.restrict_mono (hB145.trans hVU) le_rfl) hco
      filter_upwards [h1] with x hx
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((Matrix.isHermitian_iff_isSymm).2 (matTranspose_symmPart (c x)))
      intro ξ
      have h2 := hx ξ
      have h3 : 0 ≤ μ * vecNormSq ξ := mul_nonneg hμ.le (vecNormSq_nonneg ξ)
      rw [star_trivial]
      exact h3.trans h2
    have hsymm (x : Vec d) : symmPart (a x) = symmPart (c x) := by
      cases t
      · exact Foundations.symmPart_transpose_eq (c x)
      · change symmPart ((c x)ᵀᵀ) = _
        rw [transpose_transpose]
    have hpt : ∀ᵐ x ∂volume.restrict (eBall w (1.45 * (ℓ / 16))),
        ((obstacleSet Bs)ᶜ.indicator (fun y => vecEuclideanNorm (v.grad y - classicalGradient g y) ^ 2) x +
          (obstacleSet Bs).indicator (fun y => vecEuclideanNorm
            (CFC.sqrt (symmPart (c y)) *ᵥ v.grad y) ^ 2) x) =
        ((obstacleSet Bs)ᶜ.indicator (fun y => vecNormSq (v.grad y - Dg y)) x +
          (obstacleSet Bs).indicator (fun y => vecDot (v.grad y)
            (matVecMul (symmPart (a y)) (v.grad y))) x) := by
      filter_upwards [ae_restrict_mem hmeas, hpsd] with x hxB hS
      congr 1
      · by_cases hx : x ∈ (obstacleSet Bs)ᶜ
        · simp only [indicator_of_mem hx, vecEuclideanNorm_sq, hDg x (hsub 1.45 (by norm_num) hxB)]
          rfl
        · simp only [indicator_of_notMem hx]
      · by_cases hx : x ∈ obstacleSet Bs
        · simp only [indicator_of_mem hx]
          rw [Foundations.vecEuclideanNorm_sq_sqrt_mulVec hS, hsymm]
          rfl
        · simp only [indicator_of_notMem hx]
    have hI : integralAverage (eBall w (1.45 * (ℓ / 16))) (fun x =>
        (obstacleSet Bs)ᶜ.indicator (fun y => vecEuclideanNorm (v.grad y - classicalGradient g y) ^ 2) x +
          (obstacleSet Bs).indicator (fun y => vecEuclideanNorm
            (CFC.sqrt (symmPart (c y)) *ᵥ v.grad y) ^ 2) x) =
        ⨍ y in eBall w (1.45 * (ℓ / 16)), ((obstacleSet Bs)ᶜ.indicator
          (fun y => vecNormSq (v.grad y - Dg y)) y +
          (obstacleSet Bs).indicator (fun y => vecDot (v.grad y)
            (matVecMul (symmPart (a y)) (v.grad y))) y) := by
      rw [integralAverage, setAverage_eq, smul_eq_mul, Measure.real]
      congr 1
      exact integral_congr_ae hpt
    rw [hI, ← hNeq]
    exact herr

end IsotropicDrift.Construction

end
