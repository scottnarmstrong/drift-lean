/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Harmonic.ResidualBound
public import IsotropicDrift.Proofs.Harmonic.Projection
import IsotropicDrift.Proofs.Harmonic.BallVolume
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Sobolev.ClassicalLaplacian
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The harmonic comparison function

The projection of the fill onto the harmonic functions on `B_{1.55 s}`, with the bounds
of Section 8 in unnormalized form: the residual identity bounds the dual norm of
`H - g`, and the gradient of `g` is controlled by the gradient of `H`.
-/

public section

open PDE Filter Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening Foundations.HarnackCore Foundations.NeumannForms

variable {d : ℕ}

/-- The projection `g` of Section 8. `Nu` stands for `‖1_E ∇h‖_{L²(B_{4s})}`. -/
theorem exists_harmonic_comparison (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) {s : ℝ}, 0 < s → ∀ {K : Set (Vec d)}, IsClosed K →
      ∀ {ι : Type*} [Fintype ι] (A : SamplingFamily d ι (eBall x (1.6 * s)) 4.5),
      K ∩ eBall x (1.58 * s) ⊆ A.coreUnion → (∀ i, A.radius i ≤ 0.0015 * s) →
      ∀ (H : H1Function (eBall x (1.6 * s))) (p J Jall : Vec d → Vec d),
      GradMemL2On (eBall x (1.6 * s)) p → GradMemL2On (eBall x (1.6 * s)) J →
      H.grad =ᵐ[volumeOn (eBall x (1.6 * s) \ K)] p → EqOn J Jall Kᶜ →
      (∀ ψ : H10Function (eBall x (1.6 * s)),
        ∫ y in eBall x (1.6 * s), vecDot (Jall y) (ψ.grad y) = 0) →
      ∀ {Nu T ω Cx : ℝ}, 0 ≤ Nu → 0 ≤ T → 0 ≤ ω → 0 ≤ Cx →
      (vecLpNorm 2 (eBall x (1.6 * s)) p).toReal ≤ Nu →
      (vecLpNorm 2 (eBall x (1.6 * s)) J).toReal ≤ 2 * Nu →
      (vecLpNorm 2 (eBall x (1.6 * s)) (fun y => p y - J y)).toReal ≤ T * Nu →
      (vecLpNorm 2 (eBall x (1.6 * s)) H.grad).toReal ≤ Cx * Nu →
      (volume (⋃ i, A.ball i)).toReal ≤ ω * (volume (eBall x (1.6 * s))).toReal →
      ∃ g : Vec d → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) g (eBall x (1.55 * s)) ∧
        (∀ y ∈ eBall x (1.55 * s), euclideanCoordLaplacian g y = 0) ∧
        (∀ y ∈ eBall x (1.51 * s), vecEuclideanNorm (classicalGradient g y) ≤
          C * (Cx * Nu) / Real.sqrt (volume (eBall x (1.55 * s))).toReal) ∧
        eLpNorm (fun y => H y - g y) 2 (volumeOn (eBall x (1.55 * s))) ≤
          ENNReal.ofReal (C * (1 + Cx) * (T + ω ^ (1 / (d : ℝ))) * s * Nu) := by
  obtain ⟨Cr, hCr, hres⟩ := exists_harmonic_residual_bound hd
  obtain ⟨Cp, hCp, hproj⟩ := exists_harmonic_projection_estimates (show 0 < d by omega)
  let c₁ : ℝ := unitBallVol d ^ (1 / (d : ℝ))
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos unitBallVol_pos _
  let C : ℝ := max Cp (8 * Cr * c₁ + 1)
  have hCp' : Cp ≤ C := le_max_left _ _
  have hC8 : 8 * Cr * c₁ ≤ C := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le hCp hCp', ?_⟩
  intro x s hs K hK ι _ A hcore hrad H p J Jall hp hJ hHp hJe hweak Nu T ω Cx hNu hT hω hCx
    hpn hJn hpJ hHn hV
  have hs16 : 0 < 1.6 * s := by positivity
  have hΩ : IsOpen (eBall x (1.6 * s)) := isOpen_eBall x hs16
  have hQe : eBall x (1.55 * s) = euclideanBall x (155 / 100 * s) := by
    rw [eBall_eq_euclideanBall x (by positivity)]; norm_num
  have hQo : IsOpen (euclideanBall x (155 / 100 * s)) := isOpen_euclideanBall _ _
  have hQsub : euclideanBall x (155 / 100 * s) ⊆ eBall x (1.6 * s) := by
    rw [← hQe]
    exact eBall_mono_radius x (by linarith only [hs])
  let ρ : ℝ := (volume (eBall x (1.6 * s))).toReal ^ (1 / (d : ℝ))
  have hρ : ρ = 1.6 * s * c₁ := by
    change ((volume (eBall x (1.6 * s))).toReal) ^ (1 / (d : ℝ)) = _
    rw [volume_eBall_toReal x hs16, Real.mul_rpow (by positivity) unitBallVol_pos.le, one_div,
      Real.pow_rpow_inv_natCast hs16.le (by omega)]
    simp only [c₁, one_div]
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hVρ : (volume (⋃ i, A.ball i)).toReal ^ (1 / (d : ℝ)) ≤ ω ^ (1 / (d : ℝ)) * ρ := by
    calc _ ≤ (ω * (volume (eBall x (1.6 * s))).toReal) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hV (by positivity)
      _ = _ := Real.mul_rpow hω ENNReal.toReal_nonneg
  have hε : ∀ φ : testSpace x (155 / 100 * s), ‖lapLp x (155 / 100 * s) φ‖ ≤ 1 →
      ∫ y in euclideanBall x (155 / 100 * s), (H.restrict hQo hQsub) y * lap φ.1 y ≤
        C * (1 + Cx) * (T + ω ^ (1 / (d : ℝ))) * s * Nu := by
    intro φ hφ
    refine (le_abs_self _).trans ((hres x hs hK hΩ A hcore hrad H p J Jall hp hJ hHp hJe hweak
      φ hφ).trans ?_)
    set a1 := (vecLpNorm 2 (eBall x (1.6 * s)) (fun y => p y - J y)).toReal
    set a2 := (vecLpNorm 2 (eBall x (1.6 * s)) J).toReal
    set a3 := (vecLpNorm 2 (eBall x (1.6 * s)) H.grad).toReal
    set a4 := (vecLpNorm 2 (eBall x (1.6 * s)) p).toReal
    set wv := ω ^ (1 / (d : ℝ))
    have hw : 0 ≤ wv := Real.rpow_nonneg hω _
    have hVn : 0 ≤ (volume (⋃ i, A.ball i)).toReal ^ (1 / (d : ℝ)) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hs0 : 0 ≤ 2 * a2 + a3 + a4 := by positivity
    have h1 : a1 * ρ + (2 * a2 + a3 + a4) * (volume (⋃ i, A.ball i)).toReal ^ (1 / (d : ℝ)) ≤
        ρ * Nu * (5 * (1 + Cx) * (T + wv)) := by
      have e1 : a1 * ρ ≤ T * Nu * ρ := mul_le_mul_of_nonneg_right hpJ hρ0
      have e2 : (2 * a2 + a3 + a4) * (volume (⋃ i, A.ball i)).toReal ^ (1 / (d : ℝ)) ≤
          ((5 + Cx) * Nu) * (wv * ρ) :=
        mul_le_mul (by nlinarith only [hpn, hJn, hHn]) hVρ hVn (by positivity)
      nlinarith only [e1, e2, mul_nonneg hρ0 hNu, mul_nonneg (mul_nonneg hρ0 hNu) hw,
        mul_nonneg (mul_nonneg hρ0 hNu) hT, mul_nonneg (mul_nonneg (mul_nonneg hρ0 hNu) hw) hCx,
        mul_nonneg (mul_nonneg (mul_nonneg hρ0 hNu) hT) hCx]
    calc _ ≤ Cr * (ρ * Nu * (5 * (1 + Cx) * (T + wv))) := mul_le_mul_of_nonneg_left h1 hCr
      _ = (8 * Cr * c₁) * (1 + Cx) * (T + wv) * s * Nu := by rw [hρ]; ring
      _ ≤ C * (1 + Cx) * (T + wv) * s * Nu := by
          have h0 : 0 ≤ (1 + Cx) * (T + wv) * s * Nu := by positivity
          nlinarith only [mul_le_mul_of_nonneg_right hC8 h0]
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hproj x hs (H.restrict hQo hQsub) hε
  refine ⟨g, hQe ▸ hg1, fun y hy => hg2 y (hQe ▸ hy), ?_, hQe ▸ hg3⟩
  intro y hy
  have hy' : y ∈ euclideanBall x (151 / 100 * s) := by
    rw [← eBall_eq_euclideanBall x (by positivity)]
    convert hy using 2; norm_num
  have h1 := hg4 y hy'
  have hQ0 : 0 < (volume (euclideanBall x (155 / 100 * s))).toReal := by
    rw [← hQe]; exact volume_eBall_toReal_pos x (by positivity)
  have h2 : (eLpNorm (fun z => vecEuclideanNorm ((H.restrict hQo hQsub).grad z)) 2
      (volumeOn (euclideanBall x (155 / 100 * s)))).toReal ≤ Cx * Nu :=
    (vec_norm_two_mono hQsub H.gradMemL2).trans hHn
  rw [hQe]
  change vecEuclideanNorm (fun i => euclideanCoordDeriv i g y) ≤ _ at *
  calc _ ≤ Cp * ((eLpNorm (fun z => vecEuclideanNorm ((H.restrict hQo hQsub).grad z)) 2
        (volumeOn (euclideanBall x (155 / 100 * s)))).toReal /
          Real.sqrt (volume (euclideanBall x (155 / 100 * s))).toReal) := h1
    _ ≤ Cp * ((Cx * Nu) / Real.sqrt (volume (euclideanBall x (155 / 100 * s))).toReal) := by
        gcongr
    _ ≤ C * (Cx * Nu) / Real.sqrt (volume (euclideanBall x (155 / 100 * s))).toReal := by
        rw [← mul_div_assoc]
        gcongr


end IsotropicDrift.Construction

end
