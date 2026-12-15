/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Structure.NegGlobal
public import IsotropicDrift.Frozen.Defs.NegNorm
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Foundations.PoincareForms.ZeroPoincareCube

/-!
# The negative-norm estimate on the triadic cube (Section 3, Section 15)

If `ρ` has bounded oscillation about `ρ₁` on `□_m`, has averages within `ε` of `ρ₁` on the cubes of a
tiling by cubes of side `3^l`, and `|ρ₁ - ρ̄| ≤ δ`, then
`3^{-m} ‖ρ - ρ̄‖_{W̲^{-1,∞}(□_m)} ≤ C_d (ε + δ) + B 2^d √d 3^{l-m}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction.StructureInternal

open IsotropicDrift.DriftLimit

variable {d : ℕ}

private theorem neg_real_chain {V A G CP R ε δ B K s s1 : ℝ} (hV : 0 < V) (hG : G ≤ V)
    (hA : A ≤ CP * R * G) (hCP : 0 ≤ CP) (hR : 0 ≤ R)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hs : |s| ≤ ε * A + B * K * G) (hs1 : |s1| ≤ δ * A) :
    |s + s1| / V ≤ (ε + δ) * CP * R + B * K := by
  rw [div_le_iff₀ hV]
  have h1 : |s + s1| ≤ ε * A + B * K * G + δ * A := (abs_add_le _ _).trans (by linarith only [hs, hs1])
  have h2 : (ε + δ) * A ≤ (ε + δ) * (CP * R * G) := mul_le_mul_of_nonneg_left hA (by linarith only [hε, hδ])
  have h3 : (ε + δ) * (CP * R * G) ≤ (ε + δ) * (CP * R) * V := by
    have : 0 ≤ (ε + δ) * (CP * R) := by positivity
    nlinarith only [this, hG]
  have h4 : B * K * G ≤ B * K * V := mul_le_mul_of_nonneg_left hG (by positivity)
  nlinarith only [h1, h2, h3, h4]

private theorem toReal_eLpNorm_one' {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) : (eLpNorm f 1 μ).toReal = ∫ x, ‖f x‖ ∂μ := by
  rw [eLpNorm_one_eq_lintegral_enorm hf]
  exact (integral_norm_eq_lintegral_enorm hf).symm

/-- The gradient and function integrals on a cube from the underlined `L¹` conditions. -/
private theorem avg_one_facts {CP : ℝ} (hCP : 0 < CP)
    (hP : ∀ p : ℝ, 1 ≤ p → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ u : PDE.W1pFunction (cube x R) (ENNReal.ofReal p), u.HasSupportedSmoothApproximation →
        avgLpNorm (ENNReal.ofReal p) (cube x R) u.toFun ≤
          ENNReal.ofReal (CP * R) *
            avgLpNorm (ENNReal.ofReal p) (cube x R) (fun y => PDE.vecEuclideanNorm (u.grad y)))
    {x : PDE.Vec d} {R : ℝ} (hR : 0 < R) (φ : PDE.W1pFunction (cube x R) 1)
    (hφ : φ.HasSupportedSmoothApproximation)
    (hg : avgLpNorm 1 (cube x R) (fun y => PDE.vecEuclideanNorm (φ.grad y)) ≤ 1) :
    (∫ y in cube x R, PDE.vecEuclideanNorm (φ.grad y)) ≤ volume.real (cube x R) ∧
    (∫ y in cube x R, |φ.toFun y|) ≤
      CP * R * ∫ y in cube x R, PDE.vecEuclideanNorm (φ.grad y) := by
  have hvpos : 0 < volume (cube x R) := Foundations.PoincareForms.volume_cube_pos x hR
  have hvtop : volume (cube x R) < ⊤ := Foundations.PoincareForms.volume_cube_lt_top x hR
  have hgradi : Integrable (fun y => PDE.vecEuclideanNorm (φ.grad y)) (volume.restrict (cube x R)) :=
    memLp_one_iff_integrable.mp φ.gradMemLp.memLp_vecEuclideanNorm
  have hφi : Integrable φ.toFun (volume.restrict (cube x R)) := memLp_one_iff_integrable.mp φ.memLp
  have hfin : eLpNorm (fun y => PDE.vecEuclideanNorm (φ.grad y)) 1 (volume.restrict (cube x R)) ≠ ⊤ :=
    (memLp_one_iff_integrable.mpr hgradi).eLpNorm_lt_top.ne
  have hnorm (f : PDE.Vec d → ℝ) : avgLpNorm 1 (cube x R) f =
      (volume (cube x R))⁻¹ * eLpNorm f 1 (volume.restrict (cube x R)) := by
    rw [Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm 1 hvtop.ne]
    simp only [div_one, ENNReal.toReal_one, ENNReal.rpow_one]
  have e1 : eLpNorm (fun y => PDE.vecEuclideanNorm (φ.grad y)) 1 (volume.restrict (cube x R)) ≤
      volume (cube x R) := by
    rw [hnorm] at hg
    calc _ = volume (cube x R) * ((volume (cube x R))⁻¹ *
          eLpNorm (fun y => PDE.vecEuclideanNorm (φ.grad y)) 1 (volume.restrict (cube x R))) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hvpos.ne' hvtop.ne, one_mul]
      _ ≤ volume (cube x R) * 1 := by gcongr
      _ = _ := mul_one _
  have hP1 : ∀ u : PDE.W1pFunction (cube x R) 1, u.HasSupportedSmoothApproximation →
      avgLpNorm 1 (cube x R) u.toFun ≤ ENNReal.ofReal (CP * R) *
        avgLpNorm 1 (cube x R) (fun y => PDE.vecEuclideanNorm (u.grad y)) := by
    have h := hP 1 le_rfl x R hR
    rwa [ENNReal.ofReal_one] at h
  have e2 := hP1 φ hφ
  rw [hnorm, hnorm, mul_left_comm] at e2
  have e2' : eLpNorm φ.toFun 1 (volume.restrict (cube x R)) ≤ ENNReal.ofReal (CP * R) *
      eLpNorm (fun y => PDE.vecEuclideanNorm (φ.grad y)) 1 (volume.restrict (cube x R)) := by
    calc _ = volume (cube x R) * ((volume (cube x R))⁻¹ *
          eLpNorm φ.toFun 1 (volume.restrict (cube x R))) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hvpos.ne' hvtop.ne, one_mul]
      _ ≤ volume (cube x R) * ((volume (cube x R))⁻¹ * (ENNReal.ofReal (CP * R) *
          eLpNorm (fun y => PDE.vecEuclideanNorm (φ.grad y)) 1 (volume.restrict (cube x R)))) := by
          gcongr
      _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hvpos.ne' hvtop.ne, one_mul]
  refine ⟨?_, ?_⟩
  · have := ENNReal.toReal_mono hvtop.ne e1
    rw [toReal_eLpNorm_one' hgradi.aestronglyMeasurable] at this
    simpa only [Real.norm_eq_abs, abs_of_nonneg (PDE.vecEuclideanNorm_nonneg _), Measure.real] using this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) e2'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity [hCP, hR]),
      toReal_eLpNorm_one' hφi.aestronglyMeasurable,
      toReal_eLpNorm_one' hgradi.aestronglyMeasurable] at this
    simpa only [Real.norm_eq_abs, abs_of_nonneg (PDE.vecEuclideanNorm_nonneg _)] using this

private theorem tile_center_eq (l q : ℕ) (j : Fin d → Fin (2 * q + 1)) :
    latticePoint (tileCenter (0 : Fin d → ℤ) l q j) =
      (3 : ℝ) ^ l • latticePoint (fun i => ((j i : ℕ) : ℤ) - q) := by
  funext i
  simp only [latticePoint, tileCenter, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  ring

/-- The negative-norm estimate on `□_m` from an oscillation bound and tile averages. -/
theorem negNorm_cube_bound (hd : 2 ≤ d) : ∃ CP : ℝ, 0 < CP ∧
    ∀ (m l : ℕ), l ≤ m → ∀ (ρ : PDE.Vec d → ℝ) (ρ₁ ρbar B ε δ : ℝ), Continuous ρ →
      0 ≤ ε → 0 ≤ δ → 0 ≤ B → (∀ x ∈ triadicCube d m, |ρ x - ρ₁| ≤ B) →
      (∀ z : Fin d → ℤ, cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l) ⊆ triadicCube d m →
        |(⨍ x in cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l), ρ x) - ρ₁| ≤ ε) →
      |ρ₁ - ρbar| ≤ δ →
      ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * negNorm (triadicCube d m) (fun x => ρ x - ρbar) ≤
        ENNReal.ofReal (CP * (ε + δ) + B * (2 ^ d * (Real.sqrt d * 3 ^ l)) / 3 ^ m) := by
  obtain ⟨CP, hCP, hP⟩ := Foundations.PoincareForms.exists_poincare_zeroBoundary_cube_avg d hd
  refine ⟨CP, hCP, fun m l hl ρ ρ₁ ρbar B ε δ hρc hε0 hδ0 hB0 hB htile hmean => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * q + 1 = 3 ^ (m - l) := by
    obtain ⟨k, hk⟩ := (Odd.pow (by decide : Odd 3) : Odd (3 ^ (m - l)))
    exact ⟨k, hk.symm⟩
  have hR : (3 : ℝ) ^ m = ((2 * q + 1 : ℕ) : ℝ) * 3 ^ l := by
    rw [hq]
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hl]
  have hRpos : (0 : ℝ) < 3 ^ m := by positivity
  have hU : triadicCube d m = cube (latticePoint (0 : Fin d → ℤ)) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l) := by
    rw [← hR, triadicCube]
    congr 1
    funext i
    simp [latticePoint]
  have hRq : (0 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) * 3 ^ l := hR ▸ hRpos
  rw [hU] at hB htile ⊢
  rw [hR]
  set Rq : ℝ := ((2 * q + 1 : ℕ) : ℝ) * 3 ^ l with hRqdef
  set K : ℝ := 2 ^ d * (Real.sqrt d * 3 ^ l) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hvol : 0 < volume.real (cube (latticePoint (0 : Fin d → ℤ)) Rq) :=
    ENNReal.toReal_pos (Foundations.PoincareForms.volume_cube_pos _ hRq).ne'
      (Foundations.PoincareForms.volume_cube_lt_top _ hRq).ne
  have key : negNorm (cube (latticePoint (0 : Fin d → ℤ)) Rq) (fun x => ρ x - ρbar) ≤
      ENNReal.ofReal ((ε + δ) * CP * Rq + B * K) := by
    unfold negNorm
    refine iSup_le fun φ => iSup_le fun hφ => iSup_le fun hg => iSup_le fun hint =>
      ENNReal.ofReal_le_ofReal ?_
    have hUm : MeasurableSet (cube (latticePoint (0 : Fin d → ℤ)) Rq) := (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    have : IsFiniteMeasure (volume.restrict (cube (latticePoint (0 : Fin d → ℤ)) Rq)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact Foundations.PoincareForms.volume_cube_lt_top _ hRq⟩
    obtain ⟨hG, hA⟩ := avg_one_facts hCP hP hRq φ hφ hg
    have hφi : Integrable φ.toFun (volume.restrict (cube (latticePoint (0 : Fin d → ℤ)) Rq)) := memLp_one_iff_integrable.mp φ.memLp
    have hbd : ∀ᵐ x ∂volume.restrict (cube (latticePoint (0 : Fin d → ℤ)) Rq), ‖ρ x - ρ₁‖ ≤ B :=
      (ae_restrict_iff' hUm).2 (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]; exact hB x hx)
    have hgφ : Integrable (fun x => (ρ x - ρ₁) * φ.toFun x) (volume.restrict (cube (latticePoint (0 : Fin d → ℤ)) Rq)) :=
      (hφi.norm.const_mul B).mono' ((hρc.sub continuous_const).aestronglyMeasurable.mul
        hφi.aestronglyMeasurable)
        (hbd.mono fun x hx => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hε' : ∀ j : Fin d → Fin (2 * q + 1),
        |∫ x in cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l), (ρ x - ρ₁)| ≤
          ε * volume.real (cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l)) := by
      intro j
      have hc := tile_center_eq l q j
      rw [hc]
      set Q := cube ((3 : ℝ) ^ l • latticePoint (fun i => ((j i : ℕ) : ℤ) - q)) ((3 : ℝ) ^ l) with hQ
      have hQU : Q ⊆ (cube (latticePoint (0 : Fin d → ℤ)) Rq) := by
        have := tile_subset l q j
        rwa [hc] at this
      have hQpos : 0 < volume.real Q :=
        ENNReal.toReal_pos (Foundations.PoincareForms.volume_cube_pos _ (by positivity)).ne'
          (Foundations.PoincareForms.volume_cube_lt_top _ (by positivity)).ne
      have hQfin : volume Q < ⊤ := Foundations.PoincareForms.volume_cube_lt_top _ (by positivity)
      have hint1 : IntegrableOn ρ Q := by
        have : IsCompact (closure Q) := by
          rw [hQ, Foundations.PoincareForms.cube_eq_metric_ball _ (by positivity)]
          exact isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure
            (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
        exact (hρc.continuousOn.integrableOn_compact this).mono_set subset_closure
      have hz := htile (fun i => ((j i : ℕ) : ℤ) - q) hQU
      rw [setAverage_eq, smul_eq_mul] at hz
      rw [integral_sub hint1 (integrableOn_const hQfin.ne), setIntegral_const, smul_eq_mul]
      have : (∫ x in Q, ρ x) - volume.real Q * ρ₁ =
          volume.real Q * ((volume.real Q)⁻¹ * (∫ x in Q, ρ x) - ρ₁) := by
        field_simp
      rw [this, abs_mul, abs_of_pos hQpos, mul_comm]
      exact mul_le_mul_of_nonneg_right hz hQpos.le
    have hs := neg_tiles_bound l q rfl φ (g := fun x => ρ x - ρ₁) (hρc.sub continuous_const)
      hB hε0 hε'
    have hs1 : |(ρ₁ - ρbar) * ∫ x in (cube (latticePoint (0 : Fin d → ℤ)) Rq), φ.toFun x| ≤ δ * ∫ x in (cube (latticePoint (0 : Fin d → ℤ)) Rq), |φ.toFun x| := by
      rw [abs_mul]
      exact mul_le_mul hmean abs_integral_le_integral_abs (abs_nonneg _) hδ0
    have hsplit : ∫ x in (cube (latticePoint (0 : Fin d → ℤ)) Rq), (ρ x - ρbar) * φ.toFun x =
        (∫ x in (cube (latticePoint (0 : Fin d → ℤ)) Rq), (ρ x - ρ₁) * φ.toFun x) + (ρ₁ - ρbar) * ∫ x in (cube (latticePoint (0 : Fin d → ℤ)) Rq), φ.toFun x := by
      rw [← integral_const_mul, ← integral_add hgφ (hφi.const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      ring
    have hgradi : Integrable (fun x => PDE.vecEuclideanNorm (φ.grad x)) (volume.restrict (cube (latticePoint (0 : Fin d → ℤ)) Rq)) :=
      memLp_one_iff_integrable.mp φ.gradMemLp.memLp_vecEuclideanNorm
    have hchain := neg_real_chain (V := volume.real (cube (latticePoint (0 : Fin d → ℤ)) Rq)) hvol hG hA hCP.le hRq.le hε0 hδ0 hB0 hK0
      hs hs1
    rw [setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hvol)]
    have h2 : |∫ x in (cube (latticePoint (0 : Fin d → ℤ)) Rq), (ρ x - ρbar) * φ.toFun x| / volume.real (cube (latticePoint (0 : Fin d → ℤ)) Rq) ≤ _ := hsplit ▸ hchain
    rw [inv_mul_eq_div]
    exact h2
  calc ENNReal.ofReal Rq⁻¹ * negNorm (cube (latticePoint (0 : Fin d → ℤ)) Rq) (fun x => ρ x - ρbar)
      ≤ ENNReal.ofReal Rq⁻¹ * ENNReal.ofReal ((ε + δ) * CP * Rq + B * K) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hRq.le)]
      congr 1
      field_simp
