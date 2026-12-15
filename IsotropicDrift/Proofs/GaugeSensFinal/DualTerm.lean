/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensFinal.DualSplit
public import IsotropicDrift.Proofs.GaugeSensFinal.FillAvgBounds
public import IsotropicDrift.Proofs.GaugeSensFinal.FieldHolder
public import IsotropicDrift.Proofs.GaugeSensFinal.NormCompare
public import IsotropicDrift.Proofs.GaugeSensFinal.Pairing
import IsotropicDrift.Foundations.GaugeSens.Holder
import IsotropicDrift.Proofs.GaugeSens.MatrixMagnitude
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Proofs.Fill.DualSupport
import PDEFoundation.Measure.VectorForcingZeroExtension

/-!
# The mixed term over the unmarked part

The paper, Section 12. For a pair of potentials `(u, v)` and a coefficient
difference `B`, with the weak gauge identity `∫_{D₀} ∇φ · B∇u = -∫_{D₀} φ Res · ∇u` for tests `φ`
vanishing outside a compact subset of `D₀`, the integral `∫_{D₀} ∇v · B ∇u` splits through
`v = Φ'v + w` into a Hölder term on `D₀^♭` and a residual term estimated by Sobolev's inequality.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal NNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The mixed term over the unmarked part (Section 12). The Sobolev constant `Cs`
depends only on `d`. -/
theorem dual_term_bound (hd : 3 ≤ d) :
    ∃ Cs : ℝ≥0, ∀ {κ : KitConstants d} {p : ConstructionParams d}
      {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
      {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d},
      FillISpec κ p Φ L Ls → κ.Standing p →
      ∀ {n : ℕ} {I : Set (Label d)} {Q D Dflat : Set (Vec d)},
      FillHypI p n I Q → (∀ β ∈ I, 0 < β.radius) → MeasurableSet Q → volume Q ≠ 0 →
      volume Q ≠ ⊤ → FillMeas L Ls I Q → MeasurableSet D → D ⊆ Q →
      closure (fillBalls I 9) ⊆ D → MeasurableSet Dflat → Dflat ⊆ D →
      Dflat =ᵐ[volume] D \ fillBalls I 6 →
      ∀ (u v : H1Function Q) (B : Vec d → Mat d) (Res : Vec d → Vec d) {Bm : ℝ},
      AEStronglyMeasurable B (volume.restrict Q) →
      (∀ᵐ x ∂volume.restrict Q, matOpNorm (B x) ≤ Bm) →
      MemLp (fun x => vecEuclideanNorm (Res x)) (d : ℕ) (volume.restrict D) →
      (∀ (φ : H10Function Q) (K : Set (Vec d)), IsCompact K → K ⊆ D →
        (∀ᵐ x ∂volume.restrict Q, x ∉ K → φ.toFun x = 0) →
        (∫ x in D, vecDot (matVecMul (B x) (u.grad x)) (φ.grad x)) =
          -(∫ x in D, φ.toFun x * vecDot (Res x) (u.grad x))) →
      ∀ {Lu Lv Nu Nv : ℝ},
      avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (Dflat.indicator fun x => vecEuclideanNorm (u.grad x)) ≤
        ENNReal.ofReal Lu →
      avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (Dflat.indicator fun x => vecEuclideanNorm (v.grad x)) ≤
        ENNReal.ofReal Lv →
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volume.restrict D) ≤ ENNReal.ofReal Nu →
      eLpNorm (fun x => vecEuclideanNorm (v.grad x)) 2 (volume.restrict D) ≤ ENNReal.ofReal Nv →
      ENNReal.ofReal |(∫ x in D, vecDot (v.grad x) (matVecMul (B x) (u.grad x))) / volume.real Q| ≤
        ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Lv * ENNReal.ofReal Lu *
            avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
              (Dflat.indicator fun x => matOpNorm (B x)) +
          (volume Q)⁻¹ * (Cs : ℝ≥0∞) *
            (ENNReal.ofReal Nv + ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Lv *
              ENNReal.ofReal (volume.real Q ^ (1 / 2 : ℝ))) *
            eLpNorm (fun x => vecEuclideanNorm (Res x)) (d : ℕ) (volume.restrict D) *
            ENNReal.ofReal Nu := by
  obtain ⟨Cs, hCs⟩ := Foundations.GaugeSens.residual_integral_le d hd
  refine ⟨Cs, ?_⟩
  intro κ p Φ L Ls hspec hst n I Q D Dflat hI hpos hQ hQ0 hfin hmeas hD hDQ hcl hDf hDfD hDfae
    u v B Res Bm hBm hBb hres hid Lu Lv Nu Nv hLu hLv hNu hNv
  have hv2 : VecMemLp 2 Q v.grad := v.gradMemL2
  have hu2 : VecMemLp 2 Q u.grad := u.gradMemL2
  have hDfQ : Dflat ⊆ Q := hDfD.trans hDQ
  have ht : ((4 * d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hΛ : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (fun x => vecEuclideanNorm ((D \ fillBalls I 6).indicator v.grad x)) ≤ ENNReal.ofReal Lv := by
    rw [vecEuclideanNorm_indicator, ← avgLpNorm_indicator_congr_set hDfae]
    exact hLv
  obtain ⟨hV4, -, hVavg, -⟩ :=
    fill_split_avg_bound hd hspec hst hI hpos hQ hQ0 hfin hmeas hD hDQ hcl hv2 hΛ
  obtain ⟨hLs2, hL2⟩ := fillLs_memLp_two hd hspec hst hI hfin hmeas hv2
  obtain ⟨w, hw1, -, hw3⟩ := exists_dual_split hspec hst hI hQ v
  have hu4 : VecMemLp ((4 * d : ℕ) : ℝ≥0∞) Q (Dflat.indicator u.grad) := by
    refine vecMemLp_of_vecLpNorm_lt_top (fillVecMemLp_indicator hDf hu2) ?_
    have hm := (GradMemLpOn.memLp_vecEuclideanNorm
      (show GradMemLpOn Q 2 (Dflat.indicator u.grad) from fillVecMemLp_indicator hDf hu2)).aestronglyMeasurable
    refine eLpNorm_lt_top_of_avgLpNorm_lt_top ht hQ0 hfin hm ?_
    rw [vecEuclideanNorm_indicator]
    exact lt_of_le_of_lt hLu ENNReal.ofReal_lt_top
  -- the matrix field
  have hBxi : ∀ᵐ x ∂volume.restrict Q, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (B x) ξ) ≤ Bm * vecEuclideanNorm ξ := by
    filter_upwards [hBb] with x hx ξ
    exact (vecEuclideanNorm_matVecMul_le (B x) ξ).trans
      (mul_le_mul_of_nonneg_right hx (vecEuclideanNorm_nonneg _))
  have hrD : volume.restrict D ≤ volume.restrict Q := Measure.restrict_mono_set _ hDQ
  have hBD : AEStronglyMeasurable B (volume.restrict D) := hBm.mono_measure hrD
  have hBxiD : ∀ᵐ x ∂volume.restrict D, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (B x) ξ) ≤ Bm * vecEuclideanNorm ξ :=
    ae_restrict_of_ae_restrict_of_subset hDQ hBxi
  -- the Hölder term on the flat part
  have hμfin : IsFiniteMeasure ((volume Q)⁻¹ • volume.restrict Q) :=
    ⟨by
      simp only [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        smul_eq_mul, ENNReal.inv_mul_cancel hQ0 hfin, ENNReal.one_lt_top]⟩
  have hBk : MemLp (Dflat.indicator fun x => matOpNorm (B x))
      (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) ((volume Q)⁻¹ • volume.restrict Q) := by
    refine MemLp.of_bound ?_ Bm ?_
    · exact ((continuous_matOpNorm).comp_aestronglyMeasurable
        (hBm.mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left _))).indicator hDf
    · filter_upwards [Measure.ae_smul_measure hBb (volume Q)⁻¹] with x hx
      by_cases hxD : x ∈ Dflat
      · rw [indicator_of_mem hxD, Real.norm_eq_abs, abs_of_nonneg (matOpNorm_nonnegative _)]
        exact hx
      · rw [indicator_of_notMem hxD, norm_zero]
        exact (matOpNorm_nonnegative _).trans hx
  have hH := avg_field_integral_le hd hDf hDfQ hQ0 (A := D.indicator (L I Q v.grad))
    (C := Dflat.indicator u.grad) (B := B) hV4 hu4 hBk
  have hHint : (∫ x in Dflat, vecDot (D.indicator (L I Q v.grad) x)
      (matVecMul (B x) (Dflat.indicator u.grad x))) =
      ∫ x in Dflat, vecDot (L I Q v.grad x) (matVecMul (B x) (u.grad x)) :=
    setIntegral_congr_fun hDf fun x hx => by
      rw [indicator_of_mem (hDfD hx), indicator_of_mem hx]
  rw [hHint] at hH
  have hAv : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (Dflat.indicator fun x => vecEuclideanNorm (D.indicator (L I Q v.grad) x)) ≤
      ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Lv :=
    (avgLpNorm_indicator_le hDf _ _).trans hVavg
  have hCv : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (Dflat.indicator fun x => vecEuclideanNorm (Dflat.indicator u.grad x)) ≤
      ENNReal.ofReal Lu := by
    rw [vecEuclideanNorm_indicator, indicator_indicator, inter_self]
    exact hLu
  have hT1 : ENNReal.ofReal |(∫ x in Dflat, vecDot (L I Q v.grad x)
      (matVecMul (B x) (u.grad x))) / volume.real Q| ≤
      ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Lv * ENNReal.ofReal Lu *
        avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
          (Dflat.indicator fun x => matOpNorm (B x)) :=
    hH.trans (mul_le_mul' (mul_le_mul' hAv hCv) le_rfl)
  -- splitting of the integral over D
  have hL2D : VecMemLp 2 D (L I Q v.grad) := fun i => (hL2 i).mono_measure hrD
  have hu2D : VecMemLp 2 D u.grad := fun i => (hu2 i).mono_measure hrD
  have hw2D : VecMemLp 2 D w.grad := fun i => (w.gradMemL2 i).mono_measure hrD
  have hgV := integrable_vecDot_matVecMul (B := B) hL2D hu2D hBD hBxiD
  have hgW := integrable_vecDot_matVecMul (B := B) hw2D hu2D hBD hBxiD
  have hsplit : (∫ x in D, vecDot (v.grad x) (matVecMul (B x) (u.grad x))) =
      (∫ x in D, vecDot (L I Q v.grad x) (matVecMul (B x) (u.grad x))) +
        ∫ x in D, vecDot (w.grad x) (matVecMul (B x) (u.grad x)) := by
    rw [← integral_add hgV hgW]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDQ hw1] with x hx
    have e : v.grad x = L I Q v.grad x + w.grad x := by rw [hx]; abel
    rw [e]
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hK8 : closure (fillBalls I 8) ⊆ D :=
    (closure_fillBalls_eight_subset_nine hI.1 hpos).trans (subset_closure.trans hcl)
  have hgauge := hid w (closure (fillBalls I 8)) (isCompact_closure_fillBalls hI.1 8) hK8 hw3
  have hW : (∫ x in D, vecDot (w.grad x) (matVecMul (B x) (u.grad x))) =
      -(∫ x in D, w.toFun x * vecDot (Res x) (u.grad x)) := by
    rw [← hgauge]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact vecDot_comm _ _
  have hb6 : ∀ᵐ x ∂volume, x ∈ fillBalls I 6 → L I Q v.grad x = 0 ∧ Ls I Q v.grad x = 0 :=
    (hspec hst n I Q hI).2.2.1 v.grad (fillDomL_of_two hd hfin hv2)
  have hVflat : (∫ x in D, vecDot (L I Q v.grad x) (matVecMul (B x) (u.grad x))) =
      ∫ x in Dflat, vecDot (L I Q v.grad x) (matVecMul (B x) (u.grad x)) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hD.nullMeasurableSet hDfD ?_
    filter_upwards [hDfae, hb6] with x hx h6 hxD
    have h6' : x ∈ fillBalls I 6 := by
      by_contra hn
      exact hxD.2 (hx.symm ▸ (⟨hxD.1, hn⟩ : x ∈ D \ fillBalls I 6))
    rw [(h6 h6').1]
    simp [vecDot]
  -- the gradient of the correction
  have hVeq : ∀ᵐ x ∂volume.restrict Q, x ∈ Q \ closure (fillBalls I 8) →
      L I Q v.grad x = v.grad x :=
    ae_restrict_of_ae ((hspec hst n I Q hI).2.1 v.grad (fillDomL_of_two hd hfin hv2))
  have ham : AEStronglyMeasurable (fun x => vecEuclideanNorm (D.indicator v.grad x))
      (volume.restrict Q) :=
    (GradMemLpOn.memLp_vecEuclideanNorm
      (show GradMemLpOn Q 2 (D.indicator v.grad) from fillVecMemLp_indicator hD hv2)).aestronglyMeasurable
  have hbm : AEStronglyMeasurable (fun x => vecEuclideanNorm (D.indicator (L I Q v.grad) x))
      (volume.restrict Q) :=
    (GradMemLpOn.memLp_vecEuclideanNorm
      (show GradMemLpOn Q 2 (D.indicator (L I Q v.grad)) from
        fillVecMemLp_indicator hD hL2)).aestronglyMeasurable
  have hpt : ∀ᵐ x ∂volume.restrict Q, ‖vecEuclideanNorm (w.grad x)‖ ≤
      vecEuclideanNorm (D.indicator v.grad x) +
        vecEuclideanNorm (D.indicator (L I Q v.grad) x) := by
    filter_upwards [hw1, hVeq, ae_restrict_mem hQ] with x hx hVx hxQ
    rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD, indicator_of_mem hxD, hx, sub_eq_add_neg]
      refine (vecEuclideanNorm_add_le _ _).trans ?_
      rw [vecEuclideanNorm_neg]
    · have h8 : x ∉ closure (fillBalls I 8) := fun h => hxD (hK8 h)
      rw [hx, hVx ⟨hxQ, h8⟩, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)
  have hwN : eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict Q) ≤
      ENNReal.ofReal Nv + ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Lv *
        ENNReal.ofReal (volume.real Q ^ (1 / 2 : ℝ)) := by
    have hwm : AEStronglyMeasurable (fun x => vecEuclideanNorm (w.grad x)) (volume.restrict Q) :=
      (GradMemLpOn.memLp_vecEuclideanNorm
        (show GradMemLpOn Q 2 w.grad from w.gradMemL2)).aestronglyMeasurable
    refine (eLpNorm_mono_ae_real hwm hpt).trans ((eLpNorm_add_le (by norm_num)).trans ?_)
    have e1 : eLpNorm (fun x => vecEuclideanNorm (D.indicator v.grad x)) 2 (volume.restrict Q) =
        eLpNorm (fun x => vecEuclideanNorm (v.grad x)) 2 (volume.restrict D) := by
      rw [vecEuclideanNorm_indicator, eLpNorm_indicator_eq_eLpNorm_restrict hD,
        Measure.restrict_restrict_of_subset hDQ]
    have e2 := (eLpNorm_two_le_avgLpNorm_four hd hQ0 hfin hbm).trans
      (mul_le_mul_right hVavg (ENNReal.ofReal (volume.real Q ^ (1 / 2 : ℝ))))
    rw [e1]
    refine add_le_add hNv (e2.trans_eq ?_)
    ring
  have hT2 : ENNReal.ofReal |(∫ x in D, w.toFun x * vecDot (Res x) (u.grad x)) / volume.real Q| ≤
      (volume Q)⁻¹ * (Cs : ℝ≥0∞) *
        (ENNReal.ofReal Nv + ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Lv *
          ENNReal.ofReal (volume.real Q ^ (1 / 2 : ℝ))) *
        eLpNorm (fun x => vecEuclideanNorm (Res x)) (d : ℕ) (volume.restrict D) *
        ENNReal.ofReal Nu :=
    (hCs hDQ u w Res hres).trans
      (mul_le_mul' (mul_le_mul_left (mul_le_mul_right hwN _) _) hNu)
  rw [hsplit, hW, hVflat, ← sub_eq_add_neg, sub_div]
  refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add hT1 hT2

end IsotropicDrift.Construction

end
