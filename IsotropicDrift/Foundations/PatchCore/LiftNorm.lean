/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.Poincare.RoundAnnulus
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Scaling.Affine

/-!
# Plain norm estimate of the annular lift

The (L^{2d}) bound in Section 11 follows from the
volume-normalized estimate in Section 8 and the annulus volumes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE PoincareForms Scaling

variable {d : ℕ}

private theorem patch_eAnnulus_eq_roundAnnulus (x : Vec d) {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) : eAnnulus x r R = roundAnnulus x r R :=
  ext fun _ => (mem_roundAnnulus hr hR).symm

private theorem patch_annulus_volume (x : Vec d) {R a b : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 < b) :
    volume (eAnnulus x (a * R) (b * R)) =
      ENNReal.ofReal (R ^ d) * volume (eAnnulus (0 : Vec d) a b) := by
  have he : affineDomain x R (roundAnnulus (0 : Vec d) a b) =
      roundAnnulus x (a * R) (b * R) := by
    rw [affineDomain, smul_roundAnnulus hR, smul_zero, translateSet_roundAnnulus, zero_add,
      mul_comm R a, mul_comm R b]
  rw [patch_eAnnulus_eq_roundAnnulus x (mul_nonneg ha hR.le) (mul_pos hb hR),
    ← he, volume_affineDomain _ hR, ← patch_eAnnulus_eq_roundAnnulus _ ha hb]

private theorem rpow_volume_annulus_ratio {x : Vec d} {R : ℝ} (hR : 0 < R) (e : ℝ) :
    (volume (clearAplus x R)) ^ e * ((volume (clearA x R)) ^ e)⁻¹ =
      (volume (clearAplus (0 : Vec d) 1)) ^ e *
        ((volume (clearA (0 : Vec d) 1)) ^ e)⁻¹ := by
  have hscale : 0 < ENNReal.ofReal (R ^ d) := ENNReal.ofReal_pos.mpr (pow_pos hR _)
  have hscale' := ENNReal.rpow_pos (p := e) hscale ENNReal.ofReal_ne_top
  have hscale'' := ENNReal.rpow_ne_top_of_nonneg' (y := e) hscale ENNReal.ofReal_ne_top
  have hvol (z : Vec d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
      volume (eAnnulus z a b) ≠ ⊤ := by
    rw [patch_eAnnulus_eq_roundAnnulus z ha hb]
    exact (volume_roundAnnulus_lt_top _ _ hb.le).ne
  unfold clearAplus clearA
  rw [patch_annulus_volume x hR (by norm_num) (by norm_num),
    patch_annulus_volume x hR (by norm_num) (by norm_num),
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hvol _ (by norm_num) (by norm_num)),
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hvol _ (by norm_num) (by norm_num))]
  simp only [mul_one]
  rw [ENNReal.mul_inv (Or.inl hscale'.ne') (Or.inl hscale''), ← mul_mul_mul_comm,
    ENNReal.mul_inv_cancel hscale'.ne' hscale'', one_mul]

/-- The unnormalized lift bound in Section 11 derived using the
normalized bound of Section 8. The constant depends only on
the dimension and the constant of the supplied lift. -/
theorem annular_lift_vecLpNorm_le (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d)
      (lift : Set (Label d) → Vec d → ℝ → ℕ → (Vec d → ℝ) → Vec d → Vec d),
      LiftSpec κ p lift → κ.Standing p →
      ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ (x : Vec d) (R : ℝ) (k : ℕ), ClearHyp p n Bs x R k →
      ∀ g : Vec d → ℝ, ClearDomain (obstacleSet Bs) x R g →
        vecLpNorm (2 * d : ℕ) univ (lift Bs x R k g) ≤
          ENNReal.ofReal (C * R) * eLpNorm g (2 * d : ℕ)
            (volume.restrict (clearA x R \ obstacleSet Bs)) := by
  let q : ℝ≥0∞ := (2 * d : ℕ)
  let e : ℝ := (1 / q).toReal
  let T (a b : ℝ) := volume (eAnnulus (0 : Vec d) a b)
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  have hdpos : 0 < d := by omega
  have hpos (x : Vec d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
      0 < volume (eAnnulus x a b) := by
    rw [patch_eAnnulus_eq_roundAnnulus x ha (ha.trans_lt hab)]
    exact volume_roundAnnulus_pos hdpos x ha hab
  have hfin (x : Vec d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
      volume (eAnnulus x a b) ≠ ⊤ := by
    rw [patch_eAnnulus_eq_roundAnnulus x ha hb]
    exact (volume_roundAnnulus_lt_top x a hb.le).ne
  let K := (T 1.08 1.62) ^ e * ((T 1.10 1.60) ^ e)⁻¹
  have hPpos : 0 < T 1.08 1.62 := hpos _ (by norm_num) (by norm_num)
  have hApos : 0 < T 1.10 1.60 := hpos _ (by norm_num) (by norm_num)
  have hPfin : T 1.08 1.62 ≠ ⊤ := hfin _ (by norm_num) (by norm_num)
  have hAfin : T 1.10 1.60 ≠ ⊤ := hfin _ (by norm_num) (by norm_num)
  have hK : 0 < K := ENNReal.mul_pos
    (ENNReal.rpow_pos hPpos hPfin).ne'
    (ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg he hAfin)).ne'
  have hKfin : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg he hPfin)
    (ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos_of_nonneg hApos he).ne')
  refine ⟨K.toReal * κ.C, mul_pos ((ENNReal.toReal_pos_iff).mpr ⟨hK, hKfin.lt_top⟩)
    (zero_lt_one.trans_le κ.one_le_C), ?_⟩
  intro p lift hLift hκ n Bs hBs x R k hk g hg
  let A := clearA x R
  let Ap := clearAplus x R
  let a := lift Bs x R k g
  let O := obstacleSet Bs
  have hR : 0 < R := hk.1
  obtain ⟨_, _, ⟨S, _, hSA, hsupp⟩, _, hnorm⟩ := (hLift hκ n Bs hBs x R k hk).1 g hg
  have hAp_pos : 0 < volume Ap := hpos _ (by positivity) (by linarith only [hR])
  have hAp_fin : volume Ap ≠ ⊤ := hfin _ (by positivity) (by positivity)
  have hA_fin : volume A ≠ ⊤ := hfin _ (by positivity) (by positivity)
  have hAp_meas : MeasurableSet Ap := by
    change MeasurableSet (eAnnulus x (1.08 * R) (1.62 * R))
    rw [patch_eAnnulus_eq_roundAnnulus _ (by positivity) (by positivity)]
    exact (isOpen_roundAnnulus _ _ _).measurableSet
  have hO_meas : MeasurableSet O := isClosed_closure.measurableSet
  have hload : eLpNorm (Oᶜ.indicator fun y => |g y|) q (volume.restrict A) =
      eLpNorm g q (volume.restrict (A \ O)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hO_meas.compl,
      Measure.restrict_restrict hO_meas.compl]
    rw [inter_comm, ← Set.sdiff_eq]
    simpa only [Real.norm_eq_abs] using (eLpNorm_norm g hg.1.aestronglyMeasurable (p := q))
  have hglobal : vecLpNorm q univ a = vecLpNorm q Ap a := by
    rw [vecLpNorm, vecLpNorm, Measure.restrict_univ, ← eLpNorm_indicator_eq_eLpNorm_restrict hAp_meas]
    apply eLpNorm_congr_ae
    filter_upwards [hsupp] with y hy
    by_cases h : y ∈ Ap
    · rw [indicator_of_mem h]
    · change y ∉ S → a y = 0 at hy
      rw [indicator_of_notMem h, hy (fun hyS => h (hSA hyS)), vecEuclideanNorm_eq_zero_iff.mpr rfl]
  have hq : q ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
    dsimp only [q]
    exact_mod_cast (show 2 * d ≤ 4 * d by omega)
  have hnorm' : avgLpNorm q Ap (fun y => vecEuclideanNorm (a y)) ≤
      ENNReal.ofReal (κ.C * R) * avgLpNorm q A (Oᶜ.indicator fun y => |g y|) :=
    (avgLpNorm_mono_exponent hq hAp_pos hAp_fin.lt_top _).trans hnorm
  rw [avgLpNorm_eq_mul_eLpNorm q hAp_fin, avgLpNorm_eq_mul_eLpNorm q hA_fin,
    hload, ENNReal.inv_rpow, ENNReal.inv_rpow] at hnorm'
  let M := (volume Ap) ^ e
  have hM : 0 < M := ENNReal.rpow_pos_of_nonneg hAp_pos he
  have hMfin : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he hAp_fin
  have h := mul_le_mul_of_nonneg_left hnorm' (show (0 : ℝ≥0∞) ≤ M from bot_le)
  change M * (M⁻¹ * vecLpNorm q Ap a) ≤
    M * (ENNReal.ofReal (κ.C * R) * (((volume A) ^ e)⁻¹ *
      eLpNorm g q (volume.restrict (A \ O)))) at h
  rw [← mul_assoc M M⁻¹, ENNReal.mul_inv_cancel hM.ne' hMfin, one_mul] at h
  rw [hglobal]
  refine h.trans_eq ?_
  have hη : M * ((volume A) ^ e)⁻¹ = K := by
    simpa only [M, A, Ap, K, T, clearA, clearAplus, mul_one] using rpow_volume_annulus_ratio (x := x) hR e
  calc
    _ = (M * ((volume A) ^ e)⁻¹) * ENNReal.ofReal (κ.C * R) *
      eLpNorm g q (volume.restrict (A \ O)) := by ac_rfl
    _ = _ := by
      rw [hη, ← ENNReal.ofReal_toReal hKfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_assoc]
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      rfl

end IsotropicDrift.Foundations.PatchCore
