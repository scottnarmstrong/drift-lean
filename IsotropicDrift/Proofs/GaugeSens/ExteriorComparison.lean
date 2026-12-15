/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Proofs.GaugeSens.MatrixMagnitude
import IsotropicDrift.Proofs.GaugeSens.MinimizingPair
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.GaugeSens.Holder
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Gauge sensitivity when the coefficients agree on the cores

The cross test uses the original minimizers. If the coefficient difference
vanishes on the omitted part of the unchanged set, the residual term drops out.
-/

public section

open PDE Filter Matrix MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations Foundations.GaugeSens Foundations.PoincareForms

variable {d : ℕ}

private noncomputable def gradientMagnitude {Q : Set (Vec d)}
    (u v : H1Function Q) (x : Vec d) : ℝ :=
  Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))

private theorem grad_norm_le_magnitude {Q : Set (Vec d)} (u v : H1Function Q) (x : Vec d) :
    vecEuclideanNorm (u.grad x) ≤ gradientMagnitude u v x ∧
    vecEuclideanNorm (v.grad x) ≤ gradientMagnitude u v x := by
  unfold gradientMagnitude
  exact ⟨Real.sqrt_le_sqrt (le_add_of_nonneg_right (vecNormSq_nonneg _)),
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (vecNormSq_nonneg _))⟩

private theorem gradientMagnitude_memLp {Q U E : Set (Vec d)} {c : Vec d → Mat d} {L : ℝ}
    (hU : MeasurableSet U) (hUE : U ⊆ E) (u v : H1Function Q)
    (huv : avgLpNorm (4 * d : ℕ) Q (E.indicator fun x =>
        Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) +
          vecNormSq (u.grad x + v.grad x) +
          vecNormSq (matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x)))) ≤
        ENNReal.ofReal L) :
    let μ := (volume Q)⁻¹ • volume.restrict Q
    MemLp (U.indicator (gradientMagnitude u v)) (4 * d : ℕ) μ ∧
      eLpNorm (U.indicator (gradientMagnitude u v)) (4 * d : ℕ) μ ≤ ENNReal.ofReal L := by
  intro μ
  have hn (w : H1Function Q) :
      AEStronglyMeasurable (fun x => vecEuclideanNorm (w.grad x)) μ := by
    exact (w.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable).mono_ac
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hm : AEStronglyMeasurable (gradientMagnitude u v) μ := by
    unfold gradientMagnitude
    simp only [← vecEuclideanNorm_sq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable (((hn u).pow 2).add ((hn v).pow 2))
  have hb : eLpNorm (U.indicator (gradientMagnitude u v)) (4 * d : ℕ) μ ≤ ENNReal.ofReal L := by
    refine (eLpNorm_mono_ae_real (hm.indicator hU) (Eventually.of_forall fun x => ?_)).trans huv
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem (hUE hx), Real.norm_eq_abs, gradientMagnitude,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      exact (le_add_of_nonneg_right (vecNormSq_nonneg _)).trans
        (le_add_of_nonneg_right (vecNormSq_nonneg _))
    · rw [indicator_of_notMem hx, norm_zero]
      by_cases he : x ∈ E
      · rw [indicator_of_mem he]
        exact Real.sqrt_nonneg _
      · rw [indicator_of_notMem he]
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

private theorem abs_cross_le {Q : Set (Vec d)} (up vp um vm : H1Function Q)
    (B : Mat d) (x : Vec d) :
    |2 * (vecDot (vm.grad x) (matVecMul B (up.grad x)) +
        vecDot (vp.grad x) (matVecMul B (um.grad x)))| ≤
      (4 * gradientMagnitude up vp x) * gradientMagnitude um vm x * matOpNorm B := by
  have hpair (u v : Vec d) :
      |vecDot v (matVecMul B u)| ≤ matOpNorm B * vecEuclideanNorm u * vecEuclideanNorm v :=
    (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_left (vecEuclideanNorm_matVecMul_le _ _)
        (vecEuclideanNorm_nonneg _)).trans_eq (by ring))
  have hp := grad_norm_le_magnitude up vp x
  have hm := grad_norm_le_magnitude um vm x
  have hGp : 0 ≤ gradientMagnitude up vp x := Real.sqrt_nonneg _
  have hGm : 0 ≤ gradientMagnitude um vm x := Real.sqrt_nonneg _
  have hB := matOpNorm_nonnegative B
  have h₁ := (hpair (up.grad x) (vm.grad x)).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left hp.1 hB) hm.2 (vecEuclideanNorm_nonneg _)
      (mul_nonneg hB hGp)
  have h₂ := (hpair (um.grad x) (vp.grad x)).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left hm.1 hB) hp.2 (vecEuclideanNorm_nonneg _)
      (mul_nonneg hB hGm)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (_ + _) := mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num)
    _ ≤ 2 * (_ + _) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
    _ = _ := by ring

private theorem matOpNorm_zero : matOpNorm (0 : Mat d) = 0 := by
  apply le_antisymm _ (matOpNorm_nonnegative _)
  have hz : (0 : Vec d) ∈ {v | vecEuclideanNorm v ≤ 1} := by
    change vecEuclideanNorm 0 ≤ 1
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact zero_le_one
  unfold matOpNorm
  refine csSup_le ⟨_, ⟨0, hz, rfl⟩⟩ ?_
  rintro _ ⟨v, _, rfl⟩
  change vecEuclideanNorm ((0 : Mat d) *ᵥ v) ≤ 0
  rw [zero_mulVec, vecEuclideanNorm_eq_zero_iff.mpr rfl]

/-- Gauge sensitivity if the coefficients agree on the cores and on the
part of the cube omitted from both comparison terms. The exterior bounds
are only needed away from the respective cores. This covers empty label
lists and needs no residual term. -/
theorem gauge_sensitivity_of_agreement_on_cores (hd : 3 ≤ d)
    (x₀ : Vec d) {R σ M : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hM : 0 ≤ M)
    (F Dflat : Set (Vec d)) (hF : IsClosed F) (hFQ : F ⊆ closure (cube x₀ R))
    (hD : MeasurableSet Dflat)
    (aplus aminus : Vec d → Mat d)
    (hplus : IsCGData (cube x₀ R) aplus) (hminus : IsCGData (cube x₀ R) aminus)
    (Kplus Kminus : Set (Vec d)) (hKplus : IsClosed Kplus) (hKminus : IsClosed Kminus)
    (Aplus Aminus : Mat2 d)
    (hAplus : IsCoarseGrainedMatrix (cube x₀ R) aplus Aplus)
    (hAminus : IsCoarseGrainedMatrix (cube x₀ R) aminus Aminus)
    (hbplus : ∀ᵐ x ∂volume.restrict (cube x₀ R \ Kplus), matOpNorm (aplus x) ≤ 2)
    (hbminus : ∀ᵐ x ∂volume.restrict (cube x₀ R \ Kminus), matOpNorm (aminus x) ≤ 2)
    (hcores : ∀ᵐ x ∂volume.restrict (cube x₀ R), x ∈ Kplus ∪ Kminus → aplus x = aminus x)
    (hsame : ∀ᵐ x ∂volume.restrict (cube x₀ R), x ∉ F → x ∉ Dflat → aplus x = aminus x)
    (hpot : ∀ (c : Vec d → Mat d) (Kc : Set (Vec d)),
      (c = aplus ∧ Kc = Kplus) ∨ (c = aminus ∧ Kc = Kminus) →
      ∀ (p q : Vec d) (u v : H1Function (cube x₀ R)),
        IsCGPotentials (cube x₀ R) c p q u v →
        avgLpNorm (4 * d : ℕ) (cube x₀ R) ((cube x₀ R \ Kc).indicator fun x =>
          Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) +
            vecNormSq (u.grad x + v.grad x) +
            vecNormSq (matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x)))) ≤
          ENNReal.ofReal (M * Real.sqrt (loadEnergy σ p q)))
    (p q : Vec d) :
    let Q := cube x₀ R
    ENNReal.ofReal |vec2 p q ⬝ᵥ ((Aplus - Aminus) *ᵥ vec2 p q)| ≤
      ENNReal.ofReal (16 * M ^ 2 * loadEnergy σ p q) *
        (ENNReal.ofReal ((volume.real F / volume.real Q) ^ (1 - 1 / (2 * (d : ℝ)))) +
          avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
            (Dflat.indicator fun x => matOpNorm (aplus x - aminus x))) := by
  intro Q
  let μ := (volume Q)⁻¹ • volume.restrict Q
  let r : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)
  let L := M * Real.sqrt (loadEnergy σ p q)
  have hQ : MeasurableSet Q := (isOpen_cube x₀ R).measurableSet
  have hQ₀ : volume Q ≠ 0 := (volume_cube_pos x₀ hR).ne'
  have hQt : volume Q ≠ ⊤ := (volume_cube_lt_top x₀ hR).ne
  have hFt : volume F ≠ ⊤ :=
    ((measure_mono hFQ).trans_lt
      (isOpenBoundedConvexDomain_cube x₀ R).isBoundedDomain.isBounded.closure.measure_lt_top).ne
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hQ₀ hQt, ENNReal.one_lt_top]⟩
  let U := (Q \ Kplus) ∩ (Q \ Kminus)
  have hU : MeasurableSet U := (hQ.diff hKplus.measurableSet).inter (hQ.diff hKminus.measurableSet)
  have hQae : ∀ᵐ x ∂volume.restrict Q, x ∈ Q := ae_restrict_mem hQ
  let f := F.indicator (fun _ => (1 : ℝ))
  let v := Dflat.indicator (fun x => matOpNorm (aplus x - aminus x))
  let k := (4 : ℝ) • f + v
  obtain ⟨_, _, _, _, heplus⟩ := isCGData_iff_exists_ellipticOn.mp hplus
  obtain ⟨_, _, _, _, heminus⟩ := isCGData_iff_exists_ellipticOn.mp hminus
  have hvmeas : AEStronglyMeasurable v μ := by
    apply AEStronglyMeasurable.indicator _ hD
    exact continuous_matOpNorm.comp_aestronglyMeasurable
      ((heplus.aestronglyMeasurable.sub heminus.aestronglyMeasurable).mono_ac
        (Measure.AbsolutelyContinuous.rfl.smul_left _))
  have hBp := (ae_restrict_iff' (hQ.diff hKplus.measurableSet)).mp hbplus
  have hBm := (ae_restrict_iff' (hQ.diff hKminus.measurableSet)).mp hbminus
  have hB : ∀ᵐ x ∂μ, matOpNorm (aplus x - aminus x) ≤ 4 :=
    Measure.ae_smul_measure (by
      filter_upwards [hQae, ae_mono Measure.restrict_le_self hBp,
        ae_mono Measure.restrict_le_self hBm, hcores] with x hx hp hm hc
      by_cases hxk : x ∈ Kplus ∪ Kminus
      · rw [hc hxk, sub_self, matOpNorm_zero]
        norm_num
      · have hk := not_or.mp hxk
        exact (matOpNorm_sub_le _ _).trans
          ((add_le_add (hp ⟨hx, hk.1⟩) (hm ⟨hx, hk.2⟩)).trans_eq (by norm_num))) _
  have hv : MemLp v r μ := MemLp.of_bound hvmeas 4 (by
    filter_upwards [hB] with x hx
    by_cases h : x ∈ Dflat
    · simp only [v, indicator_of_mem h, Real.norm_eq_abs,
        abs_of_nonneg (matOpNorm_nonnegative _)]
      exact hx
    · simp [v, indicator_of_notMem h])
  have hf : MemLp f r μ := (memLp_const (1 : ℝ)).indicator hF.measurableSet
  have hk : MemLp k r μ := (hf.const_smul (4 : ℝ)).add hv
  have hr : 1 ≤ r := by
    have hn : (↑(2 * d - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change 1 ≤ ((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)
    exact (ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inr (ENNReal.natCast_ne_top (2 * d)))).mpr
      (by rw [one_mul]; exact Nat.cast_le.mpr (by omega))
  obtain ⟨up, vp, um, vm, hp, hm, hcross⟩ :=
    exists_potential_cross_difference hR hplus hminus hAplus hAminus p q
  obtain ⟨hGp, hnGp⟩ := gradientMagnitude_memLp hU inter_subset_left up vp
      (hpot aplus Kplus (Or.inl ⟨rfl, rfl⟩) p q up vp hp)
  obtain ⟨hGm, hnGm⟩ := gradientMagnitude_memLp hU inter_subset_right um vm
      (hpot aminus Kminus (Or.inr ⟨rfl, rfl⟩) p q um vm hm)
  let a := fun x => 2 * (vecDot (vm.grad x) (matVecMul (aplus x - aminus x) (up.grad x)) +
    vecDot (vp.grad x) (matVecMul (aplus x - aminus x) (um.grad x)))
  let gplus := U.indicator (gradientMagnitude up vp)
  let gminus := U.indicator (gradientMagnitude um vm)
  have hpoint : ∀ᵐ x ∂μ, |a x| ≤ ((4 : ℝ) • gplus) x * gminus x * k x := by
    filter_upwards [hB, Measure.ae_smul_measure hsame (volume Q)⁻¹,
      Measure.ae_smul_measure hQae (volume Q)⁻¹, Measure.ae_smul_measure hcores (volume Q)⁻¹]
      with x hBx hs hxQ hc
    by_cases hxU : x ∈ U
    swap
    · have hxc : x ∈ Kplus ∪ Kminus := by
        by_contra hn
        have hn := not_or.mp hn
        exact hxU ⟨⟨hxQ, hn.1⟩, ⟨hxQ, hn.2⟩⟩
      have hz : |a x| ≤ 0 := (abs_cross_le up vp um vm (aplus x - aminus x) x).trans_eq (by
        rw [hc hxc, sub_self, matOpNorm_zero, mul_zero])
      simpa only [Pi.smul_apply, gplus, indicator_of_notMem hxU, smul_zero, zero_mul] using hz
    have hv₀ : 0 ≤ v x := by
      by_cases hx : x ∈ Dflat
      · rw [show v x = matOpNorm (aplus x - aminus x) from indicator_of_mem hx _]
        exact matOpNorm_nonnegative _
      · rw [show v x = 0 from indicator_of_notMem hx _]
    have hK : matOpNorm (aplus x - aminus x) ≤ k x := by
      change _ ≤ 4 * f x + v x
      by_cases hx : x ∈ F
      · simp only [f, indicator_of_mem hx, mul_one]
        exact hBx.trans (le_add_of_nonneg_right hv₀)
      · simp only [f, indicator_of_notMem hx, mul_zero, zero_add]
        by_cases hxd : x ∈ Dflat
        · exact (show v x = matOpNorm (aplus x - aminus x) from indicator_of_mem hxd _).ge
        · rw [show v x = 0 from indicator_of_notMem hxd _, hs hx hxd, sub_self, matOpNorm_zero]
    simp only [gplus, gminus, Pi.smul_apply, indicator_of_mem hxU, smul_eq_mul]
    exact (abs_cross_le up vp um vm _ x).trans
      (mul_le_mul_of_nonneg_left hK (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)))
  have hraw := avg_abs_integral_le_mul_avgLpNorm d hd
    (hGp.const_smul (4 : ℝ)) hGm hk hpoint
  change ENNReal.ofReal |⨍ x in Q, a x| ≤
    eLpNorm ((4 : ℝ) • gplus) _ μ * eLpNorm gminus _ μ *
      eLpNorm k r μ at hraw
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)] at hraw
  have hvol := avgLpNorm_indicator_le_volume_fraction d hd hF.measurableSet hQ₀ hQt hFt
  let w := ENNReal.ofReal ((volume.real F / volume.real Q) ^ (1 - 1 / (2 * (d : ℝ))))
  have hkn : eLpNorm k r μ ≤ ENNReal.ofReal 4 * (w + eLpNorm v r μ) := by
    calc
      _ ≤ eLpNorm ((4 : ℝ) • f) r μ + eLpNorm v r μ := eLpNorm_add_le hr
      _ = ENNReal.ofReal 4 * eLpNorm f r μ + eLpNorm v r μ := by
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
      _ ≤ ENNReal.ofReal 4 * w + ENNReal.ofReal 4 * eLpNorm v r μ :=
        add_le_add (mul_le_mul' le_rfl hvol) (by simpa only [one_mul] using
          (mul_le_mul' (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal 4 by norm_num) (le_refl (eLpNorm v r μ))))
      _ = _ := (mul_add _ _ _).symm
  have hDP : 0 ≤ loadEnergy σ p q := by
    change 0 ≤ Sum.elim p q ⬝ᵥ (Foundations.bSigma σ *ᵥ Sum.elim p q)
    rw [dotProduct_bSigma_mulVec]
    exact add_nonneg (mul_nonneg hσ.le (vecNormSq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hσ.le) (vecNormSq_nonneg _))
  rw [hcross]
  refine hraw.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hnGp) hnGm) hkn).trans_eq ?_)
  have hcoef : ENNReal.ofReal 4 * ENNReal.ofReal L * ENNReal.ofReal L * ENNReal.ofReal 4 =
      ENNReal.ofReal (16 * M ^ 2 * loadEnergy σ p q) := by
    have hL : 0 ≤ L := mul_nonneg hM (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hL),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hL) hL)]
    congr 1
    calc
      4 * L * L * 4 = 16 * M ^ 2 * (Real.sqrt (loadEnergy σ p q)) ^ 2 := by dsimp [L]; ring
      _ = _ := by rw [Real.sq_sqrt hDP]
  rw [← mul_assoc, hcoef]
  rfl

end IsotropicDrift.Construction

end
