/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
public import IsotropicDrift.Foundations.Extension.Density
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Proofs.Clearing.BufferedPairing
import IsotropicDrift.Proofs.Clearing.CurrentNorm
import IsotropicDrift.Proofs.Clearing.MeanZeroDuality

/-! # The mixed Sobolev exponents in the buffered annular identity -/

public section

open PDE MeasureTheory Set IsotropicDrift.Foundations
open scoped ENNReal

namespace IsotropicDrift.Construction

private theorem abs_pairing_of_bounded_datum {n : ℕ} {U E B S : Set (Vec (n + 1))}
    (hU : IsOpen U) (hE : IsOpen E) (hb : Bornology.IsBounded U)
    (hin : Extension.HasLocalInwardDirections E)
    (hB : MeasurableSet B) (hBV : B ⊆ U ∩ E) (hBS : B ⊆ S)
    (hS : IsCompact S) (hSU : S ⊆ U)
    {t p : ℝ} (htp : t.HolderConjugate p)
    (u : W1pFunction (U ∩ E) (ENNReal.ofReal p))
    {g : Vec (n + 1) → ℝ} (hg : MemLpOn B (ENNReal.ofReal t) g)
    {G : Vec (n + 1) → Vec (n + 1)} (hG : GradMemLpOn univ (ENNReal.ofReal t) G)
    (hGs : Function.support G ⊆ S ∩ E)
    (hDiv : DeRham.has_divergence G (-(B.indicator g))) :
    |∫ x in B, g x * u x| ≤
      (eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal t) volume).toReal *
        (eLpNormOn (U ∩ E) (ENNReal.ofReal p) (fun x => vecEuclideanNorm (u.grad x))).toReal := by
  let f := B.indicator g
  let V := U ∩ E
  have hf : MemLp f (ENNReal.ofReal t) volume := (memLp_indicator_iff_restrict hB).mpr hg
  have hfV : MemLpOn V (ENNReal.ofReal t) f := hf.restrict _
  have hGV : GradMemLpOn V (ENNReal.ofReal t) G := fun i => memLpOn_mono (subset_univ _) (hG i)
  have hfs : Function.support f ⊆ B := support_indicator_subset
  have hfS : tsupport f ⊆ S := closure_minimal (hfs.trans hBS) hS.isClosed
  have hGS : tsupport G ⊆ S := closure_minimal (hGs.trans inter_subset_left) hS.isClosed
  have hzeroG : ∀ᵐ x ∂volume, x ∉ V → G x = 0 := ae_of_all _ fun x hx =>
    Function.notMem_support.mp fun hx' => hx ⟨hSU (hGs hx').1, (hGs hx').2⟩
  have hzerof : ∀ᵐ x ∂volume, x ∉ V → f x = 0 := ae_of_all _ fun x hx =>
    Function.notMem_support.mp fun hx' => hx (hBV (hfs hx'))
  have hPair := integral_vecDot_grad_eq_of_ambient_negDiv_local_charts hU hE hb hin htp
    (hGS.trans hSU) (hfS.trans hSU) hGV hfV hzeroG hzerof hDiv u
  have hnorm := abs_setIntegral_vecDot_le_conjugate_norms htp hGV u.gradMemLp
  have hEq : (∫ x in V, f x * u x) = ∫ x in B, g x * u x := by
    have he : (fun x => f x * u x) = B.indicator (fun x => g x * u x) := by
      ext x
      by_cases hx : x ∈ B <;> simp only [f, indicator_of_mem, indicator_of_notMem, hx, zero_mul,
        not_false_eq_true]
    rw [he, integral_indicator hB, Measure.restrict_restrict hB, inter_eq_left.mpr hBV]
  rw [hPair, hEq] at hnorm
  refine hnorm.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have hG' : MemLp (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal t) volume := by
    simpa only [volumeOn, Measure.restrict_univ] using hG.memLp_vecEuclideanNorm
  exact ENNReal.toReal_mono hG'.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- A buffered divergence solver for bounded mean-zero test data yields
the higher value norm of the Sobolev test on the source region. -/
theorem exists_clearing_source_embedding {n : ℕ} {U E B : Set (Vec (n + 1))}
    (hU : IsOpen U) (hE : IsOpen E) (hb : Bornology.IsBounded U)
    (hin : Extension.HasLocalInwardDirections E)
    (hB : MeasurableSet B) (hBV : B ⊆ U ∩ E) (hBfin : volume B < ∞)
    {s t b p L : ℝ} (hsb : s.HolderConjugate b) (htp : t.HolderConjugate p) (hL : 0 ≤ L)
    (hCurrent : ∀ g : Vec (n + 1) → ℝ, Measurable g →
      (∃ M : ℝ, ∀ x, |g x| ≤ M) → MeanZeroOn B g →
      ∃ (S : Set (Vec (n + 1))) (G : Vec (n + 1) → Vec (n + 1)),
        IsCompact S ∧ S ⊆ U ∧ B ⊆ S ∧ Function.support G ⊆ S ∩ E ∧
        DeRham.has_divergence G (-(B.indicator g)) ∧ GradMemLpOn univ (ENNReal.ofReal t) G ∧
        (eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal t) volume).toReal ≤
          L * (eLpNormOn B (ENNReal.ofReal s) g).toReal) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ u : W1pFunction (U ∩ E) (ENNReal.ofReal p),
      MemLpOn B (ENNReal.ofReal b) u.toFun ∧
        eLpNormOn B (ENNReal.ofReal b) u.toFun ≤ C * w1pNorm (U ∩ E) p u := by
  by_cases hz : volume B = 0
  · refine ⟨0, by norm_num, fun u => ?_⟩
    rw [MemLpOn, eLpNormOn, volumeOn, Measure.restrict_eq_zero.mpr hz, eLpNorm_measure_zero, zero_mul]
    exact ⟨by simp, le_rfl⟩
  have hBpos := pos_iff_ne_zero.mpr hz
  let : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr hBfin.ne
  let a := (volume B) ^ ((1 / b) + (1 - 1 / p))
  let C₀ := (volume B)⁻¹ * a
  have ha : a < ∞ := by
    apply (ENNReal.rpow_ne_top_of_nonneg _ hBfin.ne).lt_top
    have hp : (1 / p) ≤ 1 := (div_le_iff₀ htp.symm.pos).2 (by linarith only [htp.symm.lt])
    exact add_nonneg (one_div_nonneg.mpr hsb.symm.pos.le) (sub_nonneg.mpr hp)
  have hC₀ : C₀ < ∞ := ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hz).lt_top ha
  refine ⟨ENNReal.ofReal (2 * L) + C₀, ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hC₀⟩,
    fun u => ?_⟩
  let V := U ∩ E
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal b
  let D := eLpNormOn V P (fun x => vecEuclideanNorm (u.grad x))
  have hDfin : D ≠ ∞ := u.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_ne_top
  have huB : MemLpOn B P u.toFun := memLpOn_mono hBV u.memLp
  let w := huB.aemeasurable.mk u.toFun
  have hwm : Measurable w := huB.aemeasurable.measurable_mk
  have hwe : u.toFun =ᵐ[volumeOn B] w := huB.aemeasurable.ae_eq_mk
  have hwB : MemLpOn B P w := huB.ae_eq hwe
  have hP : 1 ≤ P := ENNReal.one_le_ofReal.mpr htp.symm.lt.le
  have hwi : IntegrableOn w B := hwB.integrable hP
  have hPair (g : Vec (n + 1) → ℝ) (hgm : Measurable g)
      (hgB : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) (hg₀ : MeanZeroOn B g) :
      |∫ x in B, g x * w x| ≤
        (L * D.toReal) * (eLpNormOn B (ENNReal.ofReal (b / (b - 1))) g).toReal := by
    obtain ⟨M, _, hM⟩ := hgB
    have hg : MemLpOn B (ENNReal.ofReal t) g := memLp_of_bounded
      (ae_of_all _ fun x => abs_le.mp (hM x)) hgm.aestronglyMeasurable _
    obtain ⟨S, G, hS, hSU, hBS, hGs, hDiv, hGp, hNorm⟩ :=
      hCurrent g hgm ⟨M, hM⟩ hg₀
    have he : (∫ x in B, g x * w x) = ∫ x in B, g x * u x :=
      integral_congr_ae (hwe.symm.mono fun _ hx => congrArg (g _ * ·) hx)
    rw [he, show b / (b - 1) = s from hsb.symm.conjExponent_eq]
    exact (abs_pairing_of_bounded_datum hU hE hb hin hB hBV hBS hS hSU htp u hg hGp hGs hDiv).trans
      ((mul_le_mul_of_nonneg_right hNorm ENNReal.toReal_nonneg).trans_eq (mul_right_comm _ _ _))
  have hdual := eLpNorm_sub_average_le_of_meanZero_tests hBpos hBfin hsb.symm.lt
    (mul_nonneg hL ENNReal.toReal_nonneg) hwm hwi hPair
  let m := integralAverage B w
  have h₁ : eLpNormOn B Q (fun x => w x - m) ≤ ENNReal.ofReal (2 * L) * D := by
    have he := ENNReal.ofReal_mul (show 0 ≤ 2 * L by positivity) (q := D.toReal)
    rw [ENNReal.ofReal_toReal hDfin] at he
    rw [mul_assoc] at he
    exact hdual.trans_eq he
  have hsub : MemLpOn B Q (fun x => w x - m) := by
    exact h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin.lt_top)
  have hQ : 1 ≤ Q := ENNReal.one_le_ofReal.mpr hsb.symm.lt.le
  have hLP : MemLpOn B Q w := by
    convert hsub.add (memLp_const m) using 1
    ext x
    exact (sub_add_cancel _ _).symm
  refine ⟨hLP.ae_eq hwe.symm, ?_⟩
  have hm : eLpNormOn B Q (fun _ => m) ≤ C₀ * eLpNormOn V P u.toFun := by
    have hi := norm_integral_le_integral_norm (f := w) (μ := volumeOn B)
    have h₀ : ENNReal.ofReal |∫ x in B, w x| ≤ eLpNorm w 1 (volumeOn B) := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hwi]
      · exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hi)
      · exact hwi.aestronglyMeasurable
    have hvol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volumeOn B) hP hwB.aestronglyMeasurable
    rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal htp.symm.pos.le, volumeOn,
      Measure.restrict_apply_univ] at hvol
    conv at hvol => rhs; lhs; rw [eLpNorm_congr_ae hwe.symm]
    have hA := (h₀.trans hvol).trans
      (mul_le_mul' (eLpNorm_mono_measure _ (Measure.restrict_mono hBV le_rfl)) le_rfl)
    dsimp only [m, integralAverage]
    rw [eLpNormOn, eLpNorm_const' _ ((ENNReal.ofReal_pos.mpr hsb.symm.pos).ne')
      ENNReal.ofReal_ne_top, volumeOn, Measure.restrict_apply_univ, Real.enorm_eq_ofReal_abs,
      abs_mul, abs_inv, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hz hBfin.ne),
      ENNReal.ofReal_toReal hBfin.ne, ENNReal.toReal_ofReal hsb.symm.pos.le]
    refine (mul_le_mul' (mul_le_mul' le_rfl hA) le_rfl).trans_eq ?_
    dsimp only [C₀, a, eLpNormOn, volumeOn]
    rw [ENNReal.rpow_add _ _ hz hBfin.ne]
    ac_rfl
  have he : w = (fun x => w x - m) + (fun _ => m) := by
    ext x
    exact (sub_add_cancel _ _).symm
  rw [eLpNormOn, eLpNorm_congr_ae hwe]
  calc
    _ ≤ eLpNormOn B Q (fun x => w x - m) + eLpNormOn B Q (fun _ => m) := by
      conv_lhs => rw [he]
      exact eLpNorm_add_le hQ
    _ ≤ ENNReal.ofReal (2 * L) * D + C₀ * eLpNormOn V P u.toFun := add_le_add h₁ hm
    _ ≤ _ := by
      rw [w1pNorm, w1pPairNorm, add_mul]
      exact add_le_add (mul_le_mul' le_rfl le_add_self) (mul_le_mul' le_rfl le_self_add)

end IsotropicDrift.Construction
