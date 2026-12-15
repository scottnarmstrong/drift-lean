/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Foundations.DriftLimit.LDrift
import IsotropicDrift.Foundations.Gamma.Moments
import IsotropicDrift.Foundations.PoincareForms.Domains
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Measurability and second moments for the mean density

The unit-cell integral of a continuous stage density is measurable by H1.
The H6 moment bound controls its second moment.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE DriftLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {p : ConstructionParams d} {kit : Kit d} {run : Run d}

/-- The unit cell has volume one. -/
theorem volume_triadicCube_zero : volume (triadicCube d 0) = 1 := by
  rw [triadicCube, pow_zero, Foundations.PoincareForms.volume_cube 0 zero_lt_one]
  simp

/-- A continuous density is integrable on the unit cell. -/
theorem integrableOn_unitCell_of_continuous {f : Vec d → ℝ} (hf : Continuous f) :
    IntegrableOn f (triadicCube d 0) := by
  rw [triadicCube, pow_zero, Foundations.PoincareForms.cube_eq_metric_ball 0 zero_lt_one]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set
    Metric.ball_subset_closedBall

private theorem ae_memLp_drift_cube [IsProbabilityMeasure P] (hd : 3 ≤ d) {η α : ℝ}
    (hα : 1 < α) (hη : 0 < η) {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P 1 η α a bs) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ z : Fin d → ℤ, MemLp (bs m ω) (2 * d : ℕ)
      (volume.restrict (cube (latticePoint z) ((3 : ℝ) ^ (m + 2)))) := by
  obtain ⟨C, hC, h_drift⟩ := l_drift d hd
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun z => ?_
  have H := (h_drift α hα 1 η one_pos hη Ω P a bs henv hscale m m le_rfl z).1
  have hdim : 0 < d := by omega
  have hmeas := measurable_driftCubeNorm hdim (henv.2 m) z (m + 2)
  have hfin : ∫⁻ ω, driftCubeNorm z (m + 2) (bs m ω) ∂P < ⊤ := by
    have hh := Foundations.lintegral_rpow_le_of_tail hmeas.aemeasurable (by positivity) H
      (p := 1) le_rfl
    simpa only [ENNReal.rpow_one, inv_one] using hh.trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hmeas hfin.ne] with ω hω
  let μ := volume.restrict (cube (latticePoint z) ((3 : ℝ) ^ (m + 2)))
  have hb : AEStronglyMeasurable (bs m ω) μ :=
    ((henv.2 m).comp measurable_prodMk_left).aestronglyMeasurable
  exact (eLpNorm_vec_le hb).trans_lt (by
    rw [restrict_eLpNorm_cube_eq hdim (latticePoint z) (by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω)

/-- The random environment belongs to the realization space almost surely. -/
theorem ae_realize_mem_realizationSpace [IsProbabilityMeasure P] (hd : 3 ≤ d) {Lam η α : ℝ}
    (hα : 1 < α) (hη : 0 < η) {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d}
    (henv : IsRandomEnvironment a bs) (hell : Ellipticity P 1 Lam a)
    (hscale : ScaleDecomposition P 1 η α a bs) :
    ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω) := by
  filter_upwards [hell, ae_memLp_drift_cube hd hα hη henv hscale] with ω he hb
  have hm : Measurable fun x : Vec d => fun i j : Fin d => a ω x i j :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (henv.1.eval_matrix (i := i) (j := j)).comp measurable_prodMk_left
  have ho : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Mat d) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  refine ⟨ho.comp_aestronglyMeasurable hm.aestronglyMeasurable,
    he.mono (fun _ hx ξ => ⟨by simpa only [one_mul, realize] using (hx ξ).1, (hx ξ).2⟩), ?_⟩
  intro m K hK i
  let U (z : Fin d → ℤ) := cube (latticePoint z) ((3 : ℝ) ^ (m + 2))
  have hcover : K ⊆ ⋃ z, U z := by
    intro x _
    refine mem_iUnion.mpr ⟨fun i => Int.floor (x i), ?_⟩
    change x ∈ cube (latticePoint (fun i => Int.floor (x i))) ((3 : ℝ) ^ (m + 2))
    intro j _
    have hR : (3 : ℝ) ≤ 3 ^ (m + 2) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
        (show 1 ≤ m + 2 by omega)
    change (↑(Int.floor (x j)) - 3 ^ (m + 2) / 2 < x j) ∧
      (x j < ↑(Int.floor (x j)) + 3 ^ (m + 2) / 2)
    exact ⟨by linarith only [Int.floor_le (x j), hR],
      by linarith only [Int.lt_floor_add_one (x j), hR]⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun z => Foundations.PoincareForms.isOpen_cube _ _) hcover
  have hq : (↑(2 * d) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * d ≠ 0 by omega)
  have hqtop : (↑(2 * d) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hf : Measurable (fun x => bs m ω x i) :=
    (measurable_pi_apply i).comp ((henv.2 m).comp measurable_prodMk_left)
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable hq hqtop).mp
  apply IntegrableOn.mono_set _ ht
  apply integrableOn_finset_iUnion.mpr
  intro z _
  have hz : MemLp (fun x => bs m ω x i) (2 * d : ℕ) (volume.restrict (U z)) :=
    (hb m z).of_le hf.aestronglyMeasurable (Eventually.of_forall fun x => norm_le_pi_norm (bs m ω x) i)
  exact hz.integrable_norm_rpow hq hqtop

/-- The density integral over the unit cell is a measurable observation of the state. -/
theorem aemeasurable_cell_density {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d}
    (henv : IsRandomEnvironment a bs)
    (hreal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {n : ℕ} (hI : InductionHypothesis p kit P (realize a bs) run n) :
    AEMeasurable (fun ω => ∫ x in triadicCube d 0, (run.state n (realize a bs ω)).fields.rho x) P := by
  classical
  let Q := triadicCube d 0
  have hQball : Q = Metric.ball 0 (1 / 2) := by
    exact Foundations.PoincareForms.cube_eq_metric_ball 0 zero_lt_one
  have hQo : IsOpen Q := hQball ▸ Metric.isOpen_ball
  have hQb : Bornology.IsBounded Q := hQball ▸ Metric.isBounded_ball
  let U := thicken (12 * p.S.r n) Q
  let e : BoundedBorel Q := ⟨Q, hQo.measurableSet, hQb, Subset.rfl⟩
  have hm := (((measurable_pi_apply (none : Option (Fin d × Fin d))).comp
    (measurable_pi_apply e)).comp ((hI.h1_state.1 Q hQo hQb).1))
  have hnull : P {ω | ¬ InRealizationSpace p.Lam (realize a bs ω)} = 0 := ae_iff.mp hreal
  let G := (toMeasurable P {ω | ¬ InRealizationSpace p.Lam (realize a bs ω)})ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.mpr (by
    simp only [G, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq, measure_toMeasurable, hnull])
  let Y : G → RealSpace d p.Lam := fun ω =>
    ⟨realize a bs ω, by by_contra h; exact ω.property (subset_toMeasurable _ _ h)⟩
  have hY : Measurable[inferInstance, realSigmaOn p.Lam (p.S.m n) U] Y := by
    apply measurable_comap_iff.mpr
    apply measurable_comap_iff.mpr
    have hR := (Foundations.measurable_restrictField henv U).comp (measurable_subtype_coe (p := (· ∈ G)))
    refine Measurable.of_eval fun E => ?_
    have hcut : Measurable (fun v : Mat d × (ℕ → Vec d) =>
        (v.1, fun k : Fin (p.S.m n + 1) => v.2 k)) :=
      measurable_fst.prodMk (Measurable.of_eval fun k => (measurable_pi_apply (k : ℕ)).comp measurable_snd)
    exact hcut.comp ((measurable_pi_apply E).comp hR)
  have hfun : Measurable (fun ω : G =>
      ∫ x in Q, (run.state n (realize a bs ω)).fields.rho x) := hm.comp hY
  exact (hfun.dite (measurable_const (a := (0 : ℝ))) hG).aemeasurable.congr
    (hGae.mono fun ω hω => dite_eq_left hω)

private theorem ofReal_cell_integral_pow_le {f : Vec d → ℝ} (hf : Continuous f)
    (hpos : ∀ x, 0 ≤ f x) {U : ℕ} (hU : U ≠ 0) :
    ENNReal.ofReal ((∫ x in triadicCube d 0, f x) ^ U) ≤
      ⨆ x ∈ triadicCube d 0, ENNReal.ofReal (f x ^ U) := by
  let S := ⨆ x ∈ triadicCube d 0, ENNReal.ofReal (f x ^ U)
  change _ ≤ S
  by_cases hfin : S = ⊤
  · rw [hfin]
    exact le_top
  let B := S.toReal ^ (1 / (U : ℝ))
  have hB : 0 ≤ B := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hBU : B ^ U = S.toReal := by
    have hu : (U : ℝ) ≠ 0 := by exact_mod_cast hU
    dsimp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hu, Real.rpow_one]
  have hle x (hx : x ∈ triadicCube d 0) : f x ≤ B := by
    have hmono : ENNReal.ofReal (f x ^ U) ≤ S := le_iSup₂_of_le x hx le_rfl
    have hpow := ENNReal.toReal_mono hfin hmono
    rw [ENNReal.toReal_ofReal (pow_nonneg (hpos x) _), ← hBU] at hpow
    exact le_of_pow_le_pow_left₀ hU hB hpow
  have hc : ∫ x in triadicCube d 0, f x ≤ B := by
    have hh := integral_mono_ae (integrableOn_unitCell_of_continuous hf)
      (integrableOn_const (C := B) (by rw [volume_triadicCube_zero]; exact ENNReal.one_ne_top)) ?_
    · simpa only [setIntegral_const, measureReal_def, volume_triadicCube_zero, ENNReal.toReal_one,
        one_smul] using hh
    · refine (ae_restrict_iff' ?_).2 (Eventually.of_forall hle)
      exact (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  calc
    _ ≤ ENNReal.ofReal (B ^ U) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (integral_nonneg hpos) hc _)
    _ = S := by rw [hBU, ENNReal.ofReal_toReal hfin]

private theorem sq_le_scaled_pow {b : ℝ} (hb : 0 ≤ b) {U : ℕ} (hU : 2 ≤ U) :
    b ^ 2 ≤ 4 + 4 * (2 ^ U)⁻¹ * b ^ U := by
  by_cases h : b ≤ 2
  · exact (pow_le_pow_left₀ hb h 2).trans (by norm_num; positivity)
  have hc : 1 ≤ b / 2 := (le_div_iff₀ (by norm_num)).2 (by
    linarith only [not_le.mp h])
  have hs := pow_le_pow_right₀ hc hU
  have hmul := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)
  simp only [div_eq_mul_inv, mul_pow, inv_pow] at hmul
  calc
    _ = 4 * (b ^ 2 * (2 ^ (2 : ℕ))⁻¹) := by ring
    _ ≤ 4 * (b ^ U * (2 ^ U)⁻¹) := hmul
    _ ≤ _ := by
      have heq : 4 * (b ^ U * (2 ^ U)⁻¹) = 4 * (2 ^ U)⁻¹ * b ^ U := by ring
      rw [heq]
      exact le_add_of_nonneg_left (by norm_num)

/-- The H6 moment of the spatial supremum bounds the L² norm of the cell integral. -/
theorem cell_density_memLp [IsProbabilityMeasure P] {f : Ω → Vec d → ℝ} {U : ℕ}
    (hU : 2 ≤ U) (hf : ∀ ω, Continuous (f ω)) (hpos : ∀ ω x, 0 ≤ f ω x)
    (hm : AEMeasurable (fun ω => ∫ x in triadicCube d 0, f ω x) P)
    (h6 : densityMomentAt P f U 0 ≤ ENNReal.ofReal (4 * 2 ^ U)) :
    MemLp (fun ω => ∫ x in triadicCube d 0, f ω x) 2 P ∧
      lpNorm (fun ω => ∫ x in triadicCube d 0, f ω x) 2 P ≤ 5 := by
  let A (ω : Ω) := ∫ x in triadicCube d 0, f ω x
  have hA ω : 0 ≤ A ω := integral_nonneg (hpos ω)
  have hz : latticePoint (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext i
    simp only [latticePoint, Pi.zero_apply, Int.cast_zero]
  have hpow : ∫⁻ ω, ENNReal.ofReal (A ω ^ U) ∂P ≤ ENNReal.ofReal (4 * 2 ^ U) := by
    refine le_trans (lintegral_mono fun ω => ?_) h6
    rw [hz]
    exact (ofReal_cell_integral_pow_le (hf ω) (hpos ω) (by omega : U ≠ 0)).trans
      (le_add_of_nonneg_right bot_le)
  let c : ℝ := 4 * (2 ^ U)⁻¹
  have hc : 0 ≤ c := by positivity
  have hsq : ∫⁻ ω, ENNReal.ofReal (A ω ^ 2) ∂P ≤ ENNReal.ofReal 20 := calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal 4 + ENNReal.ofReal c * ENNReal.ofReal (A ω ^ U) ∂P := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal (A ω ^ 2) ≤ ENNReal.ofReal 4 + _
      rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by norm_num) (mul_nonneg hc (pow_nonneg (hA ω) _))]
      exact ENNReal.ofReal_le_ofReal (sq_le_scaled_pow (hA ω) hU)
    _ ≤ ENNReal.ofReal 4 + ENNReal.ofReal c * ENNReal.ofReal (4 * 2 ^ U) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul'' _ (hm.pow_const U).ennreal_ofReal]
      exact add_le_add_right (mul_le_mul_right hpow _) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      congr 1
      dsimp [c]
      field_simp
      ring
  have hnorm : eLpNorm A 2 P ≤ ENNReal.ofReal 5 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [htwo]
    change (∫⁻ ω, ‖A ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ _
    simp_rw [one_div, Real.enorm_eq_ofReal (hA _), ENNReal.rpow_two, ← ENNReal.ofReal_pow (hA _)]
    calc
      _ ≤ (ENNReal.ofReal 20) ^ (2 : ℝ)⁻¹ := ENNReal.rpow_le_rpow hsq (by positivity)
      _ ≤ (ENNReal.ofReal (5 ^ (2 : ℕ))) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by norm_num)) (by positivity)
      _ = ENNReal.ofReal 5 := by
        rw [ENNReal.ofReal_pow (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  refine ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm


end IsotropicDrift.Construction

end
