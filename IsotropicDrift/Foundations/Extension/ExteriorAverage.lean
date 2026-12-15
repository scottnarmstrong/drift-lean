/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorDepth
public import PDEFoundation.Measure.BallMaximalStrongNorm

/-!
# Distance-dependent exterior averages

Section 4 of an earlier version, equations E.5 and E.6. Construct the fill,
bound its denominator using exterior volume density, and bound its value
by a maximal function of data on the observation patch.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {E : Set (Vec d)} {η : Vec d → ℝ}

/-- The cutoff appearing in the distance-scaled average. -/
@[expose] noncomputable def exteriorWeight (E : Set (Vec d)) (η : Vec d → ℝ)
    (x y : Vec d) : ℝ := η ((exteriorDepth E x)⁻¹ • (y - x))

/-- The real normalizing mass in E.6. -/
@[expose] noncomputable def exteriorMass (E : Set (Vec d)) (η : Vec d → ℝ)
    (x : Vec d) : ℝ := ∫ y in E, exteriorWeight E η x y

/-- E.6, with the original representative on the closure of the exterior.
Only the values on the open exterior and open obstacle enter the estimates. -/
@[expose] noncomputable def exteriorFill (E : Set (Vec d)) (η u : Vec d → ℝ)
    (x : Vec d) : ℝ := by
  classical
  exact if x ∈ closure E then u x else
    (∫ y in E, exteriorWeight E η x y * u y) / exteriorMass E η x

private theorem weight_eq_one {x y : Vec d} (ht : 0 < exteriorDepth E x)
    (hone : EqOn η 1 (euclideanBall 0 2))
    (hy : y ∈ euclideanBall x (2 * exteriorDepth E x)) :
    exteriorWeight E η x y = 1 := by
  apply hone
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt two_pos, sub_zero, vecEuclideanNorm_smul,
    abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
  exact (div_lt_iff₀ ht).mpr ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy)

/-- The scaled cutoff vanishes outside its triple-depth ball. -/
theorem exteriorWeight_eq_zero {x y : Vec d} (ht : 0 < exteriorDepth E x)
    (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (hy : y ∉ euclideanBall x (3 * exteriorDepth E x)) :
    exteriorWeight E η x y = 0 := by
  apply hzero
  change ¬ _ ∈ euclideanBall (0 : Vec d) 3
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 3),
    sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div, div_lt_iff₀ ht]
  rwa [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)] at hy

/-- The cutoff allows the integral to be restricted to its averaging ball. -/
theorem integral_exteriorWeight_mul_eq_inter {x : Vec d} (ht : 0 < exteriorDepth E x)
    (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ) (u : Vec d → ℝ) :
    (∫ y in E, exteriorWeight E η x y * u y) =
      ∫ y in euclideanBall x (3 * exteriorDepth E x) ∩ E, exteriorWeight E η x y * u y := by
  rw [← Measure.restrict_restrict (isOpen_euclideanBall _ _).measurableSet]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [exteriorWeight_eq_zero ht hzero hy, zero_mul]

private theorem weight_integrableOn {x : Vec d} {s : Set (Vec d)} (hη : Continuous η)
    (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1) (hs : volume s ≠ ⊤) :
    IntegrableOn (exteriorWeight E η x) s := by
  apply (integrableOn_const (C := (1 : ℝ)) hs).mono'
  · exact (hη.comp ((continuous_const (y := (exteriorDepth E x)⁻¹)).smul
      (continuous_id.sub (continuous_const (y := x))))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, exteriorWeight, abs_of_nonneg (hbounds _).1]
      exact (hbounds _).2

/-- If the exterior has volume fraction at least (\theta) in balls centered
in it, the denominator is at least (\theta 6^{-d}) times the full volume
of the ball used for the fill. -/
theorem exteriorMass_lower_bound {x : Vec d} (hne : E.Nonempty)
    (hE : MeasurableSet E) (ht : 0 < exteriorDepth E x) (hη : Continuous η)
    (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hone : EqOn η 1 (euclideanBall 0 2)) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    {θ : ℝ} (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal) :
    (θ / (6 : ℝ) ^ d) * (volume (euclideanBall x (3 * exteriorDepth E x))).toReal ≤
      exteriorMass E η x := by
  let t := exteriorDepth E x
  obtain ⟨z, hz, hsub⟩ := exists_exterior_ball_subset hne ht
  let S := euclideanBall z (t / 2) ∩ E
  let B := euclideanBall x (3 * t)
  have hS : MeasurableSet S := (isOpen_euclideanBall _ _).measurableSet.inter hE
  have hSsub : S ⊆ B ∩ E := by
    intro y hy
    have hmem := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * t)).mp
      (hsub hy.1)
    exact ⟨(mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr
      (hmem.trans_le (by linarith [ht])), hy.2⟩
  have hint : IntegrableOn (exteriorWeight E η x) (B ∩ E) :=
    weight_integrableOn hη hbounds
      (ne_top_of_le_ne_top (volume_euclideanBall_ne_top _ (by positivity))
        (measure_mono inter_subset_left))
  have hmass : exteriorMass E η x = ∫ y in B ∩ E, exteriorWeight E η x y := by
    simpa only [exteriorMass, mul_one] using integral_exteriorWeight_mul_eq_inter ht hzero (fun _ => 1)
  have hval : ∫ y in S, exteriorWeight E η x y = (volume S).toReal := by
    rw [setIntegral_congr_fun hS (fun y hy => weight_eq_one ht hone (hsub hy.1))]
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
  have hvol := volume_euclideanBall_toReal_div_eq_div_pow x z
    (show 0 < t / 2 by positivity) (show 0 < 3 * t by positivity)
  have hratio : 3 * t / (t / 2) = 6 := by
    apply (div_eq_iff (show t / 2 ≠ 0 from (show 0 < t / 2 by positivity).ne')).2
    ring
  rw [hratio, div_eq_iff (volume_euclideanBall_toReal_pos _ (show 0 < t / 2 by positivity)).ne'] at hvol
  calc
    _ = θ * (volume (euclideanBall z (t / 2))).toReal := by
      change (θ / (6 : ℝ) ^ d) * (volume B).toReal = _
      rw [hvol]
      have h6 : (6 : ℝ) ^ d ≠ 0 := by positivity
      field_simp
    _ ≤ (volume S).toReal := hdens z hz _ (by positivity)
    _ = ∫ y in S, exteriorWeight E η x y := hval.symm
    _ ≤ ∫ y in B ∩ E, exteriorWeight E η x y :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall (fun y => (hbounds _).1))
        hSsub.eventuallySubset
    _ = exteriorMass E η x := hmass.symm

/-- The exterior fill keeps the data pointwise on the exterior. -/
theorem exteriorFill_eq {u : Vec d → ℝ} {x : Vec d} (hx : x ∈ E) :
    exteriorFill E η u x = u x :=
  ite_eq_left (subset_closure hx)

/-- Multiplication by a bounded continuous cutoff preserves local integrability. -/
theorem integrableOn_exteriorWeight_mul {x : Vec d} {u : Vec d → ℝ}
    {S : Set (Vec d)} (hη : Continuous η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hu : IntegrableOn u S) :
    IntegrableOn (fun y => exteriorWeight E η x y * u y) S := by
  have hw : Continuous (exteriorWeight E η x) :=
    hη.comp ((continuous_const (y := (exteriorDepth E x)⁻¹)).smul
      (continuous_id.sub (continuous_const (y := x))))
  apply hu.norm.mono' (hw.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul, exteriorWeight,
      abs_of_nonneg (hbounds _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hbounds _).2

/-- An exterior datum lying within a given error of a constant on the averaging
ball has fill value within the same error of that constant. -/
theorem abs_exteriorFill_sub_le_of_oscillation {x : Vec d} {u : Vec d → ℝ}
    (hE : MeasurableSet E) (hx : x ∉ closure E) (ht : 0 < exteriorDepth E x)
    (hη : Continuous η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ) (hmass : 0 < exteriorMass E η x)
    (hu : IntegrableOn u (euclideanBall x (3 * exteriorDepth E x) ∩ E)) {a ε : ℝ}
    (hosc : ∀ y ∈ euclideanBall x (3 * exteriorDepth E x) ∩ E, |u y - a| ≤ ε) :
    |exteriorFill E η u x - a| ≤ ε := by
  let S := euclideanBall x (3 * exteriorDepth E x) ∩ E
  let w := exteriorWeight E η x
  have hfin : volume S ≠ ⊤ := ne_top_of_le_ne_top
    (volume_euclideanBall_ne_top _ (by positivity)) (measure_mono inter_subset_left)
  have hw := weight_integrableOn (E := E) (x := x) hη hbounds hfin
  have hmass_eq : exteriorMass E η x = ∫ y in S, w y := by
    simpa only [exteriorMass, mul_one] using integral_exteriorWeight_mul_eq_inter ht hzero (fun _ => 1)
  have hint := integrableOn_exteriorWeight_mul (E := E) (x := x) hη hbounds hu
  have hc : IntegrableOn (fun y => w y * a) S := hw.mul_const a
  have hdiff : IntegrableOn (fun y => w y * (u y - a)) S := by
    simpa only [mul_sub, Pi.sub_def] using hint.sub hc
  have hid : exteriorFill E η u x - a = (∫ y in S, w y * (u y - a)) / exteriorMass E η x := by
    rw [exteriorFill, ite_eq_right hx, integral_exteriorWeight_mul_eq_inter ht hzero]
    have heq (n : ℝ) : n / exteriorMass E η x - a =
        (n - a * exteriorMass E η x) / exteriorMass E η x := by
      field_simp
    rw [heq]
    congr 1
    rw [hmass_eq]
    simp_rw [mul_sub]
    rw [integral_sub hint hc, integral_mul_const, mul_comm a]
  rw [hid, abs_div, abs_of_pos hmass, div_le_iff₀ hmass]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ y in S, ε * w y := by
      apply setIntegral_mono_on hdiff.abs (hw.const_mul ε)
        ((isOpen_euclideanBall _ _).measurableSet.inter hE)
      intro y hy
      rw [abs_mul, abs_of_nonneg (show 0 ≤ w y from (hbounds _).1), mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hosc y hy) (hbounds _).1
    _ = ε * exteriorMass E η x := by rw [integral_const_mul, hmass_eq]

/-- A cutoff bounded by one bounds the weighted absolute integral by the local data mass. -/
theorem abs_integral_exteriorWeight_mul_le {x : Vec d} {u : Vec d → ℝ}
    {S : Set (Vec d)} (hη : Continuous η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hu : IntegrableOn u S) :
    |∫ y in S, exteriorWeight E η x y * u y| ≤ ∫ y in S, |u y| := by
  have hint := integrableOn_exteriorWeight_mul (E := E) (x := x) hη hbounds hu
  have hle (y : Vec d) : |exteriorWeight E η x y * u y| ≤ |u y| := by
    rw [abs_mul, exteriorWeight, abs_of_nonneg (hbounds _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hbounds _).2
  calc
    _ ≤ ∫ y in S, |exteriorWeight E η x y * u y| := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono hint.abs hu.abs hle

/-- On an obstacle point the fill is dominated by a maximal function of data
from any measurable observation patch containing the averaging ball. -/
theorem enorm_exteriorFill_le_maximal {x : Vec d} {V : Set (Vec d)} {u : Vec d → ℝ}
    (hne : E.Nonempty) (hE : MeasurableSet E)
    (hx : x ∉ closure E)
    (hη : Continuous η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hone : EqOn η 1 (euclideanBall 0 2)) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal)
    (hsub : euclideanBall x (3 * exteriorDepth E x) ⊆ V)
    (hu : IntegrableOn u (euclideanBall x (3 * exteriorDepth E x) ∩ E)) :
    ‖exteriorFill E η u x‖ₑ ≤ ENNReal.ofReal ((6 : ℝ) ^ d / θ) *
      uncenteredBallMaximal ((V ∩ E).indicator u) x := by
  classical
  let t := exteriorDepth E x
  let B := euclideanBall x (3 * t)
  let f := (V ∩ E).indicator u
  let K := (6 : ℝ) ^ d / θ
  have ht : 0 < t := exteriorDepth_pos hne hx
  have hB : MeasurableSet B := (isOpen_euclideanBall _ _).measurableSet
  have hK : 0 < K := by dsimp [K]; positivity
  have hvol := volume_euclideanBall_toReal_pos x (show 0 < 3 * t by positivity)
  have hmass := exteriorMass_lower_bound hne hE ht hη hbounds hone hzero hdens
  have hinv : K⁻¹ = θ / (6 : ℝ) ^ d := by simp only [K, inv_div]
  rw [← hinv] at hmass
  have hmasspos : 0 < exteriorMass E η x := (mul_pos (inv_pos.mpr hK) hvol).trans_le hmass
  have hreal : |exteriorFill E η u x| ≤
      K * ((volume B).toReal⁻¹ * ∫ y in B ∩ E, |u y|) := by
    rw [exteriorFill, ite_eq_right hx, integral_exteriorWeight_mul_eq_inter ht hzero, abs_div,
      abs_of_pos hmasspos]
    apply (div_le_div_of_nonneg_right (abs_integral_exteriorWeight_mul_le hη hbounds hu) hmasspos.le).trans
    have hnum : 0 ≤ ∫ y in B ∩ E, |u y| := integral_nonneg fun y => abs_nonneg _
    have hbase : 0 < K⁻¹ * (volume B).toReal := mul_pos (inv_pos.mpr hK) hvol
    calc
      _ ≤ (∫ y in B ∩ E, |u y|) / (K⁻¹ * (volume B).toReal) :=
        div_le_div_of_nonneg_left hnum hbase hmass
      _ = _ := by rw [div_eq_mul_inv, mul_inv_rev, inv_inv]; ac_rfl
  have hI : ENNReal.ofReal (∫ y in B ∩ E, |u y|) =
      ∫⁻ y in B, ENNReal.ofReal |f y| := by
    rw [ofReal_integral_eq_lintegral_ofReal hu.abs (Filter.Eventually.of_forall
      (fun y => abs_nonneg (u y))), inter_comm, ← Measure.restrict_restrict hE,
      ← lintegral_indicator hE]
    apply setLIntegral_congr_fun hB
    intro y hy
    change E.indicator (fun y => ENNReal.ofReal |u y|) y = ENNReal.ofReal |f y|
    by_cases hyE : y ∈ E
    · have hyVE : y ∈ V ∩ E := ⟨hsub hy, hyE⟩
      rw [indicator_of_mem hyE, show f y = u y from indicator_of_mem hyVE u]
    · rw [indicator_of_notMem hyE, show f y = 0 from indicator_of_notMem
        (show y ∉ V ∩ E from fun hy' => hyE hy'.2) _, abs_zero, ENNReal.ofReal_zero]
  have hxB : x ∈ B := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (show 0 < 3 * t by positivity),
      sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    positivity
  rw [Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le),
    ENNReal.ofReal_inv_of_pos hvol, ENNReal.ofReal_toReal (volume_euclideanBall_ne_top _
      (show 0 ≤ 3 * t by positivity)), hI]
  exact mul_le_mul_right (lintegralAverage_le_uncenteredBallMaximal f (show 0 < 3 * t by positivity)
    hxB) _

/-- Borel data give a Borel representative of the fill. -/
theorem measurable_exteriorFill {u : Vec d → ℝ} (hne : E.Nonempty)
    (hη : Continuous η) (hu : Measurable u) : Measurable (exteriorFill E η u) := by
  classical
  have hd := (lipschitzWith_exteriorDepth hne).continuous.measurable
  have hw : Measurable (fun z : Vec d × Vec d => exteriorWeight E η z.1 z.2) :=
    hη.measurable.comp ((hd.comp measurable_fst).inv.smul (measurable_snd.sub measurable_fst))
  have hden : Measurable (exteriorMass E η) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := volume.restrict E)).measurable
  have hnum : Measurable (fun x => ∫ y in E, exteriorWeight E η x y * u y) :=
    ((hw.mul (hu.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict E)).measurable
  change Measurable ((closure E).piecewise u
    (fun x => (∫ y in E, exteriorWeight E η x y * u y) / exteriorMass E η x))
  exact hu.piecewise isClosed_closure.measurableSet (hnum.div hden)

/-- Localized value bound of E.7 on the obstacle side. The expression uses
only Sobolev data on the observation patch and the volume density of E.5. -/
theorem eLpNorm_exteriorFill_obstacle_le {U V : Set (Vec d)} {u : Vec d → ℝ}
    (hne : E.Nonempty) (hE : MeasurableSet E) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hη : Continuous η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hone : EqOn η 1 (euclideanBall 0 2)) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal)
    (hobs : ∀ x ∈ U \ closure E, euclideanBall x (3 * exteriorDepth E x) ⊆ V)
    {p : ℝ} (hp : 1 < p) (humeas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (volumeOn (V ∩ E))) :
    eLpNorm (exteriorFill E η u) (ENNReal.ofReal p) (volumeOn (U \ closure E)) ≤
      (ENNReal.ofReal ((6 : ℝ) ^ d / θ) *
        ENNReal.ofReal (2 * (((3 : ℝ) ^ d * p / (p - 1)) ^ (1 / p)))) *
        eLpNorm u (ENNReal.ofReal p) (volumeOn (V ∩ E)) := by
  let f := (V ∩ E).indicator u
  have hf : MemLp f (ENNReal.ofReal p) volume := (memLp_indicator_iff_restrict (hV.inter hE)).2 hu
  have hpt : ∀ᵐ x ∂volumeOn (U \ closure E),
      ‖exteriorFill E η u x‖ₑ ≤ ENNReal.ofReal ((6 : ℝ) ^ d / θ) *
        ‖uncenteredBallMaximal f x‖ₑ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec d)))
      (hU.diff isClosed_closure.measurableSet)] with x hx
    have hs := hobs x hx
    let B := euclideanBall x (3 * exteriorDepth E x)
    have ht := exteriorDepth_pos hne hx.2
    have : IsFiniteMeasure (volumeOn (B ∩ E)) := by
      apply isFiniteMeasure_restrict.mpr
      exact ne_top_of_le_ne_top (volume_euclideanBall_ne_top x (by positivity))
        (measure_mono inter_subset_left)
    have hLp : MemLp u (ENNReal.ofReal p) (volumeOn (B ∩ E)) :=
      hu.mono_measure (Measure.restrict_mono (inter_subset_inter_left _ hs) le_rfl)
    rw [enorm_eq_self]
    exact enorm_exteriorFill_le_maximal hne hE hx.2 hη hbounds hone hzero
      hθ hdens hs (hLp.integrable (ENNReal.one_le_ofReal.mpr hp.le))
  have hm := measurable_exteriorFill hne hη humeas
  have hlp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (ENNReal.ofReal p) hm.aestronglyMeasurable hpt
  refine hlp.trans ?_
  rw [mul_assoc, ← eLpNorm_indicator_eq_eLpNorm_restrict (hV.inter hE)]
  exact mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (eLpNorm_uncenteredBallMaximal_le f hp hf)) _

end IsotropicDrift.Foundations.Extension
