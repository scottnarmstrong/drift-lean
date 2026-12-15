/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.GradientRange
public import IsotropicDrift.Foundations.Neumann.Round
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Annular flux driven by a padded source

Section 12 of an earlier version, has source supported on a narrower
shell than the region available to the tests. This lemma uses the local
Sobolev extension estimate of Section 4 of an earlier version, on a
round shell containing the source. The output pairs with unrestricted
energy tests on the prescribed perforated domain.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {S U : Set (Vec d)}

private theorem memL2On_indicator_of_subset {V : Set (Vec d)} (hS : MeasurableSet S)
    (hSV : S ⊆ V) {f : Vec d → ℝ} (hf : MemL2On S f) :
    MemL2On V (S.indicator f) := by
  change MemLp (S.indicator f) 2 (volume.restrict V)
  rw [memLp_indicator_iff_restrict hS, Measure.restrict_restrict hS,
    inter_eq_left.mpr hSV]
  exact hf

private theorem norm_toLp_indicator_of_subset {V : Set (Vec d)} (hS : MeasurableSet S)
    (hSV : S ⊆ V) {f : Vec d → ℝ} (hf : MemL2On S f) :
    ‖(memL2On_indicator_of_subset hS hSV hf).toLp (S.indicator f)‖ = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  change (eLpNorm (S.indicator f) 2 (volume.restrict V)).toReal = _
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS, Measure.restrict_restrict hS,
    inter_eq_left.mpr hSV]

private theorem setIntegral_indicator_mul_of_subset {V : Set (Vec d)} (hS : MeasurableSet S)
    (hSV : S ⊆ V) (f v : Vec d → ℝ) :
    (∫ x in V, S.indicator f x * v x) = ∫ x in S, f x * v x := by
  simp_rw [← indicator_mul_left S f v]
  rw [setIntegral_indicator hS, inter_eq_right.mpr hSV]

/-- A mean-zero source on the common subregion of a perforated domain and
a round shell has a supported energy current on the perforated domain
if tests there admit the local Sobolev extension into the round shell.
The estimate uses exactly the extension's gradient bound. -/
theorem exists_flux_of_extension_to_scaled_roundAnnulus
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (R : ℝ), 0 < R →
      ∀ (U S : Set (Vec d)), MeasurableSet S → S ⊆ U → S ⊆ roundAnnulus z (R*a) (R*b) →
      ∀ (K : ℝ), 0 ≤ K →
      ∀ (E : H1Function U → H1Function (roundAnnulus z (R*a) (R*b))),
      (∀ v, (E v).toFun =ᵐ[volumeOn S] v.toFun) →
      (∀ v, Real.sqrt (∫ x in roundAnnulus z (R*a) (R*b), vecNormSq ((E v).grad x)) ≤
        K * Real.sqrt (∫ x in U, vecNormSq (v.grad x))) →
      ∀ {f : Vec d → ℝ} (hf : MemL2On S f), MeanZeroOn S f →
      ∃ w : Vec d → Vec d, ∃ hw : GradMemLpOn U 2 w,
        hw.toHilbertVectorLp ∈ (LinearMap.range
          (h1GradientCLM (U := U)).toLinearMap).topologicalClosure ∧
        Real.sqrt (∫ x in U, vecNormSq (w x)) ≤ C * R * K * ‖hf.toLp f‖ ∧
        ∀ v : H1Function U, (∫ x in U, vecDot (w x) (v.grad x)) = ∫ x in S, f x * v x := by
  obtain ⟨C, hC, hsolve⟩ := exists_weakSolution_on_scaled_roundAnnulus hd ha hab
  refine ⟨C, hC, ?_⟩
  intro z R hR U S hSm hSU hSV K hK E hE hgrad f hf hmean
  let V := roundAnnulus z (R*a) (R*b)
  let f₀ := S.indicator f
  have hfV : MemL2On V f₀ := memL2On_indicator_of_subset hSm hSV hf
  have hfU : MemL2On U f₀ := memL2On_indicator_of_subset hSm hSU hf
  have hmV : MeanZeroOn V f₀ := by
    change (∫ x in V, S.indicator f x) = 0
    rw [setIntegral_indicator hSm, inter_eq_right.mpr hSV]
    exact hmean
  have h0 : GradMemLpOn V 2 (0 : Vec d → Vec d) := fun i => by
    simpa only [Pi.zero_apply] using (show MemLp (fun _ : Vec d => (0 : ℝ)) 2 (volumeOn V) from MemLp.zero')
  obtain ⟨u, _, hweak, henergy⟩ := hsolve z R hR hfV hmV h0
  have hn : ‖hfV.toLp f₀‖ = ‖hf.toLp f‖ := norm_toLp_indicator_of_subset hSm hSV hf
  have hz : h0.toHilbertVectorLp = 0 := by
    apply Lp.ext
    filter_upwards [h0.coeFn_toHilbertVectorLp, Lp.coeFn_zero (μ := volumeOn V)
      (E := HilbertVec d) (p := 2)] with x hx hy
    rw [hx, hy]
    rfl
  rw [hn, hz, norm_zero, add_zero] at henergy
  have hk : 0 ≤ C * R * K * ‖hf.toLp f‖ := by positivity
  have hbound (v : H1Function U) : |∫ x in U, f₀ x * v x| ≤
      (C * R * K * ‖hf.toLp f‖) * Real.sqrt (∫ x in U, vecNormSq (v.grad x)) := by
    have hpair := hweak.2.2 (E v)
    have hzero : (∫ x in V, vecDot ((0 : Vec d → Vec d) x) ((E v).grad x)) = 0 := by
      simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero]
    rw [hzero, add_zero] at hpair
    have hfPair : (∫ x in U, f₀ x * v x) = ∫ x in V, f₀ x * E v x := by
      rw [setIntegral_indicator_mul_of_subset hSm hSU, setIntegral_indicator_mul_of_subset hSm hSV]
      exact integral_congr_ae ((hE v).symm.mono fun x hx => congrArg (fun t : ℝ => f x * t) hx)
    rw [hfPair, ← hpair]
    refine (abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul u.gradMemL2
      (E v).gradMemL2).trans ?_
    have h1 := mul_le_mul_of_nonneg_right henergy
      (Real.sqrt_nonneg (∫ x in V, vecNormSq ((E v).grad x)))
    have h2 := mul_le_mul_of_nonneg_left (hgrad v) (by positivity : 0 ≤ C * R * ‖hf.toLp f‖)
    exact (h1.trans h2).trans_eq (by ring)
  obtain ⟨w, hw, hwcl, hwenergy, hp⟩ := exists_flux_of_bounded_scalar_pairing hfU hk hbound
  refine ⟨w, hw, hwcl, hwenergy, ?_⟩
  intro v
  rw [hp v, setIntegral_indicator_mul_of_subset hSm hSU]

end IsotropicDrift.Foundations.Neumann
