/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Foundations.DeRham.WeakDivergence
import PDEFoundation.Sobolev.ClassicalGradient

/-!
# Solenoidal currents across sweep stages

Each one-ball correction is solenoidal on the ambient space.
Consequently subtracting the finitely many corrections at Section 8
preserves solenoidality on the input domain.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem integral_vecDot_test_eq_of_subset {U V : Set (Vec d)} (hUV : U ⊆ V)
    (hV : MeasurableSet V) {φ : Vec d → ℝ} (hφs : tsupport φ ⊆ U) (F : Vec d → Vec d) :
    (∫ x in V, vecDot (F x) (classicalGradient φ x)) =
      ∫ x in U, vecDot (F x) (classicalGradient φ x) := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hUV
  intro x hx
  have hzero : fderiv ℝ φ x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun ht => hx.2 (hφs ht))
  simp only [vecDot, classicalGradient_apply, hzero, zero_apply, mul_zero, Finset.sum_const_zero]

/-- A vector field with `L^p` components on a measurable set is locally integrable there. -/
theorem locallyIntegrableOn_of_vecMemLp {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Set (Vec d)}
    {F : Vec d → Vec d} (hF : VecMemLp p U F) :
    LocallyIntegrableOn F U volume := by
  refine locallyIntegrableOn_of_locallyIntegrable_restrict ?_
  rw [locallyIntegrable_iff]
  intro K hK
  exact integrable_pi_iff.mpr fun i => ((hF i).locallyIntegrable hp).integrableOn_isCompact hK

/-- Test functions supported in a smaller region also test solenoidality
on the original region, in particular on each sweep ball at Section 8. -/
theorem isDivFreeOn_of_subset {U V : Set (Vec d)} (hUV : U ⊆ V) (hV : MeasurableSet V)
    {F : Vec d → Vec d} (hF : IsDivFreeOn V F) : IsDivFreeOn U F := by
  refine ⟨hF.1.mono_set hUV, fun φ hφ hφc hφs => ?_⟩
  change (∫ x in U, vecDot (F x) (classicalGradient φ x)) = 0
  rw [← integral_vecDot_test_eq_of_subset hUV hV hφs F]
  exact hF.2 φ hφ hφc (hφs.trans hUV)

/-- The bundled ambient distributional convention agrees with the
current condition in the outward case of Section 8. -/
theorem is_solenoidal_iff_isDivFreeOn_univ {F : Vec d → Vec d}
    (hF : LocallyIntegrableOn F univ volume) :
    is_solenoidal F ↔ IsDivFreeOn univ F := by
  constructor
  · intro h
    refine ⟨hF, fun φ hs hc _ => ?_⟩
    simpa only [setIntegral_univ, vecDot, WeakTestFunction.partialDeriv] using h ⟨φ, hs, hc,
        subset_univ _⟩
  · intro h φ
    simpa only [setIntegral_univ, vecDot, WeakTestFunction.partialDeriv] using h.2 φ φ.contDiff
        φ.hasCompactSupport φ.tsupport_subset

/-- Changing a current on a null set preserves solenoidality on the
domain on which the a.e. equality holds. -/
theorem isDivFreeOn_congr_ae {U : Set (Vec d)} {F G : Vec d → Vec d}
    (hFG : F =ᵐ[volume.restrict U] G) :
    IsDivFreeOn U F ↔ IsDivFreeOn U G := by
  have he (φ : Vec d → ℝ) :
      (∫ x in U, vecDot (F x) (classicalGradient φ x)) =
        ∫ x in U, vecDot (G x) (classicalGradient φ x) :=
    integral_congr_ae (hFG.mono fun x hx => congrArg (fun z => vecDot z (classicalGradient φ x)) hx)
  constructor
  · exact fun h => ⟨(locallyIntegrableOn_congr hFG).mp h.1, fun φ hs hc hφs =>
      (he φ).symm.trans (h.2 φ hs hc hφs)⟩
  · exact fun h => ⟨(locallyIntegrableOn_congr hFG).mpr h.1, fun φ hs hc hφs =>
      (he φ).trans (h.2 φ hs hc hφs)⟩

private theorem integrable_vecDot_test {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : ∀ i, LocallyIntegrable (fun x => F x i) (volume.restrict U))
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => vecDot (F x) (classicalGradient φ x)) (volume.restrict U) := by
  unfold vecDot
  apply integrable_finsetSum
  intro i _
  change Integrable (fun x => F x i * fderiv ℝ φ x (basisVec i)) (volume.restrict U)
  exact (hF i).integrable_smul_right_of_hasCompactSupport
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφc.fderiv_apply ℝ (basisVec i))

/-- Subtraction of an ambient solenoidal correction preserves the
solenoidality used at the next stage in Section 8. -/
theorem isDivFreeOn_sub_ambient {U : Set (Vec d)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F H : Vec d → Vec d} (hF : VecMemLp p U F) (hH : VecMemLp p univ H)
    (hFsol : IsDivFreeOn U F) (hHsol : is_solenoidal H) :
    IsDivFreeOn U (fun x => F x - H x) := by
  have hHa : VecMemLp p U H := fun i => by
    have hm := hH i
    rw [Measure.restrict_univ] at hm
    exact hm.restrict U
  refine ⟨hFsol.1.sub (locallyIntegrableOn_of_vecMemLp hp hHa), fun φ hφ hφc hφs => ?_⟩
  have hHs := isDivFreeOn_of_subset (subset_univ U) MeasurableSet.univ
    ((is_solenoidal_iff_isDivFreeOn_univ (locallyIntegrableOn_of_vecMemLp hp
      (by simpa [VecMemLp] using hH))).mp hHsol)
  have hFi := integrable_vecDot_test (fun i => (hF i).locallyIntegrable hp) hφ hφc
  have hHi := integrable_vecDot_test (fun i => (hHa i).locallyIntegrable hp) hφ hφc
  change (∫ x in U, vecDot (F x - H x) (classicalGradient φ x)) = 0
  have he (x : Vec d) : vecDot (F x - H x) (classicalGradient φ x) =
      vecDot (F x) (classicalGradient φ x) - vecDot (H x) (classicalGradient φ x) := by
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp_rw [he]
  have hFa : (∫ x in U, vecDot (F x) (classicalGradient φ x)) = 0 :=
    hFsol.2 φ hφ hφc hφs
  have hHa : (∫ x in U, vecDot (H x) (classicalGradient φ x)) = 0 :=
    hHs.2 φ hφ hφc hφs
  rw [integral_sub hFi hHi, hFa, hHa, sub_zero]

/-- A finite sum of ambient solenoidal corrections is solenoidal
(Section 8). -/
theorem is_solenoidal_finsetSum {ι : Type*} (s : Finset ι) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {H : ι → Vec d → Vec d} (hH : ∀ i ∈ s, VecMemLp p univ (H i))
    (hsol : ∀ i ∈ s, is_solenoidal (H i)) :
    is_solenoidal (fun x => ∑ i ∈ s, H i x) := by
  intro φ
  have he (x : Vec d) : (∑ j, (∑ i ∈ s, H i x) j * φ.partialDeriv j x) =
      ∑ i ∈ s, ∑ j, H i x j * φ.partialDeriv j x := by
    simp_rw [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i hi => hsol i hi φ
  · intro i hi
    have hm (j : Fin d) : MemLp (fun x => H i x j) p volume := by
      simpa only [Measure.restrict_univ] using hH i hi j
    simpa only [Measure.restrict_univ, vecDot, classicalGradient_apply,
        WeakTestFunction.partialDeriv] using
      integrable_vecDot_test
      (U := univ) (F := H i) (fun j => ((hm j).restrict univ).locallyIntegrable hp)
      φ.contDiff φ.hasCompactSupport

end IsotropicDrift.Foundations.SweepCore
