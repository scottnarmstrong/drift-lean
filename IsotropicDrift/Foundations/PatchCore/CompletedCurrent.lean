/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.ClassicalGradient

/-!
# Cancellation of the lift divergences

Subtracting the annular lifts gives the solenoidal current of
Section 11.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ} {ι : Type*}

/-- The sum of the divergences of the annular lifts cancels the
divergence of the masked current, as in Section 11. -/
theorem patch_completed_current_solenoidal (I : Finset ι)
    {Y : Vec d → Vec d} {a : ι → Vec d → Vec d} {f : ι → Vec d → ℝ}
    (hY : MemLp Y 2 volume) (ha : ∀ i ∈ I, MemLp (a i) 2 volume)
    (hf : ∀ i ∈ I, MemLp (f i) 2 volume)
    (hdivY : IsWeakDivergence Y (fun x => ∑ i ∈ I, f i x))
    (hdiva : ∀ i ∈ I, IsWeakDivergence (a i) (f i)) :
    IsDivFreeOn univ (fun x => Y x - ∑ i ∈ I, a i x) := by
  have haSum : MemLp (fun x => ∑ i ∈ I, a i x) 2 volume := memLp_finsetSum _ ha
  refine ⟨(hY.sub haSum).locallyIntegrable (by norm_num) |>.locallyIntegrableOn _, ?_⟩
  intro φ hφ hφc _
  let Dφ := classicalGradient φ
  have hD (j : Fin d) : MemLp (fun x => Dφ x j) 2 volume := by
    change MemLp (fun x => fderiv ℝ φ x (basisVec j)) 2 volume
    exact (((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (basisVec j)))
  have hpair (J : Vec d → Vec d) (hJ : MemLp J 2 volume) :
      Integrable (fun x => vecDot (J x) (Dφ x)) volume := by
    unfold vecDot
    exact integrable_finsetSum _ fun i _ => (memLp_pi_iff.mp hJ i).integrable_mul (hD i)
  have he (x : Vec d) :
      vecDot (Y x - ∑ i ∈ I, a i x) (Dφ x) =
        vecDot (Y x) (Dφ x) - ∑ i ∈ I, vecDot (a i x) (Dφ x) := by
    simp only [vecDot, Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  change (∫ x in univ, vecDot (Y x - ∑ i ∈ I, a i x) (Dφ x)) = 0
  rw [Measure.restrict_univ]
  simp only [he]
  rw [integral_sub (hpair Y hY) (integrable_finsetSum _ fun i hi => hpair _ (ha i hi)),
    integral_finsetSum _ fun i hi => hpair _ (ha i hi)]
  have heq0 : (∫ x, vecDot (Y x) (Dφ x)) = -∫ x, (∑ i ∈ I, f i x) * φ x := by
    have h := hdivY.2.2 φ hφ hφc
    change (∫ x, (∑ i ∈ I, f i x) * φ x) = -∫ x, vecDot (Y x) (Dφ x) at h
    linarith only [h]
  have heqi (i : ι) (hi : i ∈ I) : (∫ x, vecDot (a i x) (Dφ x)) =
      -∫ x, f i x * φ x := by
    have h := (hdiva i hi).2.2 φ hφ hφc
    change (∫ x, f i x * φ x) = -∫ x, vecDot (a i x) (Dφ x) at h
    linarith only [h]
  have hφLp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdata : (∫ x, (∑ i ∈ I, f i x) * φ x) = ∑ i ∈ I, ∫ x, f i x * φ x := by
    simp only [Finset.sum_mul]
    exact integral_finsetSum _ fun i hi => (hf i hi).integrable_mul hφLp
  rw [heq0, hdata, Finset.sum_congr rfl heqi, Finset.sum_neg_distrib, sub_self]

end IsotropicDrift.Foundations.PatchCore
