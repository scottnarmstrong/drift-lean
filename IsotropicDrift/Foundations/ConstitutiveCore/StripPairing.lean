/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Cauchy–Schwarz on the constitutive strip

The current of the dual test is paired only off the plateaux, since the
filled solution has zero gradient there (Section 11).
-/

public section

open Filter MeasureTheory Set PDE

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {M Q E K : Set (Vec d)}

private theorem integral_vecNormSq_mono {a : Vec d → Vec d} (ha : MemVectorL2On Q a)
    (hEQ : E ⊆ Q) :
    ∫ x in E, vecNormSq (a x) ≤ ∫ x in Q, vecNormSq (a x) :=
  setIntegral_mono_set (integrableOn_vecNormSq_of_memVectorL2On ha)
    (Eventually.of_forall fun _ => vecNormSq_nonneg _) (Eventually.of_forall hEQ)

/-- The two strip pairings in Section 11, with the dual gradient measured on the
full cube and the dual current measured on its exterior to the plateaux. -/
theorem abs_setIntegral_strip_pairing_le
    {q a J w : Vec d → Vec d} (hMQ : M ⊆ Q) (hME : M ⊆ E)
    (hK : MeasurableSet K)
    (hq : MemVectorL2On E q) (ha : MemVectorL2On Q a)
    (hJ : MemVectorL2On Q J) (hw : MemVectorL2On E w)
    (hz : w =ᵐ[volume.restrict (M ∩ K)] 0) :
    |∫ x in M, vecDot (q x) (a x) - vecDot (J x) (w x)| ≤
      Real.sqrt (∫ x in E, vecNormSq (q x)) * Real.sqrt (∫ x in Q, vecNormSq (a x)) +
      Real.sqrt (∫ x in Q \ K, vecNormSq (J x)) * Real.sqrt (∫ x in E, vecNormSq (w x)) := by
  have restrict {v : Vec d → Vec d} {A B : Set (Vec d)}
      (hv : MemVectorL2On B v) (hs : A ⊆ B) : MemVectorL2On A v :=
    fun i => (hv i).mono_measure (Measure.restrict_mono_set volume hs)
  have hqa := integrableOn_vecDot_of_memVectorL2On (restrict hq hME) (restrict ha hMQ)
  have hjw := integrableOn_vecDot_of_memVectorL2On (restrict hJ hMQ) (restrict hw hME)
  have hzero : (∫ x in M ∩ K, vecDot (J x) (w x)) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hz] with x hx
    rw [hx]
    simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hS : M \ K ⊆ Q \ K := fun _ h => ⟨hMQ h.1, h.2⟩
  have hq₁ := abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul
    (restrict hq hME) (restrict ha hMQ)
  have hSM : M \ K ⊆ M := sdiff_subset
  have hq₂ := abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul
    (restrict hJ (hSM.trans hMQ)) (restrict hw (hSM.trans hME))
  rw [integral_sub hqa hjw, ← integral_inter_add_sdiff hK hjw, hzero, zero_add]
  refine (abs_sub _ _).trans (add_le_add (hq₁.trans ?_) (hq₂.trans ?_))
  · exact mul_le_mul (Real.sqrt_le_sqrt (integral_vecNormSq_mono hq hME))
      (Real.sqrt_le_sqrt (integral_vecNormSq_mono ha hMQ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact mul_le_mul (Real.sqrt_le_sqrt (integral_vecNormSq_mono (restrict hJ sdiff_subset) hS))
      (Real.sqrt_le_sqrt (integral_vecNormSq_mono hw (hSM.trans hME))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end IsotropicDrift.Foundations.ConstitutiveCore
