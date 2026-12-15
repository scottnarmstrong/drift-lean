/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import PDEFoundation.Sobolev.WeakDerivative.Congruence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak gradients and weak divergences are local (Section 11)

A weak gradient, or a weak divergence, of a field is determined a.e. on an open set by the field
on that set. Normalized norms respect a.e. equality.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- Weak gradients of two functions which agree on an open set agree a.e. there. -/
theorem subLoc_weakGrad_ae {O : Set (Vec d)} (hO : IsOpen O) {u u' : Vec d → ℝ}
    {D D' : Vec d → Vec d} (hu : LocallyIntegrable u volume)
    (hu' : LocallyIntegrable u' volume) (hD : VecMemLp ⊤ univ D) (hD' : VecMemLp ⊤ univ D')
    (h : HasWeakGradientOn univ u D) (h' : HasWeakGradientOn univ u' D')
    (heq : ∀ x ∈ O, u x = u' x) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ O → D x = D' x := by
  have loc (E : Vec d → Vec d) (hE : VecMemLp ⊤ univ E) (i : Fin d) :
      LocallyIntegrableOn (fun x => E x i) O volume := by
    have h1 : MemLp (fun x => E x i) ⊤ volume := by
      have := hE i
      rwa [Measure.restrict_univ] at this
    exact (h1.locallyIntegrable le_top).locallyIntegrableOn O
  have key (i : Fin d) : ∀ᵐ x ∂(volume.restrict O), D x i = D' x i :=
    PDE.HasWeakPartialDerivOn.ae_eq_of_ae_eq_value (i := i) hO (hu.locallyIntegrableOn O)
      (hu'.locallyIntegrableOn O) (loc D hD i) (loc D' hD' i)
      (ae_restrict_of_forall_mem hO.measurableSet heq)
      ((h.restrict hO (subset_univ O)) i) ((h'.restrict hO (subset_univ O)) i)
  have hall : ∀ᵐ x ∂(volume.restrict O), D x = D' x :=
    (ae_all_iff.mpr key).mono fun _ hx => funext hx
  exact (ae_restrict_iff' hO.measurableSet).mp hall

/-- Weak divergences of two fields which agree a.e. on an open set agree a.e. there. -/
theorem subLoc_weakDiv_ae {O : Set (Vec d)} (hO : IsOpen O) {J J' : Vec d → Vec d}
    {D D' : Vec d → ℝ} (h : IsWeakDivergence J D) (h' : IsWeakDivergence J' D')
    (heq : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ O → J x = J' x) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ O → D x = D' x := by
  have hz := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => D x - D' x) ((h.2.1.sub h'.2.1).locallyIntegrableOn O) fun φ hφ hc hs => by
    have hint (E : Vec d → ℝ) (hE : LocallyIntegrable E volume) :
        Integrable (fun x => E x * φ x) volume := by
      have := hE.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
      exact this
    have e1 := h.2.2 φ hφ hc
    have e2 := h'.2.2 φ hφ hc
    have e3 : (∫ x, vecDot (J x) (fun i => fderiv ℝ φ x (basisVec i))) =
        ∫ x, vecDot (J' x) (fun i => fderiv ℝ φ x (basisVec i)) := by
      refine integral_congr_ae ?_
      filter_upwards [heq] with x hx
      by_cases hxO : x ∈ O
      · rw [hx hxO]
      · have h0 : fderiv ℝ φ x = 0 :=
          fderiv_of_notMem_tsupport ℝ fun hxs => hxO (hs hxs)
        have h1 (v : Vec d) : vecDot v (fun i => fderiv ℝ φ x (basisVec i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [h0]
          exact mul_zero _
        rw [h1, h1]
    have e4 : (fun x => φ x • (D x - D' x)) = fun x => D x * φ x - D' x * φ x := by
      funext x
      rw [smul_eq_mul]
      ring
    rw [e4, integral_sub (hint D h.2.1) (hint D' h'.2.1), e1, e2, e3, sub_self]
  filter_upwards [hz] with x hx hxO
  exact sub_eq_zero.mp (hx hxO)

/-- Normalized norms of fields which agree a.e. on the set agree. -/
theorem subLoc_vecAvgLpNorm_congr {q : ℝ≥0∞} {S : Set (Vec d)} {F F' : Vec d → Vec d}
    (h : ∀ᵐ x ∂(volume.restrict S), F x = F' x) :
    vecAvgLpNorm q S F = vecAvgLpNorm q S F' := by
  unfold vecAvgLpNorm avgLpNorm
  refine eLpNorm_congr_ae ?_
  exact Measure.ae_smul_measure (h.mono fun x hx => by simp only [hx]) _

end IsotropicDrift.Construction

end
