/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.Comparison
import IsotropicDrift.Foundations.UnitCore.Comparison
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Maximum principle for the capacitary comparisons

The two signs of the difference between a harmonic component and its
barrier are compared by l.rough(i), as at Section 13.
The Dirichlet comparison is formulated as a zero-trace positive-part test.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

variable {d : ℕ} {U : Set (Vec d)} {a : CoeffField d}

/-- For two weak harmonic functions, order in the Sobolev trace sense implies
a.e. order (Section 6, as used in Section 13). -/
theorem ae_le_of_harmonic_trace_order (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {κ M : ℝ} (hκ : 0 < κ) (ha : IsBoundedCoercive a U κ M)
    {u b : H1Function U}
    (hu : IsWeakDivergenceFormH10SolutionOn a U u 0 0)
    (hb : IsWeakDivergenceFormH10SolutionOn a U b 0 0)
    (htrace : MemH10 U (fun x => max (u x - b x) 0)) :
    ∀ᵐ x ∂volumeOn U, u x ≤ b x := by
  let w := u - b
  have hm : MemDriftLpOn U (0 : Vec d → Vec d) := memDriftLpOn_of_components fun _ => by
    change MemLp (0 : Vec d → ℝ) _ _
    exact MemLp.zero
  have hsol : IsWeakSol U a 0 0 0 w := by
    intro φ
    obtain ⟨hi, he⟩ := hu φ
    obtain ⟨hj, hf⟩ := hb φ
    have heq (x : Vec d) : vecDot (matVecMul (a x) (w.grad x)) (φ.grad x) =
        vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) -
          vecDot (matVecMul (a x) (b.grad x)) (φ.grad x) := by
      change vecDot ((a x).mulVec (u.grad x - b.grad x)) (φ.grad x) = _
      rw [Matrix.mulVec_sub]
      simp only [vecDot, matVecMul_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
        sub_mul, Finset.sum_sub_distrib]
    refine ⟨?_, ?_, ?_⟩
    · exact (hi.flux_integrable.sub hj.flux_integrable).congr
        (Eventually.of_forall fun x => (heq x).symm)
    · simp only [Pi.zero_apply, DGNM.vecDot_zero_left, zero_mul, integrableOn_zero]
    · simp only [Pi.zero_apply, zero_mul, DGNM.vecDot_zero_left, integral_zero, sub_zero] at he hf
      simp only [heq, Pi.zero_apply, DGNM.vecDot_zero_left, zero_mul, integral_zero, add_zero]
      rw [integral_sub hi.flux_integrable hj.flux_integrable, he, hf, sub_zero]
  have htr : MemH10 U (fun x => max (w x - 0) 0) := by
    change MemH10 U (fun x => max (u x - b x - 0) 0)
    simpa only [sub_zero] using htrace
  filter_upwards [ae_le_of_weakSol hd hU hUb hκ ha hm w hsol htr] with x hx
  exact sub_nonpos.mp hx

/-- Apply the trace comparison to both signs of a harmonic field, as in
Section 13. -/
theorem ae_abs_le_of_harmonic_barrier (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {κ M : ℝ} (hκ : 0 < κ) (ha : IsBoundedCoercive a U κ M)
    {u b : H1Function U}
    (hu : IsWeakDivergenceFormH10SolutionOn a U u 0 0)
    (hb : IsWeakDivergenceFormH10SolutionOn a U b 0 0)
    (htrace_pos : MemH10 U (fun x => max (u x - b x) 0))
    (htrace_neg : MemH10 U (fun x => max (-u x - b x) 0)) :
    ∀ᵐ x ∂volumeOn U, |u x| ≤ b x := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  let v := (H1Function.const 0 : H1Function U) - u
  have hv : IsWeakDivergenceFormH10SolutionOn a U v 0 0 := by
    have he : (fun x : Vec d => -(0 : Vec d → Vec d) x) = 0 := by
      funext x
      simp only [Pi.zero_apply, neg_zero]
    simpa only [he, v] using neg_divergence_form hu
  have htrace : MemH10 U (fun x => max (v x - b x) 0) := by
    have he (x : Vec d) : v x = -u x := zero_sub _
    simp only [he]
    exact htrace_neg
  filter_upwards [ae_le_of_harmonic_trace_order hd hU hUb hκ ha hu hb htrace_pos,
    ae_le_of_harmonic_trace_order hd hU hUb hκ ha hv hb htrace] with x h₁ h₂
  have h₂' : -u x ≤ b x := by
    change 0 - u x ≤ b x at h₂
    rwa [zero_sub] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂', h₁⟩

end IsotropicDrift.Foundations.UnitCore
