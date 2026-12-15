/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.WellPosed
public import IsotropicDrift.Foundations.RoughDrift.Rellich.Hilbert
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurable evaluations of the weak forms

Jointly measurable input fields give measurable integrals against each
fixed energy test. Fixed Sobolev representatives may be replaced by their
Borel versions before taking the parameter integral.
-/

public section

open PDE MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {U : Set (Vec d)}
  {c : Ω → CoeffField d} {e : Ω → Vec d → Vec d} {κ M : Ω → ℝ}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem measurable_diffusion_pair {G W : Vec d → Vec d}
    (hc : Measurable (Function.uncurry c)) (hG : AEMeasurable G (volumeOn U))
    (hW : AEMeasurable W (volumeOn U)) :
    Measurable fun ω => ∫ x in U, vecDot (matVecMul (c ω x) (G x)) (W x) := by
  have hG' (i : Fin d) : Measurable fun p : Ω × Vec d => hG.mk G p.2 i :=
    (measurable_pi_apply i).comp (hG.measurable_mk.comp measurable_snd)
  have hW' (i : Fin d) : Measurable fun p : Ω × Vec d => hW.mk W p.2 i :=
    (measurable_pi_apply i).comp (hW.measurable_mk.comp measurable_snd)
  have hm : Measurable fun p : Ω × Vec d =>
      vecDot (matVecMul (c p.1 p.2) (hG.mk G p.2)) (hW.mk W p.2) := by
    simp only [vecDot, matVecMul]
    exact Finset.measurable_sum _ fun i _ =>
      (Finset.measurable_sum _ fun j _ => (hc.eval_matrix (i := i) (j := j)).mul (hG' j)).mul (hW' i)
  have hi := (hm.stronglyMeasurable.integral_prod_right' (ν := volumeOn U)).measurable
  convert hi using 1
  funext ω
  apply integral_congr_ae
  filter_upwards [hG.ae_eq_mk, hW.ae_eq_mk] with x hx hy
  rw [← hx, ← hy]

private theorem measurable_drift_pair {G : Vec d → Vec d} {w : Vec d → ℝ}
    (he : Measurable (Function.uncurry e)) (hG : AEMeasurable G (volumeOn U))
    (hw : AEMeasurable w (volumeOn U)) :
    Measurable fun ω => ∫ x in U, vecDot (e ω x) (G x) * w x := by
  have hm : Measurable fun p : Ω × Vec d =>
      vecDot (e p.1 p.2) (hG.mk G p.2) * hw.mk w p.2 := by
    simp only [vecDot]
    exact (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp he).mul
        ((measurable_pi_apply i).comp (hG.measurable_mk.comp measurable_snd))).mul
        (hw.measurable_mk.comp measurable_snd)
  have hi := (hm.stronglyMeasurable.integral_prod_right' (ν := volumeOn U)).measurable
  convert hi using 1
  funext ω
  apply integral_congr_ae
  filter_upwards [hG.ae_eq_mk, hw.ae_eq_mk] with x hx hy
  rw [← hx, ← hy]

private theorem aemeasurable_of_memVectorL2On {G : Vec d → Vec d} (hG : MemVectorL2On U G) :
    AEMeasurable G (volumeOn U) :=
  aemeasurable_pi_iff.2 fun i => (hG i).aemeasurable

/-- The physical functional tested against a fixed energy vector is
measurable for each fixed gradient. -/
theorem measurable_physicalIntoDual_apply (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U)
    (hc : Measurable (Function.uncurry c)) (he : Measurable (Function.uncurry e))
    (hcB : ∀ ω, IsBoundedCoercive (c ω) U (κ ω) (M ω))
    (heB : ∀ ω, MemDriftLpOn U (e ω))
    (G : HilbertVectorLp U 2) (z : Rellich.H10HilbertGraph hU) :
    Measurable fun ω => physicalIntoDual hd hU hUb (hcB ω) (heB ω) G z := by
  obtain ⟨φ, rfl⟩ := exists_toH10HilbertGraph hU z
  let hG := nativeRepresentative_memVectorL2On G
  have hG' : hG.toHilbertVectorLp = G := by
    apply Lp.ext
    filter_upwards [hG.coeFn_toHilbertVectorLp] with x hx
    simpa only [nativeRepresentative, toHilbertVecField, Vec.toHilbertVec_toVec] using hx
  rw [← hG']
  simp only [physicalIntoDual_apply]
  exact (measurable_diffusion_pair hc (aemeasurable_of_memVectorL2On hG)
    (aemeasurable_of_memVectorL2On φ.gradMemL2)).add
      (measurable_drift_pair he (aemeasurable_of_memVectorL2On hG) φ.memL2.aemeasurable)

/-- Each coefficient-dependent scalar source evaluation is measurable. -/
theorem measurable_sourceIntoDual_apply (hU : IsOpen U) {f : Ω → Vec d → ℝ}
    (hf : Measurable (Function.uncurry f)) (hf₂ : ∀ ω, MemL2On U (f ω))
    (z : Rellich.H10HilbertGraph hU) :
    Measurable fun ω => sourceIntoDual hU ((hf₂ ω).toLp (f ω)) z := by
  obtain ⟨φ, rfl⟩ := exists_toH10HilbertGraph hU z
  simp only [sourceIntoDual_apply]
  let h := φ.memL2.aemeasurable
  have hm : Measurable fun p : Ω × Vec d => f p.1 p.2 * h.mk φ.toFun p.2 :=
    hf.mul (h.measurable_mk.comp measurable_snd)
  have hi := (hm.stronglyMeasurable.integral_prod_right' (ν := volumeOn U)).measurable
  convert hi using 1
  funext ω
  apply integral_congr_ae
  filter_upwards [h.ae_eq_mk] with x hx
  rw [← hx]

/-- The flux load of the unit lift in the adjoint equation is measurable on
each fixed test. -/
theorem measurable_fluxIntoDual_apply (hU : IsOpen U) (he : Measurable (Function.uncurry e))
    (he₂ : ∀ ω, MemVectorL2On U (e ω)) (z : Rellich.H10HilbertGraph hU) :
    Measurable fun ω => fluxIntoDual hU (he₂ ω).toHilbertVectorLp z := by
  obtain ⟨φ, rfl⟩ := exists_toH10HilbertGraph hU z
  simp only [fluxIntoDual_apply]
  have h := measurable_drift_pair (w := fun _ => (1 : ℝ)) he
    (aemeasurable_of_memVectorL2On φ.gradMemL2) aemeasurable_const
  simpa only [mul_one] using h

end

end IsotropicDrift.Foundations.SolutionOperators
