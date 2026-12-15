/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Density
public import IsotropicDrift.Proofs.Clearing.SmoothTestSequence
import PDEFoundation.Sobolev.H1.GraphPairing
import Mathlib.MeasureTheory.Function.L2Space

/-! # Countable tests for the energy gradients on the local clearing domains -/

public section

open PDE Set MeasureTheory IsotropicDrift.Foundations
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem memLp_indicator_hilbert_gradient {U : Set (Vec d)} (hU : MeasurableSet U)
    (u : H1Function U) :
    MemLp (U.indicator (toHilbertVecField u.grad)) 2 volume := by
  apply (memLp_indicator_iff_restrict hU).mpr
  exact gradMemLpOn_iff_memLp_toHilbertVecField.mp u.gradMemL2

/-- The energy class of a gradient, extended by zero to the ambient space. -/
noncomputable def indicatedEnergyGradient {U : Set (Vec d)} (hU : MeasurableSet U) (u : H1Function U) :
    Lp (HilbertVec d) 2 (volume : Measure (Vec d)) :=
  (memLp_indicator_hilbert_gradient hU u).toLp _

theorem indicatedEnergyGradient_ae {U : Set (Vec d)} (hU : MeasurableSet U) (u : H1Function U) :
    ⇑(indicatedEnergyGradient hU u) =ᵐ[volume] U.indicator (toHilbertVecField u.grad) :=
  (memLp_indicator_hilbert_gradient hU u).coeFn_toLp

/-- The (L^2) class of an ambient smooth gradient restricted to a set. -/
@[expose] noncomputable def indicatedSmoothGradient {U : Set (Vec d)} (hU : MeasurableSet U)
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Lp (HilbertVec d) 2 (volume : Measure (Vec d)) :=
  ((memLp_clearing_smooth_gradient φ hφ hc).indicator hU).toLp _

theorem indicatedSmoothGradient_ae {U : Set (Vec d)} (hU : MeasurableSet U)
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ⇑(indicatedSmoothGradient hU φ hφ hc) =ᵐ[volume] U.indicator (toHilbertVecField (classicalGradient φ)) :=
  ((memLp_clearing_smooth_gradient φ hφ hc).indicator hU).coeFn_toLp

private theorem indicator_sub_fields {E : Type*} [AddGroup E]
    (U : Set (Vec d)) (f g : Vec d → E) :
    U.indicator f - U.indicator g = U.indicator (f - g) := by
  ext x
  by_cases hx : x ∈ U <;> simp [hx]

private theorem norm_sub_indicatedSmoothGradient_le {U : Set (Vec d)} (hU : MeasurableSet U)
    {φ ψ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport φ) (hc' : HasCompactSupport ψ) :
    ‖indicatedSmoothGradient hU φ hφ hc - indicatedSmoothGradient hU ψ hψ hc'‖ ≤
      ‖smoothGradientClass φ hφ hc - smoothGradientClass ψ hψ hc'‖ := by
  unfold indicatedSmoothGradient smoothGradientClass
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp, indicator_sub_fields]
  exact ENNReal.toReal_mono
    ((memLp_clearing_smooth_gradient φ hφ hc).sub (memLp_clearing_smooth_gradient ψ hψ hc')).eLpNorm_ne_top
    (eLpNorm_indicator_le _ hU)

private theorem norm_sub_indicatedEnergyGradient_lt {n : ℕ} {U : Set (Vec (n + 1))}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hin : Extension.HasLocalInwardDirections U)
    (u : H1Function U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : Vec (n + 1) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ),
      ‖indicatedSmoothGradient hU.measurableSet ψ hψ hc -
        indicatedEnergyGradient hU.measurableSet u‖ < ε := by
  have he : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  let v : W1pFunction U (ENNReal.ofReal (2 : ℝ)) := he.symm ▸ u.toW1pFunction
  have hvg : v.grad = u.grad := by
    unfold v
    generalize he.symm = h
    generalize ENNReal.ofReal (2 : ℝ) = p at h ⊢
    cases h
    rfl
  obtain ⟨ψ, hψ, hc, hbound⟩ :=
    Extension.exists_compact_smooth_approx_of_local_inward_directions hU hb hin
      (by norm_num : (1 : ℝ) ≤ 2) v (ENNReal.ofReal_pos.mpr hε)
  have hgrad :
      eLpNorm (fun x => vecEuclideanNorm (classicalGradient ψ x - u.grad x)) 2 (volumeOn U) <
        ENNReal.ofReal ε := by
    rw [w1pPairNorm, hvg] at hbound
    have hh := lt_of_le_of_lt (le_add_self : _ ≤ _) hbound
    simpa only [he, Pi.sub_apply] using hh
  refine ⟨ψ, hψ, hc, ?_⟩
  unfold indicatedSmoothGradient indicatedEnergyGradient
  rw [← MemLp.toLp_sub, Lp.norm_toLp, indicator_sub_fields, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet]
  have hmem : MemLp (toHilbertVecField (classicalGradient ψ) - toHilbertVecField u.grad) 2 (volumeOn U) :=
    ((memLp_clearing_smooth_gradient ψ hψ hc).restrict U).sub
      (gradMemLpOn_iff_memLp_toHilbertVecField.mp u.gradMemL2)
  have hnorm :
      eLpNorm (toHilbertVecField (classicalGradient ψ) - toHilbertVecField u.grad) 2 (volumeOn U) =
        eLpNorm (fun x => vecEuclideanNorm (classicalGradient ψ x - u.grad x)) 2 (volumeOn U) := by
    rw [← eLpNorm_norm _ hmem.aestronglyMeasurable]
    simp only [toHilbertVecField_sub, norm_toHilbertVecField_apply]
  rw [← hnorm] at hgrad
  have hh := (ENNReal.toReal_lt_toReal hmem.eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr hgrad
  rwa [ENNReal.toReal_ofReal hε.le] at hh

/-- The same countable tests are dense in the energy gradients on every
bounded open domain admitting local inward translations. -/
theorem exists_clearing_dense_energy_tests (d : ℕ) (hd : 0 < d) :
    ∃ (φ : ℕ → Vec d → ℝ) (hφ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i))
      (hc : ∀ i, HasCompactSupport (φ i)),
      ∀ (U : Set (Vec d)) (hU : IsOpen U), Bornology.IsBounded U →
        Extension.HasLocalInwardDirections U → ∀ u : H1Function U,
        indicatedEnergyGradient hU.measurableSet u ∈ closure
          (range fun i => indicatedSmoothGradient hU.measurableSet (φ i) (hφ i) (hc i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨φ, hφ, hc, hD⟩ := exists_clearing_smooth_gradient_tests (n + 1)
  refine ⟨φ, hφ, hc, fun U hU hUb hin u => Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨ψ, hψ, hψc, hA⟩ := norm_sub_indicatedEnergyGradient_lt hU hUb hin u (half_pos hε)
  obtain ⟨i, hi⟩ := hD ψ hψ hψc (ε / 2) (half_pos hε)
  have hi' := (norm_sub_indicatedSmoothGradient_le hU.measurableSet (hφ i) hψ (hc i) hψc).trans_lt hi
  refine ⟨_, mem_range_self i, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hh := dist_triangle (indicatedSmoothGradient hU.measurableSet (φ i) (hφ i) (hc i))
    (indicatedSmoothGradient hU.measurableSet ψ hψ hψc) (indicatedEnergyGradient hU.measurableSet u)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at hh
  exact hh.trans_lt (by linarith only [hi', hA])

end IsotropicDrift.Construction
