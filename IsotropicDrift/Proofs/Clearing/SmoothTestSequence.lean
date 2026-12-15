/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.EuclideanGradient
public import PDEFoundation.Sobolev.ClassicalGradient
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Bases

/-! # A countable family of smooth energy tests -/

public section

open PDE Set MeasureTheory TopologicalSpace
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Compactly supported smooth gradients belong to the ambient energy space. -/
theorem memLp_clearing_smooth_gradient (φ : Vec d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    MemLp (toHilbertVecField (classicalGradient φ)) 2 volume := by
  have h := (W1pFunction.ofContDiff isOpen_univ (hφ.of_le (by norm_num)) hc 2).gradMemLp
  rw [gradMemLpOn_iff_memLp_toHilbertVecField, volumeOn, Measure.restrict_univ] at h
  exact h

/-- The ambient energy class of a compactly supported smooth gradient. -/
@[expose] noncomputable def smoothGradientClass (φ : Vec d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Lp (HilbertVec d) 2 (volume : Measure (Vec d)) :=
  (memLp_clearing_smooth_gradient φ hφ hc).toLp _

theorem smoothGradientClass_ae (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    ⇑(smoothGradientClass φ hφ hc) =ᵐ[volume] toHilbertVecField (classicalGradient φ) :=
  (memLp_clearing_smooth_gradient φ hφ hc).coeFn_toLp

/-- A single countable sequence approximates every smooth gradient in the
ambient energy space. Restriction then approximates the same tests on any
measurable subset of the ambient space. -/
theorem exists_clearing_smooth_gradient_tests (d : ℕ) :
    ∃ (φ : ℕ → Vec d → ℝ) (hφ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i))
      (hc : ∀ i, HasCompactSupport (φ i)),
      ∀ ψ : Vec d → ℝ, ∀ hψ : ContDiff ℝ (⊤ : ℕ∞) ψ, ∀ hd : HasCompactSupport ψ,
        ∀ ε : ℝ, 0 < ε → ∃ i,
          ‖smoothGradientClass (φ i) (hφ i) (hc i) - smoothGradientClass ψ hψ hd‖ < ε := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let H := Lp (HilbertVec d) 2 (volume : Measure (Vec d))
  let S : Set H := {G | ∃ ψ : Vec d → ℝ, ∃ hψ : ContDiff ℝ (⊤ : ℕ∞) ψ,
    ∃ hc : HasCompactSupport ψ, G = smoothGradientClass ψ hψ hc}
  have hw : HasCompactSupport (0 : Vec d → ℝ) := HasCompactSupport.zero
  have hs : S.Nonempty :=
    ⟨smoothGradientClass 0 (contDiff_const (c := (0 : ℝ))) hw, 0, contDiff_const, hw, rfl⟩
  let : Nonempty S := hs.to_subtype
  obtain ⟨v, hv⟩ := exists_dense_seq S
  choose φ hφ hc he using fun i => (v i).property
  refine ⟨φ, hφ, hc, fun ψ hψ hψc ε hε => ?_⟩
  let G : S := ⟨smoothGradientClass ψ hψ hψc, ψ, hψ, hψc, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hv G) ε hε
  refine ⟨i, ?_⟩
  have hi' : dist (v i).val G.val < ε := by
    change dist (v i) G < ε
    rwa [dist_comm]
  rw [dist_eq_norm, he i] at hi'
  exact hi'

end IsotropicDrift.Construction
