/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Ellipticity
public import PDEFoundation.Ambient.CoefficientField
import Mathlib.Analysis.Matrix.Order

/-! # An everywhere admissible random-field representative

The Claim takes coefficient realizations on the whole probability space.
Replace the coefficient by the identity on a measurable null superset of
the exceptional realizations in the ellipticity assumption.
-/

public section

open PDE MeasureTheory Set Matrix

namespace IsotropicDrift.Proofs.Contraction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Ω → CoeffField d}

/-- The a.s. spatial ellipticity can be imposed on every realization after
an almost-surely equal measurable modification. -/
theorem exists_elliptic_representative {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (ha : Measurable (Function.uncurry a)) (he : Ellipticity P 1 (1 + c₀) a) :
    ∃ c : Ω → CoeffField d, Measurable (Function.uncurry c) ∧ c =ᵐ[P] a ∧
      ∀ ω, ∀ᵐ x ∂(volume : Measure (Vec d)), IsEllipticMatrix 1 (1 + c₀) (c ω x) := by
  classical
  have hLam : (1 : ℝ) ≤ 1 + c₀ := le_add_of_nonneg_right hc₀
  have he' : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), IsEllipticMatrix 1 (1 + c₀) (a ω x) :=
    he.mono fun ω hω => hω.mono fun x hx => ⟨one_pos, hLam, fun v => (hx v).1, fun v => (hx v).2⟩
  obtain ⟨Z, hSub, hZ, hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp he')
  let c : Ω → CoeffField d := fun ω x => if ω ∈ Z then 1 else a ω x
  refine ⟨c, Measurable.ite (measurable_fst hZ) measurable_const ha, ?_, ?_⟩
  · have hnot : ∀ᵐ ω ∂P, ω ∉ Z := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hNull)
    exact hnot.mono fun ω hω => funext fun x => ite_eq_right hω
  · intro ω
    by_cases hω : ω ∈ Z
    · have hi : IsEllipticMatrix 1 (1 + c₀) (1 : Mat d) := by
        refine ⟨one_pos, hLam, ?_, ?_⟩
        · intro v
          change 1 * vecNormSq v ≤ vecDot v ((1 : Mat d) *ᵥ v)
          rw [one_mulVec, one_mul, vecNormSq]
        · intro v
          change (1 + c₀)⁻¹ * vecNormSq v ≤ vecDot v ((1 : Mat d)⁻¹ *ᵥ v)
          rw [inv_one, one_mulVec, ← vecNormSq]
          exact mul_le_of_le_one_left (vecNormSq_nonneg _) (inv_le_one_of_one_le₀ hLam)
      exact Filter.Eventually.of_forall fun x => by simpa only [c, ite_eq_left hω] using hi
    · have hgood : ∀ᵐ x ∂(volume : Measure (Vec d)), IsEllipticMatrix 1 (1 + c₀) (a ω x) := by
        by_contra hn
        exact hω (hSub hn)
      simpa only [c, ite_eq_right hω] using hgood

end IsotropicDrift.Proofs.Contraction

end
