/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMeas.Functional

/-!
# Measurability with respect to the `Frozen` field restriction

The functional of the local coefficient integrals ignores the drift coordinates.
It therefore factors through either restriction and every finite-stage field
sigma-algebra on the domain.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)}

private def toGlobal (E : BoundedBorel U) : BoundedBorel (Set.univ : Set (PDE.Vec d)) :=
  ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩

/-- The coarse-graining functional of the full restriction datum on `U`. -/
noncomputable def coarseGrainedFromLocalRestriction (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (s : BoundedBorel U → PDE.Mat d × (ℕ → PDE.Vec d)) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  coarseGrainedFromIntegrals hU hUb (fun E => (s E).1)

/-- The coarse-graining functional of the full restriction datum on the ambient space. -/
noncomputable def coarseGrainedFromGlobalRestriction (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (s : BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  coarseGrainedFromIntegrals hU hUb (fun E => (s (toGlobal E)).1)

theorem measurable_coarseGrainedFromLocalRestriction (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    Measurable (coarseGrainedFromLocalRestriction hU hUb) :=
  (measurable_coarseGrainedFromIntegrals hU hUb).comp
    (Measurable.of_eval fun E => measurable_fst.comp (measurable_pi_apply E))

theorem measurable_coarseGrainedFromGlobalRestriction (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    Measurable (coarseGrainedFromGlobalRestriction hU hUb) :=
  (measurable_coarseGrainedFromIntegrals hU hUb).comp
    (Measurable.of_eval fun E => measurable_fst.comp (measurable_pi_apply (toGlobal E)))

theorem isCoarseGrained_coarseGrainedFromLocalRestriction (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {a : PDE.Vec d → PDE.Mat d}
    {μ M : ℝ} (h : EllipticOn U a μ M) (b : ℕ → PDE.Vec d → PDE.Vec d) :
    IsCoarseGrained U a (coarseGrainedFromLocalRestriction hU hUb (restrictField U a b)) :=
  isCoarseGrained_coarseGrainedFromIntegrals hU hUb h

theorem isCoarseGrained_coarseGrainedFromGlobalRestriction (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {a : PDE.Vec d → PDE.Mat d}
    {μ M : ℝ} (h : EllipticOn U a μ M) (b : ℕ → PDE.Vec d → PDE.Vec d) :
    IsCoarseGrained U a (coarseGrainedFromGlobalRestriction hU hUb (restrictField Set.univ a b)) :=
  isCoarseGrained_coarseGrainedFromIntegrals hU hUb h

/-- A Borel functional of the global restriction computes the coarse-grained matrix
of every field elliptic on the bounded open domain. -/
theorem exists_measurable_coarseGrainedFromGlobalRestriction (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) :
    ∃ Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) →
        Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ,
      (∀ i j, Measurable (fun s => Φ s i j)) ∧
        ∀ (a : PDE.Vec d → PDE.Mat d) (b : ℕ → PDE.Vec d → PDE.Vec d),
          (∃ μ M, EllipticOn U a μ M) → IsCoarseGrained U a (Φ (restrictField Set.univ a b)) := by
  refine ⟨coarseGrainedFromGlobalRestriction hU hUb, fun i j =>
    (measurable_coarseGrainedFromGlobalRestriction hU hUb).eval_matrix, ?_⟩
  rintro a b ⟨μ, M, h⟩
  exact isCoarseGrained_coarseGrainedFromGlobalRestriction hU hUb h b

/-- Every realization of the coarse-grained matrix on `U` is measurable for
the `Frozen` local sigma-algebra at every stage. -/
theorem measurable_coarseGrained_fieldSigma {Ω : Type*} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (m : ℕ)
    (hell : ∀ ω, ∃ μ M, EllipticOn U (a ω) μ M)
    {A : Ω → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : ∀ ω, IsCoarseGrained U (a ω) (A ω)) :
    Measurable[fieldSigma a bs m U] A := by
  let _ : MeasurableSpace Ω := fieldSigma a bs m U
  let ξ := fun ω (E : BoundedBorel U) =>
    ((restrictField U (a ω) (fun k => bs k ω) E).1,
      fun k : Fin (m + 1) => (restrictField U (a ω) (fun k => bs k ω) E).2 k)
  have hξ : Measurable[fieldSigma a bs m U] ξ := comap_measurable ξ
  have hfirst : Measurable[fieldSigma a bs m U] (fun ω (E : BoundedBorel U) => (ξ ω E).1) :=
    Measurable.of_eval fun E => measurable_fst.comp ((measurable_pi_apply E).comp hξ)
  have heq : A = fun ω => coarseGrainedFromIntegrals hU hUb (fun E => (ξ ω E).1) := by
    funext ω
    obtain ⟨μ, M, h⟩ := hell ω
    exact (hA ω).unique
      (isCoarseGrained_coarseGrainedFromLocalRestriction hU hUb h (fun k => bs k ω))
  rw [heq]
  exact (measurable_coarseGrainedFromIntegrals hU hUb).comp hfirst

end IsotropicDrift.Foundations
