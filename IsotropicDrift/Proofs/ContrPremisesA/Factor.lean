/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.FieldSigma
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Local functions of a realization factor through the field

A real function on the realization space which is `F_m(W)`-measurable is a measurable function of
the local integrals of the field on `W`: it extends to a function on the probability space which
is `fieldSigma a bs m W`-measurable, and it is a measurable function of the local integrals of
the whole realization (Section 6).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The restriction of the field to `W` read off from a realization. -/
private noncomputable def factorRestrict (m : ℕ) (W : Set (PDE.Vec d)) (ω : Realization d)
    (E : BoundedBorel W) : PDE.Mat d × (Fin (m + 1) → PDE.Vec d) :=
  ((restrictField W ω.a ω.b E).1, fun k : Fin (m + 1) => (restrictField W ω.a ω.b E).2 k)

/-- A real `F_m(W)`-measurable function on the realization space extends to an
`F_m(W)`-measurable function on the probability space. -/
theorem exists_fieldSigma_factor {Ω : Type*} {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {Lam : ℝ} {m : ℕ} {W : Set (PDE.Vec d)}
    {f : RealSpace d Lam → ℝ} (hf : Measurable[realSigmaOn Lam m W] f) :
    ∃ X : Ω → ℝ, Measurable[fieldSigma a bs m W] X ∧
      ∀ (ω : Ω) (h : InRealizationSpace Lam (realize a bs ω)), X ω = f ⟨realize a bs ω, h⟩ := by
  have hcomap : realSigmaOn (d := d) Lam m W =
      MeasurableSpace.comap ((factorRestrict m W) ∘ (Subtype.val : RealSpace d Lam → Realization d))
        inferInstance := by
    unfold realSigmaOn realSigma
    rw [MeasurableSpace.comap_comp]
    rfl
  have h := hf
  rw [hcomap] at h
  obtain ⟨g, hg, hfg⟩ := h.exists_eq_measurable_comp
  refine ⟨fun ω => g (factorRestrict m W (realize a bs ω)), ?_, fun ω h => ?_⟩
  · have hT : Measurable[fieldSigma a bs m W] fun ω => factorRestrict m W (realize a bs ω) :=
      comap_measurable _
    exact hg.comp hT
  · exact (congrFun hfg ⟨realize a bs ω, h⟩).symm

/-- A real `F_m(W)`-measurable function on the realization space is a measurable function of the
local integrals of the whole realization. -/
theorem exists_univ_factor_real {Lam : ℝ} {m : ℕ} {W : Set (PDE.Vec d)}
    {f : RealSpace d Lam → ℝ} (hf : Measurable[realSigmaOn Lam m W] f) :
    ∃ Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → ℝ,
      Measurable Φ ∧ ∀ ω : RealSpace d Lam, Φ (restrictField Set.univ ω.1.a ω.1.b) = f ω := by
  let res (s : BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d))
      (E : BoundedBorel W) : PDE.Mat d × (Fin (m + 1) → PDE.Vec d) :=
    ((s ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩).1,
      fun k => (s ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩).2 k)
  have hres : Measurable res := by
    refine Measurable.of_eval fun E => Measurable.prodMk (measurable_pi_apply _).fst ?_
    exact Measurable.of_eval fun k => (measurable_pi_apply k.val).comp
      (measurable_pi_apply (⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩ :
        BoundedBorel (Set.univ : Set (PDE.Vec d)))).snd
  let T (ω : RealSpace d Lam) := res (restrictField Set.univ ω.1.a ω.1.b)
  have hcomap : realSigmaOn Lam m W = MeasurableSpace.comap T inferInstance := by
    unfold realSigmaOn realSigma
    rw [MeasurableSpace.comap_comp]
    rfl
  have h := hf
  rw [hcomap] at h
  obtain ⟨g, hg, hfg⟩ := h.exists_eq_measurable_comp
  exact ⟨fun s => g (res s), hg.comp hres, fun ω => (congrFun hfg ω).symm⟩

end IsotropicDrift.Construction

end
