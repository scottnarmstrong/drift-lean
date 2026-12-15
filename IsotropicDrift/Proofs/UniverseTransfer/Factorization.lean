/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Proofs.UniverseTransfer.CountableSupport

/-!
# Factorization of a random environment through a space in `Type`

For `Ω : Type u` and a random environment `(a, bs)` (jointly measurable fields) together with a
measurable set `Z ⊆ Ω`, there are a space `Ω₁ : Type` (a subset of the Cantor space `ℕ → Bool`
with the trace σ-algebra), a measurable *surjection* `π : Ω → Ω₁` and jointly measurable fields
`ã`, `b̃` on `Ω₁ × ℝ^d` with `a ω x = ã (π ω) x`, `bs m ω x = b̃ m (π ω) x` for all `ω`, `x`, and
`Z = π ⁻¹' Z'` for a measurable `Z'`.

The surjectivity of `π` and the measurable `Z'` are what the transfer of almost-sure
hypotheses uses: a property that holds off `Z` holds off `Z'` at every point of `Ω₁`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UniverseTransfer

universe u

local instance matPolishSpace (d : ℕ) : PolishSpace (PDE.Mat d) :=
  inferInstanceAs (PolishSpace (Fin d → Fin d → ℝ))

variable {d : ℕ}

/-- **Factorization of a random environment** through a measurable surjection onto a space in
`Type` (a subset of the Cantor space), with a prescribed measurable null set pulled back. -/
theorem exists_environment_factorization {Ω : Type u} [MeasurableSpace Ω]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (henv : IsRandomEnvironment a bs) {Z : Set Ω} (hZ : MeasurableSet Z) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (π : Ω → Ω₁) (a₁ : Ω₁ → PDE.Vec d → PDE.Mat d)
      (bs₁ : ℕ → Ω₁ → PDE.Vec d → PDE.Vec d) (Z' : Set Ω₁),
      Measurable π ∧ Function.Surjective π ∧ IsRandomEnvironment a₁ bs₁ ∧
        (∀ ω, a₁ (π ω) = a ω) ∧ (∀ m ω, bs₁ m (π ω) = bs m ω) ∧ MeasurableSet Z' ∧ Z = π ⁻¹' Z' := by
  have hF : Measurable (fun p : Ω × PDE.Vec d =>
      (a p.1 p.2, fun m => bs m p.1 p.2)) :=
    Measurable.prodMk henv.1 (measurable_pi_iff.2 fun m => henv.2 m)
  obtain ⟨π₀, F', Z₀, hπ₀, hF', hFF', hZ₀, hZZ₀⟩ := exists_cantor_factorization hF hZ
  let π₁ : Ω → range π₀ := rangeFactorization π₀
  have hπ₁ : Measurable π₁ := hπ₀.subtype_mk
  have hval : Measurable (fun p : range π₀ × PDE.Vec d => (p.1.1, p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  refine ⟨range π₀, inferInstance, π₁, fun ω₁ x => (F' (ω₁.1, x)).1,
    fun m ω₁ x => (F' (ω₁.1, x)).2 m, Subtype.val ⁻¹' Z₀, hπ₁, Set.rangeFactorization_surjective, ⟨?_, ?_⟩,
    ?_, ?_, measurable_subtype_coe hZ₀, ?_⟩
  · exact measurable_fst.comp (hF'.comp hval)
  · intro m
    exact (measurable_pi_apply m).comp (measurable_snd.comp (hF'.comp hval))
  · intro ω
    funext x
    exact (congrArg Prod.fst (hFF' ω x)).symm
  · intro m ω
    funext x
    exact (congrFun (congrArg Prod.snd (hFF' ω x)) m).symm
  · rw [hZZ₀]
    rfl

end IsotropicDrift.UniverseTransfer

end
