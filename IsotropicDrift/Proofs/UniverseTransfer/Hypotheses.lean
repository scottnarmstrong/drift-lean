/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Homogenization.Geometry.SignedPermutation
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Proofs.UniverseTransfer.Measurability

/-!
# Pushing the hypotheses of the structure theorem forward along `π : Ω → Ω₁`

Throughout, `a₁, bs₁` are fields on `Ω₁` with `a₁ (π ω) = a ω` and `bs₁ m (π ω) = bs m ω`, and
`P₁ = P.map π`.  Laws of realizations are pushed forward by `Measure.map_map`; almost-sure
hypotheses by a measurable null set `Z = π ⁻¹' Z'` and the surjectivity of `π`.
-/

public section

open MeasureTheory

namespace IsotropicDrift.UniverseTransfer

variable {d : ℕ} {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {π : Ω → Ω₁}
  {P : Measure Ω} {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
  {a₁ : Ω₁ → PDE.Vec d → PDE.Mat d} {bs₁ : ℕ → Ω₁ → PDE.Vec d → PDE.Vec d}

/-- An almost-sure property of `Ω` that holds off `Z = π ⁻¹' Z'` gives an almost-sure property
on `Ω₁` for `P.map π`, when `π` is surjective. -/
theorem ae_map_of_forall (hπ : Measurable π) (hsurj : Function.Surjective π) {Z : Set Ω}
    {Z' : Set Ω₁} (hZ : Z = π ⁻¹' Z') (hZ' : MeasurableSet Z') (hP : P Z = 0) {p : Ω₁ → Prop}
    (h : ∀ ω, ω ∉ Z → p (π ω)) : ∀ᵐ ω₁ ∂(P.map π), p ω₁ := by
  rw [ae_iff]
  refine measure_mono_null (t := Z') ?_ ?_
  · intro ω₁ hω₁
    by_contra hn
    obtain ⟨ω, rfl⟩ := hsurj ω₁
    exact hω₁ (h ω (by rw [hZ]; exact hn))
  · rw [Measure.map_apply hπ hZ', ← hZ]
    exact hP

/-- Stationarity transfers to `Ω₁`. -/
theorem stationarity_map (hπ : Measurable π) (ha : ∀ ω, a₁ (π ω) = a ω)
    (hb : ∀ m ω, bs₁ m (π ω) = bs m ω) (h₁ : IsRandomEnvironment a₁ bs₁)
    (h : Stationarity P a bs) : Stationarity (P.map π) a₁ bs₁ := by
  intro z
  have hA : Measurable (Function.uncurry fun ω₁ x => a₁ ω₁ (x + latticePoint z)) :=
    h₁.1.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  have hB : ∀ m, Measurable (Function.uncurry fun ω₁ x => bs₁ m ω₁ (x + latticePoint z)) :=
    fun m => (h₁.2 m).comp (measurable_fst.prodMk (measurable_snd.add_const _))
  rw [Measure.map_map (measurable_restrictField hA hB _) hπ,
    Measure.map_map (measurable_restrictField h₁.1 h₁.2 _) hπ]
  convert h z using 2 <;> funext ω <;> simp [Function.comp, ha, hb]


private theorem measurable_matVecMul (R : PDE.Mat d) : Measurable (PDE.matVecMul R) := by
  refine Continuous.measurable ?_
  unfold PDE.matVecMul
  fun_prop

private theorem measurable_conj (R : PDE.Mat d) :
    Measurable (fun A : PDE.Mat d => R.transpose * A * R) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable

/-- Signed-permutation symmetry transfers to `Ω₁`. -/
theorem signedPermutationSymmetry_map (hπ : Measurable π) (ha : ∀ ω, a₁ (π ω) = a ω)
    (hb : ∀ m ω, bs₁ m (π ω) = bs m ω) (h₁ : IsRandomEnvironment a₁ bs₁)
    (h : SignedPermutationSymmetry P a bs) : SignedPermutationSymmetry (P.map π) a₁ bs₁ := by
  intro R hR
  have hRx : Measurable fun p : Ω₁ × PDE.Vec d => (p.1, PDE.matVecMul R p.2) :=
    measurable_fst.prodMk ((measurable_matVecMul R).comp measurable_snd)
  have hA : Measurable (Function.uncurry fun ω₁ x =>
      R.transpose * a₁ ω₁ (PDE.matVecMul R x) * R) :=
    (measurable_conj R).comp (h₁.1.comp hRx)
  have hB : ∀ m, Measurable (Function.uncurry fun ω₁ x =>
      PDE.matVecMul R.transpose (bs₁ m ω₁ (PDE.matVecMul R x))) :=
    fun m => (measurable_matVecMul R.transpose).comp ((h₁.2 m).comp hRx)
  rw [Measure.map_map (measurable_restrictField hA hB _) hπ,
    Measure.map_map (measurable_restrictField h₁.1 h₁.2 _) hπ]
  convert h R hR using 2 <;> funext ω <;> simp [Function.comp, ha, hb]

end IsotropicDrift.UniverseTransfer

end
