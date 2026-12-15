/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ProbIndep.Generic
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment

/-!
# Instances of the independence lemmas for `fieldSigma`

Monotonicity of `F_m(U) = fieldSigma a bs m U` in `U` and in `m`, the inclusion
`F_m(U) ≤ ambient σ-algebra` under `IsRandomEnvironment`, and mutual independence of
`F_m(U i)` for open sets pairwise at `ℓ^∞` distance `≥ r > 3^m` from (A3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace IsotropicDrift.Foundations

open IsotropicDrift

variable {d : ℕ} {Ω : Type*}

/-- `F_m(U) ≤ F_m(V)` for `U ⊆ V`. -/
theorem fieldSigma_mono_set (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (m : ℕ) {U V : Set (PDE.Vec d)} (h : U ⊆ V) :
    fieldSigma a bs m U ≤ fieldSigma a bs m V := by
  let ι : BoundedBorel U → BoundedBorel V := fun E => ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.trans h⟩
  have hmeas : Measurable fun (g : BoundedBorel V → PDE.Mat d × (Fin (m + 1) → PDE.Vec d)) =>
      g ∘ ι := Measurable.of_eval fun E => measurable_pi_apply _
  have h : fieldSigma a bs m U = MeasurableSpace.comap
      (fun ω (E : BoundedBorel V) =>
        ((restrictField V (a ω) (fun k => bs k ω) E).1,
          fun k : Fin (m + 1) => (restrictField V (a ω) (fun k => bs k ω) E).2 k))
      (MeasurableSpace.comap (fun g => g ∘ ι) inferInstance) := by
    rw [MeasurableSpace.comap_comp]; rfl
  rw [h]
  exact MeasurableSpace.comap_mono hmeas.comap_le

/-- `F_m(U) ≤ F_{m'}(U)` for `m ≤ m'`. -/
theorem fieldSigma_mono_scale (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) {m m' : ℕ} (hm : m ≤ m') (U : Set (PDE.Vec d)) :
    fieldSigma a bs m U ≤ fieldSigma a bs m' U := by
  let π : (BoundedBorel U → PDE.Mat d × (Fin (m' + 1) → PDE.Vec d)) →
      (BoundedBorel U → PDE.Mat d × (Fin (m + 1) → PDE.Vec d)) :=
    fun g E => ((g E).1, fun k => (g E).2 (Fin.castLE (by omega) k))
  have hmeas : Measurable π := by
    refine Measurable.of_eval fun E => ?_
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_fst.comp (measurable_pi_apply E))
    · exact Measurable.of_eval fun k =>
        (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply E))
  have h : fieldSigma a bs m U = MeasurableSpace.comap
      (fun ω (E : BoundedBorel U) =>
        ((restrictField U (a ω) (fun k => bs k ω) E).1,
          fun k : Fin (m' + 1) => (restrictField U (a ω) (fun k => bs k ω) E).2 k))
      (MeasurableSpace.comap π inferInstance) := by
    rw [MeasurableSpace.comap_comp]; rfl
  rw [h]
  exact MeasurableSpace.comap_mono hmeas.comap_le

/-- Under `IsRandomEnvironment`, `F_m(U)` is contained in the ambient `σ`-algebra. -/
theorem fieldSigma_le [MeasurableSpace Ω] {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} (h : IsRandomEnvironment a bs) (m : ℕ)
    (U : Set (PDE.Vec d)) : fieldSigma a bs m U ≤ ‹MeasurableSpace Ω› := by
  obtain ⟨ha, hb⟩ := h
  refine Measurable.comap_le ?_
  refine Measurable.of_eval fun E => Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [restrictField, Matrix.of_apply]
    refine (StronglyMeasurable.integral_prod_right (ν := volume.restrict E.1) ?_).measurable
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp ha)).stronglyMeasurable
  · refine Measurable.of_eval fun k => Measurable.of_eval fun i => ?_
    simp only [restrictField]
    refine (StronglyMeasurable.integral_prod_right (ν := volume.restrict E.1) ?_).measurable
    exact ((measurable_pi_apply i).comp (hb k)).stronglyMeasurable

/-- Mutual independence of `F_m(U i)` for open sets `U i` that are pairwise at `ℓ^∞` distance
`≥ r > 3^m` (from (A3)). The index type may be infinite. -/
theorem iIndep_fieldSigma {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {lam η α : ℝ}
    (hscale : ScaleDecomposition P lam η α a bs) (m : ℕ) {r : ℝ} (hr : (3 : ℝ) ^ m < r)
    (U : ι → Set (PDE.Vec d)) (hopen : ∀ i, IsOpen (U i))
    (hsep : Pairwise fun i j => ∀ x ∈ U i, ∀ y ∈ U j, r ≤ dist x y) :
    iIndep (fun i => fieldSigma a bs m (U i)) P := by
  refine iIndep_of_pairwise_sep P (fieldSigma a bs m)
    (fun U V => IsOpen U ∧ IsOpen V ∧ ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y)
    (fun _ _ h => fieldSigma_mono_set a bs m h)
    (fun U V h => (hscale m).1 U V h.1 h.2.1 ⟨r, hr, h.2.2⟩) ?_ U
    (fun i j hij => ⟨hopen i, hopen j, hsep hij⟩)
  intro W V s hs h
  refine ⟨(h _ hs.choose_spec).1, isOpen_biUnion fun i hi => (h i hi).2.1, ?_⟩
  intro x hx y hy
  simp only [Set.mem_iUnion] at hy
  obtain ⟨i, hi, hyi⟩ := hy
  exact (h i hi).2.2 x hx y hyi

/-- Random variables measurable with respect to `F_m(U i)` for such a family are mutually
independent. -/
theorem iIndepFun_fieldSigma {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {lam η α : ℝ}
    (hscale : ScaleDecomposition P lam η α a bs) (m : ℕ) {r : ℝ} (hr : (3 : ℝ) ^ m < r)
    (U : ι → Set (PDE.Vec d)) (hopen : ∀ i, IsOpen (U i))
    (hsep : Pairwise fun i j => ∀ x ∈ U i, ∀ y ∈ U j, r ≤ dist x y)
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Y : ∀ i, Ω → β i}
    (hY : ∀ i, Measurable[fieldSigma a bs m (U i)] (Y i)) : iIndepFun Y P := by
  rw [iIndepFun_iff_iIndep, iIndep_iff]
  intro s f hf
  exact (iIndep_iff _ P).1 (iIndep_fieldSigma hscale m hr U hopen hsep) s
    (fun i hi => (hY i).comap_le (f i) (hf i hi))

/-- Expectation of a product of real random variables, each measurable with respect to
`F_m(U i)`, for a finite family of open sets pairwise at distance `≥ r > 3^m`. -/
theorem integral_prod_fieldSigma {ι : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {lam η α : ℝ}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs) (m : ℕ)
    {r : ℝ} (hr : (3 : ℝ) ^ m < r)
    (U : ι → Set (PDE.Vec d)) (hopen : ∀ i, IsOpen (U i))
    (hsep : Pairwise fun i j => ∀ x ∈ U i, ∀ y ∈ U j, r ≤ dist x y)
    {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable[fieldSigma a bs m (U i)] (Y i)) :
    ∫ ω, ∏ i, Y i ω ∂P = ∏ i, ∫ ω, Y i ω ∂P :=
  (iIndepFun_fieldSigma hscale m hr U hopen hsep hY).integral_fun_prod_eq_prod_integral
    fun i => ((hY i).mono (fieldSigma_le henv m _) le_rfl).aestronglyMeasurable

end IsotropicDrift.Foundations

end
