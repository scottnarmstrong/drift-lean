/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Proofs.UniverseTransfer.Hypotheses
public import IsotropicDrift.Proofs.UniverseTransfer.DriftUnique
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import IsotropicDrift.Frozen.Defs.FieldSigma
public import IsotropicDrift.Frozen.Defs.Increment
public import IsotropicDrift.Frozen.Defs.IsBigOGammaOne
public import IsotropicDrift.Frozen.Defs.Cube

/-!
# Ellipticity, drift limit and scale decomposition on `Ω₁`

Same setting as `Hypotheses`: `Z = π ⁻¹' Z'` is a measurable `P`-null set off which the
almost-sure hypotheses hold pointwise, and `π` is surjective.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace IsotropicDrift.UniverseTransfer

variable {d : ℕ} {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {π : Ω → Ω₁}
  {P : Measure Ω} {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
  {a₁ : Ω₁ → PDE.Vec d → PDE.Mat d} {bs₁ : ℕ → Ω₁ → PDE.Vec d → PDE.Vec d}

/-- Ellipticity transfers to `Ω₁`, from the pointwise statement off `Z`. -/
theorem ellipticity_map (hπ : Measurable π) (hsurj : Function.Surjective π)
    (ha : ∀ ω, a₁ (π ω) = a ω) {Z : Set Ω} {Z' : Set Ω₁} (hZ : Z = π ⁻¹' Z')
    (hZ' : MeasurableSet Z') (hP : P Z = 0) {lam Lam : ℝ}
    (hgood : ∀ ω, ω ∉ Z → ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ ξ : PDE.Vec d,
      lam * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a ω x) ξ) ∧
        Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a ω x)⁻¹ ξ)) :
    Ellipticity (P.map π) lam Lam a₁ :=
  ae_map_of_forall hπ hsurj hZ hZ' hP fun ω hω => by simpa only [ha] using hgood ω hω

/-- The representative of the drift on `Ω₁`: the drift at a chosen preimage. -/
noncomputable def driftOn (hsurj : Function.Surjective π) (b : Ω → PDE.Vec d → PDE.Vec d)
    (ω₁ : Ω₁) : PDE.Vec d → PDE.Vec d :=
  b (Function.surjInv hsurj ω₁)

omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
private theorem surjInv_not_mem (hsurj : Function.Surjective π) {Z : Set Ω} {Z' : Set Ω₁}
    (hZ : Z = π ⁻¹' Z') {ω : Ω} (hω : ω ∉ Z) : Function.surjInv hsurj (π ω) ∉ Z := by
  rw [hZ] at hω ⊢
  simpa only [Set.mem_preimage, Function.surjInv_eq hsurj] using hω

/-- The drift limit transfers to `Ω₁`, with the drift read at a chosen preimage. -/
theorem driftLimit_map (hπ : Measurable π) (hsurj : Function.Surjective π)
    (hb : ∀ m ω, bs₁ m (π ω) = bs m ω) {Z : Set Ω} {Z' : Set Ω₁} (hZ : Z = π ⁻¹' Z')
    (hZ' : MeasurableSet Z') (hP : P Z = 0) {b : Ω → PDE.Vec d → PDE.Vec d}
    (hgood : ∀ ω, ω ∉ Z → AEStronglyMeasurable (b ω) volume ∧ ∀ R : ℝ,
      Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (bs m ω x - b ω x)) (2 * d : ℕ)
        (volume.restrict (cube 0 R))) atTop (𝓝 0)) :
    IsDriftLimit (P.map π) bs₁ (driftOn hsurj b) := by
  refine ae_map_of_forall hπ hsurj hZ hZ' hP fun ω hω => ?_
  have h1 := hgood _ (surjInv_not_mem hsurj hZ hω)
  have h2 : π (Function.surjInv hsurj (π ω)) = π ω := Function.surjInv_eq hsurj _
  simp only [driftOn, ← hb, h2] at h1 ⊢
  exact h1

omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- For `ω ∉ Z` the drift at `ω` agrees almost everywhere with the drift read on `Ω₁`. -/
theorem driftLimit_ae_eq (hd : 1 ≤ d) (hsurj : Function.Surjective π)
    (hb : ∀ m ω, bs₁ m (π ω) = bs m ω) {Z : Set Ω} {Z' : Set Ω₁} (hZ : Z = π ⁻¹' Z')
    {b : Ω → PDE.Vec d → PDE.Vec d}
    (hgood : ∀ ω, ω ∉ Z → AEStronglyMeasurable (b ω) volume ∧ ∀ R : ℝ,
      Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (bs m ω x - b ω x)) (2 * d : ℕ)
        (volume.restrict (cube 0 R))) atTop (𝓝 0)) {ω : Ω} (hω : ω ∉ Z) :
    b ω =ᵐ[volume] driftOn hsurj b (π ω) := by
  have h1 := hgood ω hω
  have h2 := hgood _ (surjInv_not_mem hsurj hZ hω)
  have h3 : π (Function.surjInv hsurj (π ω)) = π ω := Function.surjInv_eq hsurj _
  refine ae_eq_of_drift_limits hd (fun m => bs m ω) h1.1 h2.1 h1.2 ?_
  intro R
  have := h2.2 R
  simp only [← hb, h3] at this ⊢
  exact this


/-- The `Γ₁` bound transfers along a measurable `π` when the observable is measurable on `Ω₁`. -/
theorem isBigOGammaOne_map (hπ : Measurable π) {X₁ : Ω₁ → ℝ≥0∞} (hX₁ : Measurable X₁)
    {X : Ω → ℝ≥0∞} (hX : ∀ ω, X ω = X₁ (π ω)) {A : ℝ} (h : IsBigOGammaOne P X A) :
    IsBigOGammaOne (P.map π) X₁ A := by
  intro t ht
  rw [Measure.map_apply hπ (measurableSet_lt measurable_const hX₁)]
  convert h t ht using 2
  ext ω
  simp [hX]

omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- The `σ`-algebra `F_m(U)` pulls back: `F_m(U)` on `Ω` is the comap of `F_m(U)` on `Ω₁`. -/
theorem fieldSigma_eq_comap (ha : ∀ ω, a₁ (π ω) = a ω) (hb : ∀ m ω, bs₁ m (π ω) = bs m ω)
    (m : ℕ) (U : Set (PDE.Vec d)) :
    fieldSigma a bs m U = MeasurableSpace.comap π (fieldSigma a₁ bs₁ m U) := by
  unfold fieldSigma
  rw [MeasurableSpace.comap_comp]
  congr 1
  funext ω E
  simp [Function.comp, ha, hb]

/-- `F_m(U)` on `Ω₁` consists of measurable sets, when the fields are jointly measurable. -/
theorem fieldSigma_le (h₁ : IsRandomEnvironment a₁ bs₁) (m : ℕ) (U : Set (PDE.Vec d)) :
    fieldSigma a₁ bs₁ m U ≤ ‹MeasurableSpace Ω₁› := by
  unfold fieldSigma
  refine Measurable.comap_le ?_
  have hR := measurable_restrictField h₁.1 h₁.2 U
  refine measurable_pi_iff.2 fun E => ?_
  have hE := (measurable_pi_apply E).comp hR
  exact (measurable_fst.comp hE).prodMk
    (measurable_pi_iff.2 fun k => (measurable_pi_apply (k : ℕ)).comp (measurable_snd.comp hE))


omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
private theorem increment_comp (hb : ∀ m ω, bs₁ m (π ω) = bs m ω) (m : ℕ) (ω : Ω) :
    increment bs m ω = increment bs₁ m (π ω) := by
  cases m <;> simp [increment, hb]

private theorem measurable_increment (h₁ : IsRandomEnvironment a₁ bs₁) (m : ℕ) :
    Measurable (Function.uncurry (increment bs₁ m)) := by
  cases m with
  | zero => exact h₁.2 0
  | succ k => exact (h₁.2 (k + 1)).sub (h₁.2 k)

/-- The scale decomposition (A3) transfers to `Ω₁`. -/
theorem scaleDecomposition_map (hd : 1 ≤ d) (hπ : Measurable π)
    (ha : ∀ ω, a₁ (π ω) = a ω) (hb : ∀ m ω, bs₁ m (π ω) = bs m ω)
    (h₁ : IsRandomEnvironment a₁ bs₁) {lam η α : ℝ} (h : ScaleDecomposition P lam η α a bs) :
    ScaleDecomposition (P.map π) lam η α a₁ bs₁ := by
  intro m
  obtain ⟨hind, hbig⟩ := h m
  refine ⟨fun U V hU hV hsep => ?_, fun z => ?_⟩
  · have h0 := hind U V hU hV hsep
    rw [Indep_iff] at h0 ⊢
    intro s t hs ht
    have hs' : MeasurableSet s := fieldSigma_le h₁ m U s hs
    have ht' : MeasurableSet t := fieldSigma_le h₁ m V t ht
    rw [Measure.map_apply hπ (hs'.inter ht'), Measure.map_apply hπ hs',
      Measure.map_apply hπ ht', Set.preimage_inter]
    refine h0 _ _ ?_ ?_
    · rw [fieldSigma_eq_comap ha hb]
      exact ⟨s, hs, rfl⟩
    · rw [fieldSigma_eq_comap ha hb]
      exact ⟨t, ht, rfl⟩
  · have hp0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
      have : (2 * d : ℕ) ≠ 0 := by omega
      exact_mod_cast this
    refine isBigOGammaOne_map hπ (X₁ := fun ω₁ => avgLpNorm (2 * d : ℕ)
      (cube (latticePoint z) ((3 : ℝ) ^ m))
      (fun x => PDE.vecEuclideanNorm (increment bs₁ m ω₁ x))) ?_ ?_ (hbig z)
    · exact measurable_avgLpNorm_param hp0 (ENNReal.natCast_ne_top _) _
        (F := fun q => PDE.vecEuclideanNorm (increment bs₁ m q.1 q.2))
        (measurable_vecEuclideanNorm.comp (measurable_increment h₁ m))
    · intro ω
      simp only [increment_comp hb]

end IsotropicDrift.UniverseTransfer

end
