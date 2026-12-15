/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry

/-!
# The law of the environment is invariant under the inversion `x ↦ -x + 2 x_W` (Section 11)

The inversion `ω ↦ (ω^{-1})(· - 2 w)` of a realization, `-1` being a signed permutation matrix,
acts on the integrals `restrictField univ a b` that generate `F_m(ℝ^d)` by a measurable map of
the space of integrals; (A1) and (A4) say that the law of the integrals is invariant under the
two factors.
-/

public section

open MeasureTheory

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- The space of integrals of an environment over the bounded Borel sets of `ℝ^d`. -/
abbrev EnvSpace (d : ℕ) : Type :=
  BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)

/-- `{x | x - z ∈ E}`, the translate of `E` by `z`. -/
def trSet (z : Fin d → ℤ) (E : BoundedBorel (Set.univ : Set (PDE.Vec d))) :
    BoundedBorel (Set.univ : Set (PDE.Vec d)) :=
  ⟨(fun x => x - latticePoint z) ⁻¹' E.1, E.2.1.preimage (measurable_sub_const _), by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp E.2.2.1
    refine Metric.isBounded_iff.mpr ⟨C, fun x hx y hy => ?_⟩
    have h := hC hx hy
    rwa [dist_sub_right] at h, Set.subset_univ _⟩

/-- `{x | -x ∈ E}`, the reflection of `E`. -/
def negSet (E : BoundedBorel (Set.univ : Set (PDE.Vec d))) :
    BoundedBorel (Set.univ : Set (PDE.Vec d)) :=
  ⟨(fun x => -x) ⁻¹' E.1, E.2.1.preimage measurable_neg, by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp E.2.2.1
    refine Metric.isBounded_iff.mpr ⟨C, fun x hx y hy => ?_⟩
    have h := hC hx hy
    rwa [dist_neg_neg] at h, Set.subset_univ _⟩

/-- The action of the translation by `z` on the integrals. -/
def shiftZ (z : Fin d → ℤ) (s : EnvSpace d) : EnvSpace d := fun E => s (trSet z E)

/-- The action of the reflection `ω ↦ (-1)ᵗ ω(-·) (-1)` on the integrals. -/
def negZ (s : EnvSpace d) : EnvSpace d := fun E =>
  ((s (negSet E)).1, fun m => -(s (negSet E)).2 m)

theorem measurable_shiftZ (z : Fin d → ℤ) : Measurable (shiftZ (d := d) z) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_negZ : Measurable (negZ (d := d)) := by
  refine Measurable.of_eval fun E => Measurable.prodMk ?_ ?_
  · exact measurable_fst.comp (measurable_pi_apply _)
  · refine Measurable.of_eval fun m => ?_
    have h : Measurable fun c : EnvSpace d => (c (negSet E)).2 m :=
      (measurable_pi_apply m).comp (measurable_snd.comp (measurable_pi_apply (negSet E)))
    exact h.neg

/-- The integrals of a translated environment. -/
theorem restrictField_shift (z : Fin d → ℤ) (A : PDE.Vec d → PDE.Mat d)
    (B : ℕ → PDE.Vec d → PDE.Vec d) :
    restrictField Set.univ (shiftField z A) (fun m => shiftField z (B m)) =
      shiftZ z (restrictField Set.univ A B) := by
  funext E
  have hmp := measurePreserving_add_right (volume : Measure (PDE.Vec d)) (latticePoint z)
  have hemb := measurableEmbedding_addRight (latticePoint z : PDE.Vec d)
  have hE : E.1 = (fun x => x + latticePoint z) ⁻¹' (trSet z E).1 := by
    ext x; simp [trSet]
  have key : ∀ g : PDE.Vec d → ℝ,
      ∫ x in E.1, g (x + latticePoint z) = ∫ y in (trSet z E).1, g y := by
    intro g
    rw [hE]
    exact hmp.setIntegral_preimage_emb hemb g _
  refine Prod.ext ?_ ?_
  · ext i j
    exact key fun y => A y i j
  · funext m i
    exact key fun y => B m y i

/-- The integrals of the reflected environment. -/
theorem restrictField_neg (A : PDE.Vec d → PDE.Mat d) (B : ℕ → PDE.Vec d → PDE.Vec d) :
    restrictField Set.univ (fun x => (-1 : PDE.Mat d).transpose * A (PDE.matVecMul (-1) x) * (-1))
        (fun m x => PDE.matVecMul (-1 : PDE.Mat d).transpose (B m (PDE.matVecMul (-1) x))) =
      negZ (restrictField Set.univ A B) := by
  funext E
  have hmp := (Measure.measurePreserving_neg (volume : Measure (PDE.Vec d)))
  have hemb := (Homeomorph.neg (PDE.Vec d)).measurableEmbedding
  have hE : E.1 = (fun x => -x) ⁻¹' (negSet E).1 := by
    ext x; simp [negSet]
  have key : ∀ g : PDE.Vec d → ℝ,
      ∫ x in E.1, g (-x) = ∫ y in (negSet E).1, g y := by
    intro g
    rw [hE]
    exact hmp.setIntegral_preimage_emb hemb g _
  have hmv : ∀ x : PDE.Vec d, PDE.matVecMul (-1 : PDE.Mat d) x = -x := by
    intro x
    funext i
    simp [PDE.matVecMul, Matrix.one_apply]
  have hM : ∀ M : PDE.Mat d, (-1 : PDE.Mat d).transpose * M * (-1) = M := by
    intro M
    simp
  refine Prod.ext ?_ ?_
  · ext i j
    change ∫ x in E.1, ((-1 : PDE.Mat d).transpose * A (PDE.matVecMul (-1) x) * (-1)) i j =
      ∫ x in (negSet E).1, A x i j
    simp only [hmv, hM]
    exact key fun y => A y i j
  · funext m i
    change ∫ x in E.1, (PDE.matVecMul (-1 : PDE.Mat d).transpose (B m (PDE.matVecMul (-1) x))) i =
      -∫ x in (negSet E).1, B m x i
    have h2 : ∀ y : PDE.Vec d, PDE.matVecMul (-1 : PDE.Mat d).transpose y = -y := by
      intro y
      funext i
      simp [PDE.matVecMul, Matrix.one_apply]
    simp only [hmv, h2, Pi.neg_apply]
    rw [integral_neg]
    exact congrArg Neg.neg (key fun y => B m y i)

theorem isSignedPermutationMatrix_neg_one :
    Homogenization.IsSignedPermutationMatrix (-1 : PDE.Mat d) := by
  refine ⟨Equiv.refl _, fun _ => -1, fun _ => Or.inr rfl, fun i j => ?_⟩
  by_cases h : i = j <;> simp [h]

/-- **Invariance of the law of the integrals under the inversion** (Section 11, from (A1) and
(A4)): the integrals of `ω ↦ (ω^{-1})(· + z)` have the law of those of `ω`. -/
theorem map_env_reflect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (henv : IsRandomEnvironment a bs) (hstat : Stationarity P a bs)
    (hsym : SignedPermutationSymmetry P a bs) (z : Fin d → ℤ) :
    (P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω))).map
        (fun s => shiftZ z (negZ s)) =
      P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω)) := by
  have hE := Foundations.measurable_restrictField henv (Set.univ : Set (PDE.Vec d))
  have h1 : (P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω))).map negZ =
      P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω)) := by
    rw [Measure.map_map measurable_negZ hE]
    rw [← hsym (-1) isSignedPermutationMatrix_neg_one]
    congr 1
    funext ω
    exact (restrictField_neg (a ω) (fun m => bs m ω)).symm
  have h2 : (P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω))).map (shiftZ z) =
      P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω)) := by
    rw [Measure.map_map (measurable_shiftZ z) hE]
    rw [← hstat z]
    congr 1
    funext ω
    exact (restrictField_shift z (a ω) (fun m => bs m ω)).symm
  have h3 : (fun s : EnvSpace d => shiftZ z (negZ s)) = shiftZ z ∘ negZ := rfl
  rw [h3, ← Measure.map_map (measurable_shiftZ z) measurable_negZ, h1, h2]

end IsotropicDrift.UpdateD

end
