/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.Generation
public import IsotropicDrift.Proofs.Fill.ScalarStep
public import IsotropicDrift.Proofs.Fill.ScalarComposition
public import IsotropicDrift.Proofs.Fill.BorelSetup
public import PDEFoundation.Sobolev.Mean
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Borel dependence of the composition over generations

The composition of the fill steps over a finite listed family of labels is jointly measurable in
the parameter and the point when each step is (Section 8). The scalar composition is also
unchanged almost everywhere by an almost-everywhere change of the input on a set containing the
sampling annuli.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A sum over the labels of one generation, written over a listing of the labels. -/
theorem fill_sum_listed {M : Type*} [AddCommMonoid M] {N : ℕ} (b : Fin N → Label d)
    (hb : Function.Injective b) (I : Finset (Label d)) (hI : (↑I : Set (Label d)) = range b)
    (j : ℕ) (f : Label d → M) :
    ∑ γ ∈ I.filter (fun γ => γ.generation = j), f γ =
      ∑ i, if (b i).generation = j then f (b i) else 0 := by
  classical
  have he : I = Finset.univ.image b := by
    apply Finset.coe_injective
    rw [hI, Finset.coe_image, Finset.coe_univ, image_univ]
  rw [Finset.sum_filter, he, Finset.sum_image hb.injOn]

/-- The composition over the generations of jointly measurable steps is jointly measurable. -/
theorem measurable_fillThrough_listed {X E : Type*} [MeasurableSpace X] [AddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {N : ℕ} {β : Fin N → X → Label d} (hβ : ∀ i, Measurable (β i))
    (hinj : ∀ x, Function.Injective (fun i => β i x))
    (I : X → Finset (Label d)) (hI : ∀ x, (↑(I x) : Set (Label d)) = range fun i => β i x)
    (step : X → Label d → (Vec d → E) → Vec d → E)
    (hstep : ∀ i (Z : X × Vec d → E), Measurable Z →
      Measurable (fun p : X × Vec d => step p.1 (β i p.1) (fun y => Z (p.1, y)) p.2))
    (Z : X × Vec d → E) (hZ : Measurable Z) (j : ℕ) :
    Measurable (fun p : X × Vec d =>
      fillThrough (I p.1) (step p.1) j (fun y => Z (p.1, y)) p.2) := by
  induction j with
  | zero => exact hZ
  | succ j ih =>
    have he : (fun p : X × Vec d =>
          fillThrough (I p.1) (step p.1) (j + 1) (fun y => Z (p.1, y)) p.2) =
        fun p => fillThrough (I p.1) (step p.1) j (fun y => Z (p.1, y)) p.2 +
          ∑ i, if (β i p.1).generation = j then
            step p.1 (β i p.1) (fillThrough (I p.1) (step p.1) j (fun y => Z (p.1, y))) p.2 -
              fillThrough (I p.1) (step p.1) j (fun y => Z (p.1, y)) p.2 else 0 := by
      funext p
      exact congrArg (fun s => fillThrough (I p.1) (step p.1) j (fun y => Z (p.1, y)) p.2 + s)
        (fill_sum_listed (fun i => β i p.1) (hinj p.1) (I p.1) (hI p.1) j (fun γ =>
          step p.1 γ (fillThrough (I p.1) (step p.1) j (fun y => Z (p.1, y))) p.2 -
            fillThrough (I p.1) (step p.1) j (fun y => Z (p.1, y)) p.2))
    rw [he]
    refine ih.add (Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const)
    · exact (measurable_label_generation.comp ((hβ i).comp measurable_fst))
        (measurableSet_singleton j)
    · exact (hstep i _ ih).sub ih

/-- Averages over a measurably moving set are measurable. -/
theorem measurable_integralAverage_moving {X : Type*} [MeasurableSpace X] (A : X → Set (Vec d))
    (hA : MeasurableSet {p : X × Vec d | p.2 ∈ A p.1})
    {Z : X × Vec d → ℝ} (hZ : Measurable Z) :
    Measurable (fun x => integralAverage (A x) (fun y => Z (x, y))) := by
  have hsec (x : X) : MeasurableSet (A x) :=
    (measurable_prodMk_left (x := x)) hA
  have hvol : Measurable (fun x => volume (A x)) :=
    measurable_measure_prodMk_left (ν := (volume : Measure (Vec d))) hA
  have hint : Measurable (fun x => ∫ y in A x, Z (x, y)) := by
    have he : (fun x => ∫ y in A x, Z (x, y)) =
        fun x => ∫ y, {p : X × Vec d | p.2 ∈ A p.1}.indicator Z (x, y) := by
      funext x
      rw [← integral_indicator (hsec x)]
      rfl
    rw [he]
    exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))
      (hZ.indicator hA).stronglyMeasurable).measurable
  exact hvol.ennreal_toReal.inv.mul hint

/-- The scalar composition does not see an almost-everywhere change of the input on a set on
which the replacement values are insensitive to such a change. -/
theorem fillScalarThrough_ae_congr_on {U : Set (Vec d)} (I : Finset (Label d))
    (ξ : Label d → Vec d → ℝ) (mean : Label d → (Vec d → ℝ) → ℝ)
    (hmean : ∀ β ∈ I, ∀ u v : Vec d → ℝ, u =ᵐ[volume.restrict U] v → mean β u = mean β v)
    {w w' : Vec d → ℝ} (h : w =ᵐ[volume.restrict U] w') (j : ℕ) :
    fillScalarThrough I ξ mean j w =ᵐ[volume.restrict U] fillScalarThrough I ξ mean j w' := by
  unfold fillScalarThrough
  induction j with
  | zero => exact h
  | succ j ih =>
    have hstep : ∀ᵐ x ∂volume.restrict U,
        ∀ β ∈ I.filter (fun β => β.generation = j),
          fillScalarStep (ξ β) (mean β (fillThrough I (fun β z =>
              fillScalarStep (ξ β) (mean β z) z) j w))
              (fillThrough I (fun β z => fillScalarStep (ξ β) (mean β z) z) j w) x =
            fillScalarStep (ξ β) (mean β (fillThrough I (fun β z =>
              fillScalarStep (ξ β) (mean β z) z) j w'))
              (fillThrough I (fun β z => fillScalarStep (ξ β) (mean β z) z) j w') x := by
      refine (Finset.eventually_all _).mpr fun β hβ => ?_
      have hm := hmean β (Finset.mem_filter.mp hβ).1 _ _ ih
      filter_upwards [ih] with x hx
      simp only [fillScalarStep, hm, hx]
    filter_upwards [ih, hstep] with x hx hs
    change _ + _ = _ + _
    rw [hx]
    refine congrArg (fun s => _ + s) (Finset.sum_congr rfl fun β hβ => ?_)
    exact congrArg (fun t => t - fillThrough I (fun β z =>
      fillScalarStep (ξ β) (mean β z) z) j w' x) (hs β hβ)

/-- The annular average is insensitive to almost-everywhere changes on a set containing the
annulus. -/
theorem integralAverage_congr_of_subset {A U : Set (Vec d)} (hAU : A ⊆ U)
    {u v : Vec d → ℝ} (h : u =ᵐ[volume.restrict U] v) :
    integralAverage A u = integralAverage A v := by
  unfold integralAverage
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hAU h)]

end IsotropicDrift.Construction

end
