/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.Generation
public import PDEFoundation.Measure.BallVolume
import Mathlib.Algebra.BigOperators.Module

/-!
# Linearity of the generation composition

The representative relations of the local updates pass through the
finite sums and through the increasing generation composition.
-/

public section

open Set Filter MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {E : Type*} [AddCommGroup E] {μ : Measure (Vec d)}

private theorem fillGeneration_ae_congr (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E)
    {u v : Vec d → E} (huv : u =ᵐ[μ] v) {j : ℕ}
    (hstep : ∀ β ∈ I.filter (fun β => β.generation = j), step β u =ᵐ[μ] step β v) :
    fillGeneration I step j u =ᵐ[μ] fillGeneration I step j v := by
  filter_upwards [huv, (I.filter fun β => β.generation = j).eventually_all.mpr hstep] with x hx hl
  simp only [fillGeneration, hx]
  congr 1
  exact Finset.sum_congr rfl fun β hβ => congrArg (fun e => e - v x) (hl β hβ)

/-- The composed update respects almost-everywhere equivalence. -/
theorem fillThrough_ae_congr (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (Good : (Vec d → E) → Prop)
    (hGood : ∀ j w, Good w → Good (fillThrough I step j w))
    (hstep : ∀ β ∈ I, ∀ {u v}, Good u → Good v → u =ᵐ[μ] v → step β u =ᵐ[μ] step β v)
    {u v : Vec d → E} (hu : Good u) (hv : Good v) (huv : u =ᵐ[μ] v) (j : ℕ) :
    fillThrough I step j u =ᵐ[μ] fillThrough I step j v := by
  induction j with
  | zero => exact huv
  | succ j ih =>
    simp only [fillThrough]
    exact fillGeneration_ae_congr I step ih fun β hβ =>
      hstep β (Finset.mem_filter.mp hβ).1 (hGood j u hu) (hGood j v hv) ih

variable [Module ℝ E]

private theorem fillGeneration_ae_linear (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E)
    (u v : Vec d → E) (c : ℝ) (j : ℕ)
    (hstep : ∀ β ∈ I.filter (fun β => β.generation = j), step β (u + c • v) =ᵐ[μ] step β u + c • step β v) :
    fillGeneration I step j (u + c • v) =ᵐ[μ] fillGeneration I step j u + c • fillGeneration I step j v := by
  let J := I.filter fun β => β.generation = j
  filter_upwards [J.eventually_all.mpr hstep] with x hx
  have he : (∑ β ∈ J, (step β (u + c • v) x - (u + c • v) x)) =
      ∑ β ∈ J, ((step β u x - u x) + c • (step β v x - v x)) := by
    apply Finset.sum_congr rfl
    intro β hβ
    rw [hx β hβ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
    abel
  simp only [fillGeneration, ← show I.filter (fun β => β.generation = j) = J from rfl,
    Pi.add_apply, Pi.smul_apply] at he ⊢
  rw [he, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
  abel

/-- The increasing-generation composition is linear on its invariant input domain. -/
theorem fillThrough_ae_linear (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (Good : (Vec d → E) → Prop)
    (hGood : ∀ j w, Good w → Good (fillThrough I step j w))
    (hAdd : ∀ u v (c : ℝ), Good u → Good v → Good (u + c • v))
    (hcongr : ∀ β ∈ I, ∀ {u v}, Good u → Good v → u =ᵐ[μ] v → step β u =ᵐ[μ] step β v)
    (hlinear : ∀ β ∈ I, ∀ {u v}, Good u → Good v → ∀ c : ℝ,
      step β (u + c • v) =ᵐ[μ] step β u + c • step β v)
    {u v : Vec d → E} (hu : Good u) (hv : Good v) (c : ℝ) (j : ℕ) :
    fillThrough I step j (u + c • v) =ᵐ[μ] fillThrough I step j u + c • fillThrough I step j v := by
  induction j with
  | zero => exact EventuallyEq.rfl
  | succ j ih =>
    simp only [fillThrough]
    let U := fillThrough I step j u
    let V := fillThrough I step j v
    have hU : Good U := hGood j u hu
    have hV : Good V := hGood j v hv
    refine (fillGeneration_ae_congr I step ih ?_).trans
      (fillGeneration_ae_linear I step U V c j ?_)
    · intro β hβ
      exact hcongr β (Finset.mem_filter.mp hβ).1 (hGood j _ (hAdd u v c hu hv)) (hAdd U V c hU hV) ih
    · intro β hβ
      exact hlinear β (Finset.mem_filter.mp hβ).1 hU hV c

end IsotropicDrift.Construction

end
