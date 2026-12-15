/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Closure
public import PDEFoundation.Sobolev.ClassicalGradient
import PDEFoundation.Sobolev.Trace.Density.Approx

/-!
# Local smooth approximation for the annular Poincaré estimates

The local change of coordinates for the crescent and the separated-hole fill uses
the translate-and-mollify approximation of EllipticRegularityLean on sets whose closure stays inside
the Sobolev domain.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {U V : Set (Vec d)}

/-- The weak-gradient identity depends only on the values of both fields on the domain. -/
theorem hasWeakGradientOn_congr_eqOn (hU : MeasurableSet U)
    {u v : Vec d → ℝ} {G H : Vec d → Vec d}
    (hu : EqOn u v U) (hG : EqOn G H U) (h : HasWeakGradientOn U u G) :
    HasWeakGradientOn U v H := by
  intro i
  apply hasWeakPartialDerivOn_iff_forall_testFunction.mpr
  intro φ
  rw [← setIntegral_congr_fun hU
      (f := fun x => u x * φ.partialDeriv i x) (g := fun x => v x * φ.partialDeriv i x)
      (fun x hx => by simp only [hu hx]),
    ← setIntegral_congr_fun hU
      (f := fun x => G x i * φ x) (g := fun x => H x i * φ x)
      (fun x hx => by simp only [hG hx])]
  exact hasWeakPartialDerivOn_iff_forall_testFunction.mp (h i) φ

/-- Smooth approximation on a bounded closed read region, with convergence
of the values and of every gradient coordinate. -/
theorem exists_smooth_approximation_on_subset
    (hU : IsOpen U) (hV : MeasurableSet V) (hb : Bornology.IsBounded V)
    (hVU : closure V ⊆ U) {p : ℝ} (hp : 1 ≤ p)
    (u : W1pFunction U (ENNReal.ofReal p)) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - u.toFun) (ENNReal.ofReal p) (volumeOn V))
        atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => classicalGradient (φ n) x i - u.grad x i)
        (ENNReal.ofReal p) (volumeOn V)) atTop (𝓝 0) := by
  let W := U.indicator u.toFun
  let G := U.indicator u.grad
  have hW : MemLp W (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict hU.measurableSet).2 u.memLp
  have hG : ∀ i, MemLp (fun x => G x i) (ENNReal.ofReal p) volume := by
    intro i
    have he : (fun x => G x i) = U.indicator (fun x => u.grad x i) := by
      funext x
      by_cases hx : x ∈ U <;> simp [G, hx]
    rw [he]
    exact (memLp_indicator_iff_restrict hU.measurableSet).2 (u.gradMemLp i)
  have hw : HasWeakGradientOn U W G :=
    hasWeakGradientOn_congr_eqOn hU.measurableSet
      (fun _ hx => (indicator_of_mem hx _).symm)
      (fun _ hx => (indicator_of_mem hx _).symm) u.hasWeakGradient
  let ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.mpr (by positivity)
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hex (n : ℕ) := TraceLane.exists_smooth_approx_of_weak hV hb hp hU hW hG hw
    0 (τ₀ := 1) one_pos (by
      intro τ _ _ x hx
      simpa only [smul_zero, add_zero] using hVU hx) (hε n)
  choose φ hs he using hex
  have hu : W =ᵐ[volumeOn V] u.toFun := by
    filter_upwards [ae_restrict_mem hV] with x hx
    exact indicator_of_mem (hVU (subset_closure hx)) _
  have hg : G =ᵐ[volumeOn V] u.grad := by
    filter_upwards [ae_restrict_mem hV] with x hx
    exact indicator_of_mem (hVU (subset_closure hx)) _
  have hv (n : ℕ) : eLpNorm (φ n - u.toFun) (ENNReal.ofReal p) (volumeOn V) ≤ ε n := by
    rw [eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hu.symm)]
    exact le_trans (self_le_add_right _ _) (he n).le
  have hcoord (i : Fin d) (n : ℕ) :
      eLpNorm (fun x => classicalGradient (φ n) x i - u.grad x i)
        (ENNReal.ofReal p) (volumeOn V) ≤ ε n := by
    have hι : (fun x => classicalGradient (φ n) x i - u.grad x i) =ᵐ[volumeOn V]
        (fun x => classicalGradient (φ n) x i - G x i) := by
      filter_upwards [hg] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hι]
    refine (eLpNorm_mono_real ?_ (fun x => abs_apply_le_vecEuclideanNorm
      (classicalGradient (φ n) x - G x) i)).trans (le_trans (self_le_add_left _ _) (he n).le)
    exact ((TraceLane.continuous_classicalGradient_apply (hs n) i).aestronglyMeasurable).sub
      (hG i).aestronglyMeasurable.restrict
  exact ⟨φ, hs, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεt
    (fun _ => bot_le) hv, fun i =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεt
        (fun _ => bot_le) (hcoord i)⟩

end IsotropicDrift.Foundations.Poincare
