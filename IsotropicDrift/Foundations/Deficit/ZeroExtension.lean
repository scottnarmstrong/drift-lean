/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Linearity
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Gluing the zero-load parts of the child minimizers

The paper, Section 10.
On each child the corrections to the load are extended by zero, and their finite sum
is a zero-trace potential gradient and a zero-normal-trace flux on the parent.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Foundations

variable {d : ℕ} {W : Set (PDE.Vec d)} {ι : Type*} {Q : ι → Set (PDE.Vec d)}

private theorem exists_glued_h10_finset (hW : IsOpen W) (hQ : ∀ i, IsOpen (Q i))
    (hsub : ∀ i, Q i ⊆ W) (φ : ∀ i, PDE.H10Function (Q i)) (s : Finset ι) :
    ∃ Φ : PDE.H10Function W, Φ.grad = fun x => ∑ i ∈ s, (Q i).indicator (φ i).grad x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Φ, hΦ⟩ := exists_h10_zero hW
    exact ⟨Φ, by simpa using hΦ⟩
  | insert i s hi ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    obtain ⟨Ψ, hΨ⟩ := exists_h10_add ((φ i).zeroExtend hW (hQ i) (hsub i)) Φ
    refine ⟨Ψ, ?_⟩
    rw [hΨ, PDE.H10Function.zeroExtend_grad, hΦ]
    funext x
    rw [Finset.sum_insert hi]

/-- The sum of the zero-extended child gradients is a zero-trace gradient on the parent. -/
theorem exists_glued_h10 [Fintype ι] (hW : IsOpen W) (hQ : ∀ i, IsOpen (Q i))
    (hsub : ∀ i, Q i ⊆ W) (φ : ∀ i, PDE.H10Function (Q i)) :
    ∃ Φ : PDE.H10Function W, Φ.grad = fun x => ∑ i, (Q i).indicator (φ i).grad x :=
  exists_glued_h10_finset hW hQ hsub φ Finset.univ

private theorem isSolenoidalZero_indicator {V : Set (PDE.Vec d)} (hVo : IsOpen V)
    (hVW : V ⊆ W) {g : PDE.Vec d → PDE.Vec d} (hg : IsSolenoidalZero V g) :
    IsSolenoidalZero W (V.indicator g) := by
  have hres : (volume.restrict W).restrict V = volume.restrict V :=
    Measure.restrict_restrict_of_subset hVW
  refine ⟨fun i => ?_, fun ψ => ?_⟩
  · have he : (fun x => (V.indicator g x) i) = V.indicator (fun x => g x i) := by
      funext x
      by_cases hx : x ∈ V <;> simp [hx]
    rw [he, memLp_indicator_iff_restrict hVo.measurableSet, hres]
    exact hg.1 i
  · have he : (fun x => PDE.vecDot (V.indicator g x) (ψ.grad x)) =
        V.indicator (fun x => PDE.vecDot (g x) (ψ.grad x)) := by
      funext x
      by_cases hx : x ∈ V <;> simp [hx, PDE.vecDot]
    rw [he, integral_indicator hVo.measurableSet, hres]
    exact hg.2 (ψ.restrict hVo hVW)

private theorem isSolenoidalZero_finsetSum (g : ι → PDE.Vec d → PDE.Vec d)
    (hg : ∀ i, IsSolenoidalZero W (g i)) (s : Finset ι) :
    IsSolenoidalZero W (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => by simp, fun _ => by simp [PDE.vecDot]⟩
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi, one_smul] using (hg i).add_smul ih 1

/-- Zero-extended child fluxes sum to a solenoidal field with zero normal trace. -/
theorem isSolenoidalZero_glued [Fintype ι] (hQ : ∀ i, IsOpen (Q i))
    (hsub : ∀ i, Q i ⊆ W) (g : ι → PDE.Vec d → PDE.Vec d)
    (hg : ∀ i, IsSolenoidalZero (Q i) (g i)) :
    IsSolenoidalZero W (fun x => ∑ i, (Q i).indicator (g i) x) :=
  isSolenoidalZero_finsetSum _ (fun i => isSolenoidalZero_indicator (hQ i) (hsub i) (hg i))
    Finset.univ

theorem glued_apply_of_mem [Fintype ι] {β : Type*} [AddCommMonoid β]
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (f : ι → PDE.Vec d → β) {i : ι}
    {x : PDE.Vec d} (hx : x ∈ Q i) : ∑ j, (Q j).indicator (f j) x = f i x := by
  classical
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.1 (hdisj hji) hj hx) _
  · simp

/-- Integrating over a tiling is summing the integrals over its open children. -/
theorem integral_tiling [Fintype ι] (hQ : ∀ i, IsOpen (Q i)) (hsub : ∀ i, Q i ⊆ W)
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hfull : volume (W \ ⋃ i, Q i) = 0)
    {f : PDE.Vec d → ℝ} (hf : IntegrableOn f W) :
    (∫ x in W, f x) = ∑ i, ∫ x in Q i, f x := by
  have hae : (⋃ i, Q i : Set (PDE.Vec d)) =ᵐ[volume] W :=
    ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 (Set.iUnion_subset hsub), measure_empty], hfull⟩
  rw [← setIntegral_congr_set hae]
  exact integral_iUnion_fintype (fun i => (hQ i).measurableSet) hdisj
    (fun i => hf.mono_set (hsub i))

end IsotropicDrift.Foundations

end
