/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.HarmonicWeak
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Harmonic functions in `L²(B)` and their orthogonal complement

Section 8 (`p.harmonic`). On a round ball `B` let `T(B)` be the space of smooth compactly
supported functions with support in `B`, and `ΔT(B) ⊆ L²(B)` the image of the Laplacian.
`harmonicL2` is the orthogonal complement of `ΔT(B)`; Weyl's lemma identifies it with the
`L²(B)` functions that are a.e. equal to a classical harmonic function.
-/

@[expose] public section

open MeasureTheory PDE
open scoped ContDiff

namespace IsotropicDrift.Foundations.NeumannForms

variable {d : ℕ}

namespace IsTest

variable {f g : Vec d → ℝ}

theorem add (hf : IsTest f) (hg : IsTest g) : IsTest (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact⟩

theorem smul (c : ℝ) (hf : IsTest f) : IsTest (c • f) :=
  ⟨contDiff_const.smul hf.smooth, hf.compact.smul_left⟩

end IsTest

/-- Smooth compactly supported functions with support in the round ball `B(x, r)`. -/
def testSpace (x : Vec d) (r : ℝ) : Submodule ℝ (Vec d → ℝ) where
  carrier := {φ | IsTest φ ∧ tsupport φ ⊆ euclideanBall x r}
  zero_mem' := ⟨⟨contDiff_const, HasCompactSupport.zero⟩, by simp⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1,
    (tsupport_add a b).trans (Set.union_subset ha.2 hb.2)⟩
  smul_mem' := fun c a ha => ⟨ha.1.smul c, (closure_mono (Function.support_const_smul_subset c a)).trans ha.2⟩

theorem pd_add {f g : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin d) :
    pd i (f + g) = pd i f + pd i g := by
  funext x
  have hf' : DifferentiableAt ℝ f x := (hf.differentiable (by simp)) x
  have hg' : DifferentiableAt ℝ g x := (hg.differentiable (by simp)) x
  simp [pd, fderiv_add hf' hg']

theorem pd_smul (c : ℝ) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) :
    pd i (c • f) = c • pd i f := by
  funext x
  have hf' : DifferentiableAt ℝ f x := (hf.differentiable (by simp)) x
  simp [pd, fderiv_const_smul hf']

theorem isTest_sum {ι : Type*} (s : Finset ι) (F : ι → Vec d → ℝ) (h : ∀ i ∈ s, IsTest (F i)) :
    IsTest (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (⟨contDiff_const, HasCompactSupport.zero⟩ : IsTest (0 : Vec d → ℝ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isTest_lap {f : Vec d → ℝ} (hf : IsTest f) : IsTest (lap f) := by
  have : lap f = ∑ i, pd i (pd i f) := by funext x; simp [lap]
  rw [this]
  exact isTest_sum _ _ fun i _ => (hf.pd i).pd i

theorem lap_add {f g : Vec d → ℝ} (hf : IsTest f) (hg : IsTest g) : lap (f + g) = lap f + lap g := by
  funext x
  simp [lap, pd_add hf.smooth hg.smooth, pd_add (hf.pd _).smooth (hg.pd _).smooth,
    Finset.sum_add_distrib]

theorem lap_smul (c : ℝ) {f : Vec d → ℝ} (hf : IsTest f) : lap (c • f) = c • lap f := by
  funext x
  simp [lap, pd_smul c hf.smooth, pd_smul c (hf.pd _).smooth, Finset.mul_sum]

theorem lap_eq_zero_of_notMem {f : Vec d → ℝ} {y : Vec d} (hy : y ∉ tsupport f) : lap f y = 0 := by
  refine Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport fun hm => hy ?_
  exact (tsupport_fderiv_apply_subset ℝ _).trans (tsupport_fderiv_apply_subset ℝ _) hm

/-- `L²(B)` for the round ball `B = B(x, r)`. -/
abbrev L2Ball (x : Vec d) (r : ℝ) : Type := Lp ℝ 2 (volumeOn (euclideanBall x r))

theorem memLp_lap {x : Vec d} {r : ℝ} (φ : testSpace x r) :
    MemLp (lap φ.1) 2 (volumeOn (euclideanBall x r)) :=
  (isTest_lap φ.2.1).smooth.continuous.memLp_of_hasCompactSupport (isTest_lap φ.2.1).compact

/-- The Laplacian as a linear map `T(B) → L²(B)`. -/
noncomputable def lapLp (x : Vec d) (r : ℝ) : testSpace x r →ₗ[ℝ] L2Ball x r where
  toFun φ := (memLp_lap φ).toLp (lap φ.1)
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y => by
      simp [lap_add φ.2.1 ψ.2.1])
  map_smul' c φ := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y => by
      simp [lap_smul c φ.2.1])

/-- The image `ΔC_c^∞(B) ⊆ L²(B)`. -/
noncomputable def lapRange (x : Vec d) (r : ℝ) : Submodule ℝ (L2Ball x r) :=
  LinearMap.range (lapLp x r)

/-- The `L²(B)` functions orthogonal to `ΔC_c^∞(B)`; by Weyl's lemma
(`mem_harmonicL2_iff`) these are the harmonic functions in `L²(B)`. -/
noncomputable def harmonicL2 (x : Vec d) (r : ℝ) : Submodule ℝ (L2Ball x r) :=
  (lapRange x r)ᗮ

theorem inner_L2Ball {x : Vec d} {r : ℝ} (f g : L2Ball x r) :
    inner ℝ f g = ∫ y in euclideanBall x r, f y * g y := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)

theorem inner_lapLp {x : Vec d} {r : ℝ} (φ : testSpace x r) (f : L2Ball x r) :
    inner ℝ (lapLp x r φ) f = ∫ y in euclideanBall x r, lap φ.1 y * f y := by
  rw [inner_L2Ball]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_lap φ)] with y hy
  change (memLp_lap φ).toLp (lap φ.1) y * f y = _
  rw [hy]

theorem mem_harmonicL2_iff (hd : 0 < d) {x : Vec d} {r : ℝ} (hr : 0 < r) (f : L2Ball x r) :
    f ∈ harmonicL2 x r ↔ ∃ v : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall x r) ∧
      (∀ z ∈ euclideanBall x r, euclideanCoordLaplacian v z = 0) ∧
      f =ᵐ[volumeOn (euclideanBall x r)] v := by
  rw [harmonicL2, Submodule.mem_orthogonal]
  constructor
  · intro h
    have hsol : Scaling.IsDistributionallyHarmonicOn (euclideanBall x r) f := fun φ => by
      have := h (lapLp x r ⟨φ.toFun, ⟨⟨φ.contDiff, φ.hasCompactSupport⟩, φ.tsupport_subset⟩⟩)
        ⟨_, rfl⟩
      rw [inner_lapLp] at this
      rw [euclideanCoordLaplacian_eq_lap]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)).trans this
    obtain ⟨v, hv, hharm, hae⟩ :=
      Scaling.exists_smooth_of_distributionallyHarmonicOn_ball hd hr (Lp.memLp f) hsol
    exact ⟨v, hv, hharm, hae.symm⟩
  · rintro ⟨v, hv, hharm, hae⟩ u ⟨φ, rfl⟩
    rw [inner_lapLp]
    have h1 : ∫ y in euclideanBall x r, lap φ.1 y * f y = ∫ y in euclideanBall x r, v y * lap φ.1 y := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy, mul_comm]
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_harmonic_mul_lap (isOpen_euclideanBall x r) hv hharm φ.2.1 φ.2.2
    · intro y hy
      rw [lap_eq_zero_of_notMem fun hmem => hy (φ.2.2 hmem), mul_zero]

end IsotropicDrift.Foundations.NeumannForms
