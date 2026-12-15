/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardDivergence
public import IsotropicDrift.Foundations.NeumannForms.InwardRound

/-!
# The divergence of `I_{B*}` on every ball

Section 8 (`p.sweep`): `∇ · I_{B*} F = F` in `B*` if `F ∈ L^{2d}(B*)` is solenoidal in `B*`, with the density
`θ_{B*}` obtained from a mass-one `θ ∈ C_c^∞(B_1)`. The unit-ball statement
`inwardHomotopy_divergence_unit` is transported by the affine map `y ↦ R y + c`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

/-- The chain rule for the classical gradient under `y ↦ R y + c`. -/
theorem classicalGradient_comp_affineScale (c : Vec d) {R : ℝ} {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : Vec d) (k : Fin d) :
    classicalGradient (fun y => φ (R • y + c)) y k = R * classicalGradient φ (R • y + c) k := by
  have hT : HasFDerivAt (fun y : Vec d => R • y + c) (R • ContinuousLinearMap.id ℝ (Vec d)) y := by
    have h1 : HasFDerivAt (fun y : Vec d => y) (ContinuousLinearMap.id ℝ (Vec d)) y := hasFDerivAt_id y
    have h2 := h1.const_smul (R := ℝ) R
    have h3 := h2.add_const c
    exact h3
  have h := ((hφ.differentiable (by simp)) (R • y + c)).hasFDerivAt.comp y hT
  simp only [classicalGradient]
  have h' : fderiv ℝ (fun y => φ (R • y + c)) y = (fderiv ℝ φ (R • y + c)) ∘L (R • ContinuousLinearMap.id ℝ (Vec d)) :=
    h.fderiv
  rw [h']
  simp

/-- Transport of a test function on the unit ball to the ball `B_R(c)`. -/
theorem exists_test_comp_affineScale (c : Vec d) {R : ℝ} (hR : 0 < R) {ψ' : Vec d → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) ψ') (hc : HasCompactSupport ψ')
    (ht : tsupport ψ' ⊆ euclideanBall (0 : Vec d) 1) :
    ∃ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ euclideanBall c R ∧ ∀ y, ψ (R • y + c) = ψ' y := by
  let e := DGNM.affineScale c hR.ne'
  have he : ∀ x, e.symm x = R⁻¹ • (x - c) := fun x => by
    rw [Homeomorph.symm_apply_eq]
    simp only [e, DGNM.affineScale_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_add_cancel]
  refine ⟨fun x => ψ' (e.symm x), ?_, ?_, ?_, ?_⟩
  · simp_rw [he]
    exact hs.comp (by fun_prop)
  · exact hc.comp_homeomorph e.symm
  · intro x hx
    have h1 : e.symm x ∈ tsupport ψ' := by
      have : tsupport (fun x => ψ' (e.symm x)) ⊆ e.symm ⁻¹' tsupport ψ' := by
        refine closure_minimal ?_ (isClosed_closure.preimage e.symm.continuous)
        intro y hy
        exact subset_closure hy
      exact this hx
    have h2 := ht h1
    have hx' : x = R • (e.symm x) + c := by
      rw [he]; simp [smul_smul, hR.ne']
    rw [hx']
    have := (DGNM.affineScale_mem_euclideanBall_iff c hR 1 (e.symm x)).mpr h2
    simpa using this
  · intro y
    simp only [he]
    congr 1
    simp [smul_smul, hR.ne']

/-- **`∇ · I_{B*} F = F` in `B*`** for a solenoidal `F ∈ L^{2d}(B*)`, in the weak sense. -/
theorem inwardHomotopy_divergence (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (hθ₁ : (∫ y, θ y) = 1)
    (c : Vec d) {R : ℝ} (hR : 0 < R) {F : Vec d → Vec d}
    (hF : ∀ i : Fin d, MemLp (fun x => F x i) (ENNReal.ofReal (2 * d))
      (volumeOn (euclideanBall c R)))
    (hsol : ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ euclideanBall c R →
      (∫ x in euclideanBall c R, vecDot (F x) (classicalGradient ψ x)) = 0)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ euclideanBall c R) (j : Fin d) :
    (∑ i, ∫ x in euclideanBall c R, inwardHomotopy c R (scaledRoundDensity c R θ) F x i j *
        classicalGradient φ x i) = -∫ x in euclideanBall c R, F x j * φ x := by
  let T := fun y : Vec d => R • y + c
  let e := DGNM.affineScale c hR.ne'
  have hT : Continuous T := by fun_prop
  have hint (g : Vec d → ℝ) : (∫ y in euclideanBall (0 : Vec d) 1, g (T y)) =
      (R ^ d)⁻¹ * ∫ x in euclideanBall c R, g x := by
    have := DGNM.setIntegral_comp_affineScale_ball c hR 1 g
    simpa only [mul_one] using this
  have hRd : (R ^ d) ≠ 0 := pow_ne_zero d hR.ne'
  -- the pulled-back data
  have hFr : ∀ i : Fin d, MemLp (fun y => F (T y) i) (ENNReal.ofReal (2 * d))
      (volumeOn (euclideanBall (0 : Vec d) 1)) := by
    intro i
    have h : MemLp (fun x => F x i) (ENNReal.ofReal (2 * d))
        (Measure.map T (volumeOn (euclideanBall (0 : Vec d) 1))) := by
      change MemLp _ _ (Measure.map (fun y => R • y + c) _)
      rw [DGNM.map_affineScale_volumeOn c hR (euclideanBall (0 : Vec d) 1),
        DGNM.translateSet_smul_euclideanBall c hR, mul_one]
      exact (hF i).smul_measure ENNReal.ofReal_ne_top
    exact h.comp_of_map (DGNM.affineScale c hR.ne').measurable.aemeasurable
  have hφr : ContDiff ℝ (⊤ : ℕ∞) (fun y => φ (T y)) := hφ.comp (by fun_prop)
  have hφrc : HasCompactSupport (fun y => φ (T y)) := hφc.comp_homeomorph e
  have hφrs : tsupport (fun y => φ (T y)) ⊆ euclideanBall (0 : Vec d) 1 := by
    have : tsupport (fun y => φ (T y)) ⊆ T ⁻¹' tsupport φ := by
      refine closure_minimal ?_ (isClosed_closure.preimage hT)
      intro y hy
      exact subset_closure hy
    intro y hy
    have h1 := hφs (this hy)
    have := (DGNM.affineScale_mem_euclideanBall_iff c hR 1 y).mp (by simpa using h1)
    exact this
  have hsolr : ∀ ψ' : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ' → HasCompactSupport ψ' →
      tsupport ψ' ⊆ euclideanBall (0 : Vec d) 1 →
      (∫ y in euclideanBall (0 : Vec d) 1, vecDot (F (T y)) (classicalGradient ψ' y)) = 0 := by
    intro ψ' h1 h2 h3
    obtain ⟨ψ, hψs, hψc, hψt, hψT⟩ := exists_test_comp_affineScale c hR h1 h2 h3
    have hfun : (fun y => ψ (R • y + c)) = ψ' := funext hψT
    have hgrad : ∀ y, classicalGradient ψ' y = fun k => R * classicalGradient ψ (T y) k := by
      intro y
      funext k
      rw [← hfun]
      exact classicalGradient_comp_affineScale c hψs y k
    have hsolψ := hsol ψ hψs hψc hψt
    have : ∀ y, vecDot (F (T y)) (classicalGradient ψ' y) =
        R * vecDot (F (T y)) (classicalGradient ψ (T y)) := by
      intro y
      rw [hgrad y]
      simp only [vecDot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [this]
    rw [integral_const_mul]
    have := hint (fun x => vecDot (F x) (classicalGradient ψ x))
    rw [this, hsolψ, mul_zero, mul_zero]
  have hu := inwardHomotopy_divergence_unit hd hθ hθc hθs hθ₁ hFr hsolr hφr hφrc hφrs j
  have hLHS : ∀ i : Fin d, (∫ x in euclideanBall c R,
      inwardHomotopy c R (scaledRoundDensity c R θ) F x i j * classicalGradient φ x i) =
      R ^ d * ∫ y in euclideanBall (0 : Vec d) 1, inwardHomotopy 0 1 θ (fun y => F (T y)) y i j *
        classicalGradient (fun y => φ (T y)) y i := by
    intro i
    have h := hint (fun x => inwardHomotopy c R (scaledRoundDensity c R θ) F x i j *
      classicalGradient φ x i)
    have e : ∀ y, inwardHomotopy c R (scaledRoundDensity c R θ) F (T y) i j *
        classicalGradient φ (T y) i =
        inwardHomotopy 0 1 θ (fun y => F (T y)) y i j *
          classicalGradient (fun y => φ (T y)) y i := by
      intro y
      have h1 : inwardHomotopy c R (scaledRoundDensity c R θ) F (R • y + c) i j =
          R * inwardHomotopy 0 1 θ (fun y => F (R • y + c)) y i j := by
        rw [inwardHomotopy_scaledRoundDensity c hR θ F y]
        rfl
      have h2 := classicalGradient_comp_affineScale (R := R) c hφ y i
      change inwardHomotopy c R (scaledRoundDensity c R θ) F (R • y + c) i j *
        classicalGradient φ (R • y + c) i = _
      rw [h1, h2]
      field_simp
      exact mul_comm _ _
    simp_rw [e] at h
    rw [h]
    field_simp
  have hRHS : (∫ x in euclideanBall c R, F x j * φ x) =
      R ^ d * ∫ y in euclideanBall (0 : Vec d) 1, F (T y) j * φ (T y) := by
    have h := hint (fun x => F x j * φ x)
    rw [h]
    field_simp
  simp_rw [hLHS]
  rw [← Finset.mul_sum, hu, hRHS]
  ring

end IsotropicDrift.Foundations.NeumannForms
