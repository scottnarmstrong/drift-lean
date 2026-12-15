/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.InteriorSecondDerivative
public import IsotropicDrift.Foundations.Neumann.BallSobolevGain

/-!
# Bootstrap for the scalar Poisson equation with a bounded drift

Scalar reflected Neumann data in the Neumann problem lead to Poisson's equation with a
bounded multiple of the gradient on the right. Local differentiation
and Sobolev embedding raise the exponent in finitely many steps.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U V : Set (Vec d)}

/-- With (L^2) scalar data a Poisson pair is an identity-coefficient
weak divergence-form solution. -/
theorem IsWeakPoissonOn.to_divergenceForm {u : H1Function U} {g : Vec d → ℝ}
    (hu : IsWeakPoissonOn u g) (hg : MemLp g 2 (volumeOn U)) :
    IsWeakDivergenceFormSolutionOn (fun _ => (1 : Mat d)) U u g 0 := by
  have hOne (x : Vec d) : matVecMul (1 : Mat d) (u.grad x) = u.grad x :=
    Matrix.one_mulVec _
  have hd : DivergenceFormL2DataOn (fun _ => (1 : Mat d)) U u g 0 :=
    ⟨by simpa only [hOne] using u.gradMemL2, hg, fun _ => MemLp.zero⟩
  intro φ
  refine ⟨hd.testable φ, ?_⟩
  have hz : (∫ x in U, vecDot ((0 : Vec d → Vec d) x) (φ.grad x)) = 0 := by simp [vecDot]
  rw [hz, sub_zero]
  have he : φ.grad = classicalGradient φ.toFun := by
    funext x i
    rfl
  simpa only [hOne, he] using hu φ

/-- Read the zero-flux identity-coefficient weak equation as a Poisson pair. -/
theorem isWeakPoissonOn_of_identity_divergenceForm {u : H1Function U} {g : Vec d → ℝ}
    (hu : IsWeakDivergenceFormSolutionOn (fun _ => (1 : Mat d)) U u g 0) :
    IsWeakPoissonOn u g := by
  intro φ
  have hOne (x : Vec d) : matVecMul (1 : Mat d) (u.grad x) = u.grad x :=
    Matrix.one_mulVec _
  have hz : (∫ x in U, vecDot ((0 : Vec d → Vec d) x) (φ.grad x)) = 0 := by simp [vecDot]
  have he : φ.grad = classicalGradient φ.toFun := by
    funext x i
    rfl
  have hh := (hu φ).2
  rw [hz, sub_zero] at hh
  simpa only [hOne, he] using hh

/-- Restrict a scalar weak Poisson identity to an open subdomain. -/
theorem IsWeakPoissonOn.restrict {u : H1Function U} {g : Vec d → ℝ}
    (hu : IsWeakPoissonOn u g) (hg : MemLp g 2 (volumeOn U))
    (hU : IsOpen U) (hV : IsOpen V) (hsub : V ⊆ U) :
    IsWeakPoissonOn (u.restrict hV hsub) g :=
  isWeakPoissonOn_of_identity_divergenceForm ((hu.to_divergenceForm hg).restrict hU hV hsub)

private theorem exists_small_ball_gradMemLp
    (hd : 2 ≤ d) {z : Vec d} {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p)
    {u : H1Function (euclideanBall z R)} {g : Vec d → ℝ}
    (hu : IsWeakPoissonOn u g)
    (hsource : ∀ (r t : ℝ), 0 < r → r ≤ R → 2 ≤ t → t ≤ p →
      GradMemLpOn (euclideanBall z r) (ENNReal.ofReal t) u.grad →
      MemLp g (ENNReal.ofReal t) (volumeOn (euclideanBall z r))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ GradMemLpOn (euclideanBall z r) (ENNReal.ofReal p) u.grad := by
  have hD : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hgp : MemLp g 2 (volumeOn (euclideanBall z R)) := by
    simpa only [ENNReal.ofReal_ofNat] using hsource R 2 hR le_rfl le_rfl hp
      (by simpa only [ENNReal.ofReal_ofNat] using u.gradMemL2)
  let e : ℕ → ℝ := fun n => min p (2 + (n : ℝ) / d)
  have he₁ (n : ℕ) : 2 ≤ e n := le_min hp (le_add_of_nonneg_right (by positivity))
  have he₂ (n : ℕ) : e n ≤ p := min_le_left _ _
  have he_inc (n : ℕ) : e n ≤ e (n+1) := by
    dsimp [e]
    gcongr
    norm_num [Nat.cast_succ]
  have he_diff (n : ℕ) : e (n+1) ≤ e n + (1 : ℝ) / d := by
    dsimp [e]
    rcases le_total p (2 + (n : ℝ) / d) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right h]
      apply (min_le_right _ _).trans
      rw [Nat.cast_succ, add_div]
      ring_nf
      exact le_rfl
  have hStep (n : ℕ) : ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      GradMemLpOn (euclideanBall z r) (ENNReal.ofReal (e n)) u.grad := by
    induction n with
    | zero =>
      have he : e 0 = 2 := by simpa [e] using min_eq_right hp
      exact ⟨R, hR, le_rfl, by simpa only [he, ENNReal.ofReal_ofNat] using u.gradMemL2⟩
    | succ n ih =>
      obtain ⟨r, hr, hrR, hG⟩ := ih
      have hs := hsource r (e n) hr hrR (he₁ n) (he₂ n) hG
      have hsub := euclideanBall_mono hr.le hrR (x₀ := z)
      let v := u.restrict (isOpen_euclideanBall ..) hsub
      have hv := hu.restrict hgp (isOpen_euclideanBall ..) (isOpen_euclideanBall ..) hsub
      have hr' : 0 < r/2 := by positivity
      refine ⟨r/2, hr', (show r/2 ≤ r by linarith).trans hrR, fun i => ?_⟩
      obtain ⟨w, hw⟩ := hv.exists_coordinate_w1p_on_halfBall hd hr (he₁ n) hs i
      exact (W1pFunction.memLp_of_small_gain_on_ball hd hr' (he₁ n) (he_inc n) (he_diff n) w).ae_eq hw
  obtain ⟨n, hn⟩ := exists_nat_gt ((p-2) * d)
  have hnp : p ≤ 2 + (n : ℝ) / d := by
    have h := (le_div_iff₀ hD).2 hn.le
    linarith
  have hn' : e n = p := min_eq_left hnp
  simpa only [hn'] using hStep n

/-- A scalar weak Poisson equation whose source is in (L^t) whenever
the gradient is in (L^t), for (2le tle p), has (W^{1,p})
coordinate derivatives in some neighborhood of the center. -/
theorem IsWeakPoissonOn.exists_coordinate_w1p_on_smaller_ball
    (hd : 2 ≤ d) {z : Vec d} {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p)
    {u : H1Function (euclideanBall z R)} {g : Vec d → ℝ}
    (hu : IsWeakPoissonOn u g)
    (hsource : ∀ (r t : ℝ), 0 < r → r ≤ R → 2 ≤ t → t ≤ p →
      GradMemLpOn (euclideanBall z r) (ENNReal.ofReal t) u.grad →
      MemLp g (ENNReal.ofReal t) (volumeOn (euclideanBall z r))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ i : Fin d,
      ∃ v : W1pFunction (euclideanBall z r) (ENNReal.ofReal p),
        v.toFun =ᵐ[volumeOn (euclideanBall z r)] fun x => u.grad x i := by
  obtain ⟨r, hr, hrR, hG⟩ := exists_small_ball_gradMemLp hd hR hp hu hsource
  have hs := hsource r p hr hrR hp le_rfl hG
  have hgp : MemLp g 2 (volumeOn (euclideanBall z R)) := by
    simpa only [ENNReal.ofReal_ofNat] using hsource R 2 hR le_rfl le_rfl hp
      (by simpa only [ENNReal.ofReal_ofNat] using u.gradMemL2)
  have hsub := euclideanBall_mono hr.le hrR (x₀ := z)
  have hv := hu.restrict hgp (isOpen_euclideanBall ..) (isOpen_euclideanBall ..) hsub
  refine ⟨r/2, by positivity, (show r/2 ≤ r by linarith).trans hrR, ?_⟩
  exact hv.exists_coordinate_w1p_on_halfBall hd hr hp hs

end IsotropicDrift.Foundations.Neumann
