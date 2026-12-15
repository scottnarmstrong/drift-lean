/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenGradient
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.NewtonGreen.LocalBounds

/-! # The Green-difference cell weights

Section 11, substep tests, family *Green differences*:
`a_W = 1_{S_{z'}}(W) ⨍_{3W/2} ∇_y G_{z'}(y,x) dy
      - 1_{S_{z₀}}(W) ⨍_{3W/2} ∇_y G_{z₀}(y,x) dy`,
with `G_z` the Dirichlet Green function of `-Δ` on `B_{6S}(z)`,
`|z' - z₀| ≤ 2.1 S` and `x ∈ B_{2S}(z₀)`. The paper's bounds
`|a_W| ≤ C S^{1-d}` and `|∇_x a_W| ≤ C S^{-d}` are proved here, the second as
the Lipschitz estimate `|a_W(x') - a_W(x)| ≤ C S^{-d} |x' - x|` on the closed
ball `B_{2S}(z₀)`, which is how the paper uses it (moving the point `x`).

The set `Q` stands for the enlarged cell `3W/2`. The two selectors are
arbitrary propositions; a selected ball contains `Q`, and a cell selected by
exactly one of them keeps distance `S` from `B_{2S}(z₀)`
(`cell_separated_of_unselected` gives this from the cell geometry).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- The cell average over `Q` of `∂_{y_i} G(y, x)` for the ball Green function. -/
@[expose] noncomputable def greenCellWeight (c : Vec d) (R : ℝ) (Q : Set (Vec d))
    (i : Fin d) (x : Vec d) : ℝ :=
  integralAverage Q fun y => ballGreenDeriv c R i y x

open Classical in
/-- The Green-difference weight attached to a cell, with selectors `s'` and `s₀` for
the balls of radius `6S` about `z'` and `z₀`. -/
@[expose] noncomputable def greenDifferenceWeight (S : ℝ) (z₀ z' : Vec d)
    (Q : Set (Vec d)) (s' s₀ : Prop) (i : Fin d) (x : Vec d) : ℝ :=
  (if s' then greenCellWeight z' (6 * S) Q i x else 0) -
    if s₀ then greenCellWeight z₀ (6 * S) Q i x else 0

/-- The average of a function bounded by `M` on a set of finite measure is bounded
by `M`. -/
theorem abs_integralAverage_le {Q : Set (Vec d)} (hfin : volume Q ≠ ⊤) {f : Vec d → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ y ∈ Q, |f y| ≤ M) :
    |integralAverage Q f| ≤ M := by
  have h : ‖∫ y in Q, f y‖ ≤ M * volume.real Q :=
    norm_setIntegral_le_of_norm_le_const hfin.lt_top fun y hy => by
      rw [Real.norm_eq_abs]
      exact hf y hy
  change |(volume Q).toReal⁻¹ * ∫ y in Q, f y| ≤ M
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg), ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans ?_
  change (volume.real Q)⁻¹ * (M * volume.real Q) ≤ M
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hM (inv_mul_le_one)

private theorem integralAverage_sub {Q : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : IntegrableOn f Q) (hg : IntegrableOn g Q) :
    integralAverage Q (fun y => f y - g y) = integralAverage Q f - integralAverage Q g := by
  unfold integralAverage
  rw [integral_sub hf hg, mul_sub]

/-- The cell geometry behind the one-selector case: if the cell is within distance
`D` of a point `q` outside `B_{6S-4H}(c)`, for `c = z₀` or `c = z'`, and
`4H + D ≤ 0.9 S`, then it keeps distance `S` from `B_{2S}(z₀)`. -/
theorem cell_separated_of_unselected {S H D : ℝ} (hHD : 4 * H + D ≤ 9 / 10 * S)
    {z₀ z' c q : Vec d} (hz : vecEuclideanNorm (z' - z₀) ≤ 21 / 10 * S)
    (hc : c = z₀ ∨ c = z') (hq : 6 * S - 4 * H ≤ vecEuclideanNorm (q - c))
    {Q : Set (Vec d)} (hQ : ∀ y ∈ Q, vecEuclideanNorm (q - y) ≤ D)
    {y x : Vec d} (hy : y ∈ Q) (hx : vecEuclideanNorm (x - z₀) ≤ 2 * S) :
    S ≤ vecEuclideanNorm (y - x) := by
  have hS : 0 ≤ S := by
    have := vecEuclideanNorm_nonneg (z' - z₀)
    linarith
  have hxc : vecEuclideanNorm (x - c) ≤ 41 / 10 * S := by
    rcases hc with rfl | rfl
    · linarith
    have h := vecEuclideanNorm_add_le (x - z₀) (-(c - z₀))
    rw [vecEuclideanNorm_neg, show x - z₀ + -(c - z₀) = x - c by abel] at h
    linarith
  have h₁ := vecEuclideanNorm_add_le (q - y) ((y - x) + (x - c))
  rw [show q - y + (y - x + (x - c)) = q - c by abel] at h₁
  have h₂ := vecEuclideanNorm_add_le (y - x) (x - c)
  have h₃ := hQ y hy
  linarith

/-- The bounds `|a_W| ≤ C S^{1-d}` and `|a_W(x') - a_W(x)| ≤ C S^{-d} |x' - x|` for
the Green-difference weights on `B_{2S}(z₀)`. -/
theorem exists_greenDifferenceWeight_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (z₀ z' : Vec d),
      vecEuclideanNorm (z' - z₀) ≤ 21 / 10 * S → ∀ {Q : Set (Vec d)}, MeasurableSet Q →
      volume Q ≠ ⊤ → ∀ (s' s₀ : Prop),
      (s' → Q ⊆ euclideanBall z' (6 * S)) → (s₀ → Q ⊆ euclideanBall z₀ (6 * S)) →
      (¬(s' ↔ s₀) → ∀ y ∈ Q, ∀ x ∈ euclideanClosedBall z₀ (2 * S),
        S ≤ vecEuclideanNorm (y - x)) →
      ∀ i : Fin d, ∀ x ∈ euclideanClosedBall z₀ (2 * S),
        |greenDifferenceWeight S z₀ z' Q s' s₀ i x| ≤ C * S ^ (1 - (d : ℝ)) ∧
        ∀ x' ∈ euclideanClosedBall z₀ (2 * S),
          |greenDifferenceWeight S z₀ z' Q s' s₀ i x' -
              greenDifferenceWeight S z₀ z' Q s' s₀ i x| ≤
            C * S ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x) := by
  have hθ0 : (0 : ℝ) ≤ 7 / 10 := by norm_num
  have hθ1 : (7 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨A, hA, himage⟩ := abs_ballGreenImageDeriv_le d hθ0 hθ1
  obtain ⟨L, hL, himageL⟩ := abs_ballGreenImageDeriv_sub_le d hθ0 hθ1
  obtain ⟨G, hG, hgreen⟩ := abs_ballGreenDeriv_le d (by omega) hθ0 hθ1
  obtain ⟨P, hP, hpole⟩ := abs_ballGreenDeriv_sub_pole_le d hθ0 hθ1
  refine ⟨2 * A + 2 * L + G + P + 4 * G, by positivity, fun {S} hS z₀ z' hz {Q} hQ hfin
    s' s₀ hs' hs₀ hsep i x hx => ?_⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hR : 0 < 6 * S := by positivity
  let e : ℝ := S ^ (1 - (d : ℝ))
  let e' : ℝ := S ^ (-(d : ℝ))
  have he : 0 ≤ e := Real.rpow_nonneg hS.le _
  have he' : 0 ≤ e' := Real.rpow_nonneg hS.le _
  have hee : e = S * e' := by
    dsimp only [e, e']
    rw [show 1 - (d : ℝ) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hS.ne', mul_comm]
  have hmono₁ : (6 * S) ^ (1 - (d : ℝ)) ≤ e :=
    Real.rpow_le_rpow_of_nonpos hS (by linarith) (by linarith)
  have hmono₂ : (6 * S) ^ (-(d : ℝ)) ≤ e' :=
    Real.rpow_le_rpow_of_nonpos hS (by linarith) (by linarith)
  -- the two centres see `B_{2S}(z₀)` inside their interior balls
  have hpoleball (c : Vec d) (hc : c = z₀ ∨ c = z') {w : Vec d}
      (hw : w ∈ euclideanClosedBall z₀ (2 * S)) :
      w ∈ euclideanClosedBall c (7 / 10 * (6 * S)) := by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)] at hw ⊢
    rcases hc with rfl | rfl
    · linarith
    have h := vecEuclideanNorm_add_le (w - z₀) (-(c - z₀))
    rw [vecEuclideanNorm_neg, show w - z₀ + -(c - z₀) = w - c by abel] at h
    linarith
  have hclosed {c y : Vec d} (hy : y ∈ euclideanBall c (6 * S)) :
      y ∈ euclideanClosedBall c (6 * S) := by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy).le
  have hint (c : Vec d) (hc : c = z₀ ∨ c = z') (hsub : Q ⊆ euclideanBall c (6 * S))
      {w : Vec d} (hw : w ∈ euclideanClosedBall z₀ (2 * S)) :
      IntegrableOn (fun y => ballGreenDeriv c (6 * S) i y w) Q := by
    obtain ⟨K, -, hK⟩ := integral_abs_ballGreenDeriv_le (d := d) (by omega) hθ0 hθ1
    exact (hK c w hR (hpoleball c hc hw) i).1.mono_set hsub
  by_cases hiff : s' ↔ s₀
  swap
  -- exactly one selector: the cell is far from the pole
  · have hone : ∃ c, (c = z₀ ∨ c = z') ∧ Q ⊆ euclideanBall c (6 * S) ∧
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ w, greenDifferenceWeight S z₀ z' Q s' s₀ i w =
          σ * greenCellWeight c (6 * S) Q i w := by
      by_cases h' : s'
      · have h0 : ¬s₀ := fun h0 => hiff ⟨fun _ => h0, fun _ => h'⟩
        refine ⟨z', Or.inr rfl, hs' h', 1, abs_one, fun w => ?_⟩
        simp only [greenDifferenceWeight, h', h0, ite_true, ite_false, sub_zero, one_mul]
      · have h0 : s₀ := by
          by_contra h0
          exact hiff ⟨fun h => (h' h).elim, fun h => (h0 h).elim⟩
        refine ⟨z₀, Or.inl rfl, hs₀ h0, -1, by simp, fun w => ?_⟩
        simp only [greenDifferenceWeight, h', h0, ite_true, ite_false, zero_sub, neg_one_mul]
    obtain ⟨c, hc, hsub, σ, hσ, hrep⟩ := hone
    have hfar := hsep hiff
    have hbound {w : Vec d} (hw : w ∈ euclideanClosedBall z₀ (2 * S)) :
        ∀ y ∈ Q, |ballGreenDeriv c (6 * S) i y w| ≤ G * e := by
      intro y hy
      have hyw := hfar y hy w hw
      have hne : y ≠ w := by
        intro h
        rw [h, sub_self] at hyw
        have h0 : vecEuclideanNorm (0 : Vec d) = 0 := by
          simp [vecEuclideanNorm, vecNormSq, vecDot]
        linarith only [hyw, h0, hS]
      refine (hgreen c y w hR (hclosed (hsub hy)) (hpoleball c hc hw) hne i).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hS hyw (by linarith)) hG
    have hval {w : Vec d} (hw : w ∈ euclideanClosedBall z₀ (2 * S)) :
        |greenDifferenceWeight S z₀ z' Q s' s₀ i w| ≤ G * e := by
      rw [hrep, abs_mul, hσ, one_mul]
      exact abs_integralAverage_le hfin (mul_nonneg hG he) (hbound hw)
    refine ⟨(hval hx).trans (mul_le_mul_of_nonneg_right (by linarith) he), fun x' hx' => ?_⟩
    have hn : 0 ≤ vecEuclideanNorm (x' - x) := vecEuclideanNorm_nonneg _
    by_cases hsmall : 2 * vecEuclideanNorm (x' - x) ≤ S
    · have hdiff : ∀ y ∈ Q, |ballGreenDeriv c (6 * S) i y x' -
          ballGreenDeriv c (6 * S) i y x| ≤ P * e' * vecEuclideanNorm (x' - x) := by
        intro y hy
        have hyx := hfar y hy x hx
        have hne : y ≠ x := by
          intro h
          rw [h, sub_self] at hyx
          have h0 : vecEuclideanNorm (0 : Vec d) = 0 := by
            simp [vecEuclideanNorm, vecNormSq, vecDot]
          linarith only [hyx, h0, hS]
        refine (hpole c y x x' hR (hclosed (hsub hy)) (hpoleball c hc hx)
          (hpoleball c hc hx') hne (hsmall.trans hyx) i).trans ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hS hyx (by linarith)) hP) hn
      rw [hrep, hrep, ← mul_sub, abs_mul, hσ, one_mul]
      unfold greenCellWeight
      rw [← integralAverage_sub (hint c hc hsub hx') (hint c hc hsub hx)]
      refine (abs_integralAverage_le hfin (mul_nonneg (mul_nonneg hP he') hn)
        hdiff).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) he') hn
    · have h := (abs_sub _ _).trans (add_le_add (hval hx') (hval hx))
      refine h.trans ?_
      have hbig : S * e' ≤ 2 * vecEuclideanNorm (x' - x) * e' :=
        mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp hsmall)) he'
      calc G * e + G * e = 2 * G * (S * e') := by rw [hee]; ring
        _ ≤ 2 * G * (2 * vecEuclideanNorm (x' - x) * e') :=
            mul_le_mul_of_nonneg_left hbig (by positivity)
        _ = 4 * G * e' * vecEuclideanNorm (x' - x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) he') hn
  by_cases h' : s'
  swap
  -- neither selector
  · have h0 : ¬s₀ := fun h => h' (hiff.mpr h)
    have hz0 (w : Vec d) : greenDifferenceWeight S z₀ z' Q s' s₀ i w = 0 := by
      simp only [greenDifferenceWeight, h', h0, ite_false, sub_zero]
    refine ⟨?_, fun x' _ => ?_⟩
    · rw [hz0, abs_zero]
      exact mul_nonneg (by positivity) he
    · rw [hz0, hz0, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) he') (vecEuclideanNorm_nonneg _)
  -- both selectors: the singular parts cancel
  have h0 : s₀ := hiff.mp h'
  have hsub' := hs' h'
  have hsub₀ := hs₀ h0
  let K : Vec d → Vec d → ℝ := fun w y =>
    ballGreenImageDeriv z₀ (6 * S) i y w - ballGreenImageDeriv z' (6 * S) i y w
  have hrep {w : Vec d} (hw : w ∈ euclideanClosedBall z₀ (2 * S)) :
      greenDifferenceWeight S z₀ z' Q s' s₀ i w = integralAverage Q (K w) := by
    simp only [greenDifferenceWeight, h', h0, ite_true]
    unfold greenCellWeight
    rw [← integralAverage_sub (hint z' (Or.inr rfl) hsub' hw)
      (hint z₀ (Or.inl rfl) hsub₀ hw)]
    refine congrArg (integralAverage Q) (funext fun y => ?_)
    dsimp only [K, ballGreenDeriv]
    ring
  have hKb {w : Vec d} (hw : w ∈ euclideanClosedBall z₀ (2 * S)) :
      ∀ y ∈ Q, |K w y| ≤ 2 * A * e := by
    intro y hy
    have h₁ := himage z₀ y w hR (hclosed (hsub₀ hy)) (hpoleball z₀ (Or.inl rfl) hw) i
    have h₂ := himage z' y w hR (hclosed (hsub' hy)) (hpoleball z' (Or.inr rfl) hw) i
    refine (abs_sub _ _).trans ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hmono₁ hA))
      (h₂.trans (mul_le_mul_of_nonneg_left hmono₁ hA))).trans_eq ?_)
    ring
  refine ⟨?_, fun x' hx' => ?_⟩
  · rw [hrep hx]
    exact (abs_integralAverage_le hfin (mul_nonneg (by positivity) he) (hKb hx)).trans
      (mul_le_mul_of_nonneg_right (by linarith) he)
  have hn : 0 ≤ vecEuclideanNorm (x' - x) := vecEuclideanNorm_nonneg _
  have hKd : ∀ y ∈ Q, |K x' y - K x y| ≤ 2 * L * e' * vecEuclideanNorm (x' - x) := by
    intro y hy
    have hone (c : Vec d) (hc : c = z₀ ∨ c = z') (hsub : Q ⊆ euclideanBall c (6 * S)) :
        |ballGreenImageDeriv c (6 * S) i y x' - ballGreenImageDeriv c (6 * S) i y x| ≤
          L * e' * vecEuclideanNorm (x' - x) := by
      have h := himageL c y y x x' hR (hclosed (hsub hy)) (hclosed (hsub hy))
        (hpoleball c hc hx) (hpoleball c hc hx') i
      have h0 : vecEuclideanNorm (y - y) = 0 := by
        rw [sub_self]
        simp [vecEuclideanNorm, vecNormSq, vecDot]
      rw [h0, max_eq_right hn] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono₂ hL) hn)
    have h₁ := hone z₀ (Or.inl rfl) hsub₀
    have h₂ := hone z' (Or.inr rfl) hsub'
    have heq : K x' y - K x y =
        (ballGreenImageDeriv z₀ (6 * S) i y x' - ballGreenImageDeriv z₀ (6 * S) i y x) -
          (ballGreenImageDeriv z' (6 * S) i y x' -
            ballGreenImageDeriv z' (6 * S) i y x) := by
      dsimp only [K]
      ring
    rw [heq]
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring
  have hKint {w : Vec d} (hw : w ∈ euclideanClosedBall z₀ (2 * S)) :
      IntegrableOn (K w) Q := by
    refine ((hint z' (Or.inr rfl) hsub' hw).sub (hint z₀ (Or.inl rfl) hsub₀ hw)).congr_fun
      (fun y _ => ?_) hQ
    dsimp only [K, ballGreenDeriv, Pi.sub_apply]
    ring
  rw [hrep hx', hrep hx, ← integralAverage_sub (hKint hx') (hKint hx)]
  exact (abs_integralAverage_le hfin (mul_nonneg (mul_nonneg (by positivity) he') hn)
    hKd).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he') hn)

end IsotropicDrift.Foundations.NewtonForms
