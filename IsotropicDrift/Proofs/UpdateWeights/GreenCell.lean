/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.GreenAverage
public import IsotropicDrift.Foundations.NewtonForms.GreenWeights
import PDEFoundation.Measure.BallVolume

/-!
# The Green-difference weights of one cell: `|a_W| ≤ C S^{1-d}`, `|∇_x a_W| ≤ C S^{-d}`

Section 11. For one cell `W` with centre `x_W` and `H = r_{n-1}`, the weight
`a_W(x) = 1_{S_{z'}}(W) ⨍_{3W/2} ∇_y G_{z'}(y,x) dy - 1_{S_{z₀}}(W) ⨍_{3W/2} ∇_y G_{z₀}(y,x) dy`
(`greenCellDiff`) satisfies the bound and, in `x ∈ B̄_{2S}(z₀)` with the selectors fixed, the
Lipschitz estimate `|a_W(x') - a_W(x)| ≤ C S^{-d} |x' - x|`, whenever `10 d H ≤ S`
and `|z' - z₀| ≤ 2.1 S`. The constant depends on `d` alone.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE Foundations.NewtonGreen Foundations.NewtonForms

variable {d : ℕ}

open Classical in
/-- The Green-difference weight of the cell `x_W + H □₀` as a function of the pole `x`
(Section 11), the selectors being `W ⊆ S_{z'}` and `W ⊆ S_{z₀}`. -/
@[expose] noncomputable def greenCellDiff (S H : ℝ) (xW z₀ z' : Vec d) (x : Vec d) : Vec d :=
  (if cube xW (2 * H) ⊆ eBall z' (6 * S - 4 * H) then
      ⨍ y in cube xW (1.5 * H), greenGrad z' (6 * S) x y else 0) -
    (if cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H) then
      ⨍ y in cube xW (1.5 * H), greenGrad z₀ (6 * S) x y else 0)

theorem measurableSet_cube (x : Vec d) (R : ℝ) : MeasurableSet (cube x R) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem volume_cube_ne_top (x : Vec d) (R : ℝ) : volume (cube x R) ≠ ⊤ := by
  have : cube x R ⊆ Set.pi univ fun i => Icc (x i - R / 2) (x i + R / 2) :=
    pi_mono fun _ _ => Ioo_subset_Icc_self
  refine ne_top_of_le_ne_top ?_ (measure_mono this)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne

/-- A point of the cell `cube xW (3/2 H)` is within sup-distance `7H/4` of any point of
`cube xW (2H)`, hence within Euclidean distance `7 d H / 4`. -/
theorem vecEuclideanNorm_sub_le_of_cube {xW q y : Vec d} {H : ℝ}
    (hq : q ∈ cube xW (2 * H)) (hy : y ∈ cube xW (1.5 * H)) :
    vecEuclideanNorm (q - y) ≤ 7 / 4 * d * H := by
  refine (vecEuclideanNorm_le_sum_abs _).trans ?_
  have : ∀ i : Fin d, |(q - y) i| ≤ 7 / 4 * H := by
    intro i
    have h1 := hq i (mem_univ i)
    have h2 := hy i (mem_univ i)
    simp only [mem_Ioo] at h1 h2
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  calc _ ≤ ∑ _i : Fin d, 7 / 4 * H := Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp [Finset.sum_const]; ring

theorem cube_one_half_subset {xW : Vec d} {H : ℝ} (hH : 0 ≤ H) :
    cube xW (1.5 * H) ⊆ cube xW (2 * H) :=
  pi_mono fun i _ => Ioo_subset_Ioo (by linarith) (by linarith)

/-- A selected cell: the enlarged cell lies in the ball `B_{6S}(c)`. -/
theorem cube_subset_euclideanBall {S H : ℝ} (hS : 0 < S) (hH : 0 ≤ H) {xW c : Vec d}
    (h : cube xW (2 * H) ⊆ eBall c (6 * S - 4 * H)) :
    cube xW (1.5 * H) ⊆ euclideanBall c (6 * S) := by
  intro y hy
  have := h (cube_one_half_subset hH hy)
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)]
  have h' : vecEuclideanNorm (y - c) < 6 * S - 4 * H := this
  linarith

/-- An unselected cell keeps distance `0.9 S`-geometry from the ball of the other centre. -/
theorem exists_far_of_not_subset {S H : ℝ} {xW c : Vec d}
    (h : ¬ cube xW (2 * H) ⊆ eBall c (6 * S - 4 * H)) :
    ∃ q, 6 * S - 4 * H ≤ vecEuclideanNorm (q - c) ∧ q ∈ cube xW (2 * H) := by
  rw [not_subset] at h
  obtain ⟨q, hq, hq'⟩ := h
  exact ⟨q, not_lt.mp hq', hq⟩

private theorem mem_closedBall_pole {S : ℝ} {z₀ z' c w : Vec d}
    (hz : vecEuclideanNorm (z' - z₀) ≤ 21 / 10 * S) (hc : c = z₀ ∨ c = z')
    (hw : w ∈ euclideanClosedBall z₀ (2 * S)) (hS : 0 < S) :
    w ∈ euclideanClosedBall c (7 / 10 * (6 * S)) := by
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)] at hw ⊢
  rcases hc with rfl | rfl
  · linarith
  have h := vecEuclideanNorm_add_le (w - z₀) (-(c - z₀))
  rw [vecEuclideanNorm_neg, show w - z₀ + -(c - z₀) = w - c by abel] at h
  linarith

private theorem component_eq (hd : 3 ≤ d) {S H : ℝ} (hS : 0 < S) (hH : 0 < H)
    (xW z₀ z' : Vec d) (hz : vecEuclideanNorm (z' - z₀) ≤ 21 / 10 * S) {w : Vec d}
    (hw : w ∈ euclideanClosedBall z₀ (2 * S)) (i : Fin d) :
    greenCellDiff S H xW z₀ z' w i =
      greenDifferenceWeight S z₀ z' (cube xW (1.5 * H))
        (cube xW (2 * H) ⊆ eBall z' (6 * S - 4 * H))
        (cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H)) i w := by
  have hcell (c : Vec d) (hc : c = z₀ ∨ c = z')
      (h : cube xW (2 * H) ⊆ eBall c (6 * S - 4 * H)) :
      (⨍ y in cube xW (1.5 * H), greenGrad c (6 * S) w y) i =
        greenCellWeight c (6 * S) (cube xW (1.5 * H)) i w :=
    average_greenGrad_apply hd (by positivity) (mem_closedBall_pole hz hc hw hS)
      (measurableSet_cube _ _) (cube_subset_euclideanBall hS hH.le h) i
  unfold greenCellDiff greenDifferenceWeight
  by_cases h' : cube xW (2 * H) ⊆ eBall z' (6 * S - 4 * H)
  · by_cases h₀ : cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H)
    · simp [h', h₀, Pi.sub_apply, hcell z' (Or.inr rfl) h', hcell z₀ (Or.inl rfl) h₀]
    · simp [h', h₀, Pi.sub_apply, hcell z' (Or.inr rfl) h']
  · by_cases h₀ : cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H)
    · simp [h', h₀, Pi.sub_apply, hcell z₀ (Or.inl rfl) h₀]
    · simp [h', h₀]

/-- **The Green-difference weight of one cell** (Section 11): `|a_W| ≤ C S^{1-d}` and the
Lipschitz estimate `|a_W(x') - a_W(x)| ≤ C S^{-d} |x' - x|` on `B̄_{2S}(z₀)`, selectors fixed. -/
theorem exists_greenCellDiff_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S H : ℝ}, 0 < S → 0 < H → 10 * d * H ≤ S →
      ∀ (xW z₀ z' : Vec d), vecEuclideanNorm (z' - z₀) ≤ 21 / 10 * S →
      ∀ x ∈ euclideanClosedBall z₀ (2 * S),
        vecEuclideanNorm (greenCellDiff S H xW z₀ z' x) ≤ C * S ^ (1 - (d : ℝ)) ∧
        ∀ x' ∈ euclideanClosedBall z₀ (2 * S),
          vecEuclideanNorm (greenCellDiff S H xW z₀ z' x' - greenCellDiff S H xW z₀ z' x) ≤
            C * S ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_greenDifferenceWeight_bounds d hd
  refine ⟨d * C₀, by positivity, fun {S H} hS hH hSH xW z₀ z' hz x hx => ?_⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsel (c : Vec d) (hc : c = z₀ ∨ c = z')
      (hn : ¬ cube xW (2 * H) ⊆ eBall c (6 * S - 4 * H)) :
      ∀ y ∈ cube xW (1.5 * H), ∀ w ∈ euclideanClosedBall z₀ (2 * S),
        S ≤ vecEuclideanNorm (y - w) := by
    intro y hy w hw
    obtain ⟨q, hq, hqc⟩ := exists_far_of_not_subset hn
    have hdH : 3 * H ≤ d * H := by nlinarith
    refine cell_separated_of_unselected (D := 7 / 4 * d * H) (by nlinarith) hz hc hq
      (fun y' hy' => vecEuclideanNorm_sub_le_of_cube hqc hy') hy
      ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hw)
  have hbound : ∀ x ∈ euclideanClosedBall z₀ (2 * S), ∀ i : Fin d,
      |greenCellDiff S H xW z₀ z' x i| ≤ C₀ * S ^ (1 - (d : ℝ)) ∧
        ∀ x' ∈ euclideanClosedBall z₀ (2 * S),
          |greenCellDiff S H xW z₀ z' x' i - greenCellDiff S H xW z₀ z' x i| ≤
            C₀ * S ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x) := by
    intro x hx i
    have hs' : cube xW (2 * H) ⊆ eBall z' (6 * S - 4 * H) →
        cube xW (1.5 * H) ⊆ euclideanBall z' (6 * S) := cube_subset_euclideanBall hS hH.le
    have hs₀ : cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H) →
        cube xW (1.5 * H) ⊆ euclideanBall z₀ (6 * S) := cube_subset_euclideanBall hS hH.le
    have hsep : ¬ (cube xW (2 * H) ⊆ eBall z' (6 * S - 4 * H) ↔
        cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H)) →
        ∀ y ∈ cube xW (1.5 * H), ∀ x ∈ euclideanClosedBall z₀ (2 * S),
          S ≤ vecEuclideanNorm (y - x) := by
      intro hn
      by_cases h' : cube xW (2 * H) ⊆ eBall z' (6 * S - 4 * H)
      · have h₀ : ¬ cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H) := fun h₀ => hn ⟨fun _ => h₀, fun _ => h'⟩
        exact hsel z₀ (Or.inl rfl) h₀
      · have h₀ : cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H) := by
          by_contra h₀
          exact hn ⟨fun h => (h' h).elim, fun h => (h₀ h).elim⟩
        exact hsel z' (Or.inr rfl) h'
    obtain ⟨h1, h2⟩ := h hS z₀ z' hz (measurableSet_cube xW (1.5 * H))
      (volume_cube_ne_top _ _) _ _ hs' hs₀ hsep i x hx
    refine ⟨?_, fun x' hx' => ?_⟩
    · rw [component_eq hd hS hH xW z₀ z' hz hx]; exact h1
    · rw [component_eq hd hS hH xW z₀ z' hz hx, component_eq hd hS hH xW z₀ z' hz hx']
      exact h2 x' hx'
  refine ⟨?_, fun x' hx' => ?_⟩
  · refine (vecEuclideanNorm_le_sum_abs _).trans ?_
    calc _ ≤ ∑ _i : Fin d, C₀ * S ^ (1 - (d : ℝ)) :=
          Finset.sum_le_sum fun i _ => (hbound x hx i).1
      _ = _ := by simp [Finset.sum_const]; ring
  · refine (vecEuclideanNorm_le_sum_abs _).trans ?_
    calc _ ≤ ∑ _i : Fin d, C₀ * S ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x) :=
          Finset.sum_le_sum fun i _ => (hbound x hx i).2 x' hx'
      _ = _ := by simp [Finset.sum_const]; ring

end IsotropicDrift.Construction

end
