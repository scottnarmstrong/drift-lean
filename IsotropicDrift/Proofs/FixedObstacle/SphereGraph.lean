/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.Topology.Basic
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Foundations.GeomGram.Basic
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Algebra.Order.Group.MinMax

/-!
# A ball is a strict subgraph near a transverse boundary point
-/

public section

open PDE Set Filter IsotropicDrift.Foundations
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem abs_norm_diff_le (a b : Vec d) :
    |vecEuclideanNorm a - vecEuclideanNorm b| ≤ vecEuclideanNorm (a - b) := by
  have h₁ := norm_sub_le_path a b 0
  have h₂ := norm_sub_le_path b a 0
  simp only [sub_zero, vecEuclideanNorm_sub_comm b a] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem clipped_height_lipschitz (a : Vec d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∀ x y : Vec d,
      |Real.sqrt (max (b ^ 2 - min (vecEuclideanNorm (x - a)) b ^ 2) (δ ^ 2)) -
        Real.sqrt (max (b ^ 2 - min (vecEuclideanNorm (y - a)) b ^ 2) (δ ^ 2))| ≤
      (b / δ) * vecEuclideanNorm (x - y) := by
  intro x y
  let r (z : Vec d) := min (vecEuclideanNorm (z - a)) b
  let s (z : Vec d) := max (b ^ 2 - r z ^ 2) (δ ^ 2)
  have hrnonneg z : 0 ≤ r z := le_min (vecEuclideanNorm_nonneg _) hb.le
  have hrle z : r z ≤ b := min_le_right _ _
  have hrdiff : |r x - r y| ≤ vecEuclideanNorm (x - y) := by
    unfold r
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    have h := abs_norm_diff_le (x - a) (y - a)
    rwa [sub_sub_sub_cancel_right] at h
  have hsdiff : |s x - s y| ≤ (2 * b) * vecEuclideanNorm (x - y) := by
    unfold s
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show b ^ 2 - r x ^ 2 - (b ^ 2 - r y ^ 2) =
        (r y - r x) * (r y + r x) by ring,
      abs_mul, abs_sub_comm (r y) (r x), abs_of_nonneg (add_nonneg (hrnonneg _) (hrnonneg _)),
      mul_comm (2 * b)]
    exact mul_le_mul hrdiff (by linarith only [hrle x, hrle y])
      (add_nonneg (hrnonneg _) (hrnonneg _)) (vecEuclideanNorm_nonneg _)
  have hδs z : δ ≤ Real.sqrt (s z) := by
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt (le_max_right _ _)
  change |Real.sqrt (s x) - Real.sqrt (s y)| ≤ _
  rw [show (b / δ) * vecEuclideanNorm (x - y) =
    ((2 * b) * vecEuclideanNorm (x - y)) / (2 * δ) by ring]
  apply (le_div_iff₀ (show 0 < 2 * δ by positivity)).mpr
  calc
    _ ≤ |Real.sqrt (s x) - Real.sqrt (s y)| * (Real.sqrt (s x) + Real.sqrt (s y)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδs x, hδs y]) (abs_nonneg _)
    _ = |s x - s y| := by
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
      congr 1
      rw [show (Real.sqrt (s x) - Real.sqrt (s y)) * (Real.sqrt (s x) + Real.sqrt (s y)) =
        (Real.sqrt (s x)) ^ 2 - (Real.sqrt (s y)) ^ 2 by ring,
        Real.sq_sqrt ((sq_nonneg δ).trans (le_max_right _ _)),
        Real.sq_sqrt ((sq_nonneg δ).trans (le_max_right _ _))]
    _ ≤ _ := hsdiff

private theorem dot_sub_left (x y e : Vec d) : vecDot (x - y) e = vecDot x e - vecDot y e := by
  simp only [vecDot_eq_dotProduct, sub_dotProduct]

private theorem horizontal_sq (x a e : Vec d) (hu : vecEuclideanNorm e = 1) :
    vecEuclideanNorm (x - a) ^ 2 =
      vecEuclideanNorm ((x - vecDot x e • e) - (a - vecDot a e • e)) ^ 2 +
        vecDot (x - a) e ^ 2 := by
  rw [show (x - vecDot x e • e) - (a - vecDot a e • e) =
      (x - a) - vecDot (x - a) e • e by rw [dot_sub_left, sub_smul]; abel,
    vecEuclideanNorm_sub_sq (x - a) (vecDot (x - a) e • e), vecEuclideanNorm_smul, hu, mul_one, sq_abs,
    vecDot_eq_dotProduct, dotProduct_smul, smul_eq_mul, ← vecDot_eq_dotProduct]
  ring

theorem ball_subgraph_nhds {B : LBall d} {q e : Vec d} (hb : 0 < B.radius)
    (hu : vecEuclideanNorm e = 1) (hB : vecEuclideanNorm (q - B.center) = B.radius)
    (hqe : 0 < vecDot (q - B.center) e) :
    ∃ (M : ℝ) (φ : Vec d → ℝ), 0 ≤ M ∧
      (∀ x y, |φ x - φ y| ≤ M * vecEuclideanNorm (x - y)) ∧
        ∀ᶠ x in 𝓝 q, (x ∈ B.ball ↔ vecDot x e < φ (x - vecDot x e • e)) := by
  let a := B.center
  let b := B.radius
  let height (x : Vec d) := vecDot (x - a) e
  let proj (x : Vec d) := x - vecDot x e • e
  let δ := height q / 2
  have hδ : 0 < δ := half_pos hqe
  let φ (y : Vec d) := vecDot a e +
    Real.sqrt (max (b ^ 2 - min (vecEuclideanNorm (y - proj a)) b ^ 2) (δ ^ 2))
  refine ⟨b / δ, φ, div_nonneg hb.le hδ.le, ?_, ?_⟩
  · intro x y
    simp only [φ, add_sub_add_left_eq_sub]
    exact clipped_height_lipschitz (proj a) hb hδ x y
  have hdot : Continuous (fun x : Vec d => vecDot x e) := by
    unfold vecDot
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hh : Continuous height := hdot.comp (continuous_id.sub continuous_const)
  have hp : Continuous proj := continuous_id.sub (hdot.smul continuous_const)
  have hnorm : Continuous (fun x => vecEuclideanNorm (proj x - proj a)) :=
    PDE.continuous_vecEuclideanNorm.comp (hp.sub continuous_const)
  have hq' : δ ^ 2 < b ^ 2 - vecEuclideanNorm (proj q - proj a) ^ 2 := by
    have hhq : b ^ 2 = vecEuclideanNorm (proj q - proj a) ^ 2 + height q ^ 2 := by
      change B.radius ^ 2 = _
      rw [← hB]
      exact horizontal_sq q a e hu
    have hpos : 0 < height q := hqe
    unfold δ
    nlinarith only [hhq, sq_pos_of_pos hpos]
  have hwin : ∀ᶠ x in 𝓝 q,
      δ ^ 2 < b ^ 2 - vecEuclideanNorm (proj x - proj a) ^ 2 :=
    (isOpen_lt continuous_const (continuous_const.sub (hnorm.pow 2))).mem_nhds hq'
  have htwin : ∀ᶠ x in 𝓝 q, 0 < height x := (isOpen_lt continuous_const hh).mem_nhds hqe
  filter_upwards [hwin, htwin] with x hx hx'
  have hrad : 0 ≤ b ^ 2 - vecEuclideanNorm (proj x - proj a) ^ 2 := (sq_nonneg δ).trans hx.le
  have hr : vecEuclideanNorm (proj x - proj a) ≤ b := by
    apply le_of_pow_le_pow_left₀ two_ne_zero hb.le
    linarith only [hrad]
  change vecEuclideanNorm (x - a) < b ↔ vecDot x e < φ (proj x)
  rw [← sq_lt_sq₀ (vecEuclideanNorm_nonneg _) hb.le, horizontal_sq x a e hu]
  unfold φ
  rw [min_eq_left hr, max_eq_left hx.le, ← sub_lt_iff_lt_add', ← dot_sub_left]
  change _ ↔ height x < _
  rw [← sq_lt_sq₀ hx'.le (Real.sqrt_nonneg _), Real.sq_sqrt hrad]
  constructor <;> intro h <;> linarith only [h]

end IsotropicDrift.Construction
