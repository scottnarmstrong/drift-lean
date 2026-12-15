/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.MorreyGrowth
public import IsotropicDrift.Foundations.Scaling.HolderNorm
public import PDEFoundation.Regularity.HolderLocalToGlobal

/-! # Morrey growth on a cube

Round testing balls in the buffered cube control the Hölder modulus on the
half cube. The proof uses the same physical growth constant as on balls.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory Set

variable {d : ℕ}

/-- Dirichlet growth in round balls centred in the three-quarter cube gives
a Euclidean Hölder representative on the half cube. The maximal testing
radius is one eighth of the outer side length. -/
theorem exists_morrey_growth_on_cube (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α K : ℝ), 0 < α → α ≤ 1 → 0 ≤ K →
      ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : H1Function (cube c R),
      (∀ x ∈ cube c (3 * R / 4), ∀ s : ℝ, 0 < s → s ≤ R / 8 →
        ∫ y in euclideanBall x s, vecNormSq (u.grad y) ≤ K * s ^ ((d : ℝ) - 2 + 2 * α)) →
        ∃ v : Vec d → ℝ, v =ᵐ[volumeOn (cube c (R / 2))] u.toFun ∧
          EuclideanHolderSeminormLE (cube c (R / 2)) v α (C * α⁻¹ * Real.sqrt K) := by
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hsqrt : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd₁
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * Real.sqrt d)
  have hN' : 0 < (N : ℝ) := (by positivity : 0 < 16 * Real.sqrt d).trans hN
  have hN₀ : 0 < N := by exact_mod_cast hN'
  obtain ⟨C, hC, hgrowth⟩ := exists_morrey_growth_on_ball hd
  refine ⟨(N : ℝ) * (Real.sqrt d * C), by positivity, ?_⟩
  intro α K hα hα₁ hK c R hR u hg
  let W := cube c (R / 2)
  let T := cube c (3 * R / 4)
  let A := C * α⁻¹ * Real.sqrt K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hW : IsOpen W := isOpen_centeredAxisCube _ _
  have hWball : W = Metric.ball c (R / 4) := by
    change centeredAxisCube c (R / 2 / 2) = _
    rw [show R / 2 / 2 = R / 4 by ring, centeredAxisCube_eq_metric_ball c (by positivity)]
  have hTball : T = Metric.ball c (3 * R / 8) := by
    change centeredAxisCube c (3 * R / 4 / 2) = _
    rw [show 3 * R / 4 / 2 = 3 * R / 8 by ring, centeredAxisCube_eq_metric_ball c (by positivity)]
  have hTsub : T ⊆ cube c R :=
    centeredAxisCube_mono c (by linarith only [hR])
  have hB (x : W) : euclideanBall x.val (R / 8) ⊆ T := by
    intro y hy
    rw [hTball, Metric.mem_ball]
    have hx := Metric.mem_ball.mp (hWball.subset x.property)
    have hxy := (euclideanBall_subset_supBall (by positivity : 0 < R / 8)) hy
    exact (dist_triangle y x.val c).trans_lt (by
      rw [Metric.mem_ball] at hxy
      linarith only [hxy, hx])
  let V (x : W) := euclideanBall x.val (R / 8 / 2) ∩ W
  have hVo (x : W) : IsOpen (V x) := (isOpen_euclideanBall _ _).inter hW
  have hVc (x : W) : x.val ∈ V x :=
    ⟨center_mem_euclideanBall _ (by positivity), x.property⟩
  have hlocal (x : W) : ∃ f : Vec d → ℝ, f =ᵐ[volumeOn (V x)] u.toFun ∧
      EuclideanHolderSeminormLE (V x) f α A := by
    let ux := u.restrict (isOpen_euclideanBall x.val (R / 8)) ((hB x).trans hTsub)
    obtain ⟨v, M, hvae, -, hv, hM⟩ := hgrowth α K hα hα₁ hK x.val (R / 8)
      (by positivity) ux (by
        intro y hy s hs hsR
        have hyt := hB x (euclideanBall_mono (by positivity : 0 ≤ R / 8 / 2)
          (by linarith only [hR]) hy)
        exact hg y hyt s hs (by linarith only [hsR, hR]))
    exact ⟨v, ae_restrict_of_ae_restrict_of_subset inter_subset_left hvae,
      (hv.mono_set inter_subset_left).mono_const hM⟩
  choose f hf hfh using hlocal
  obtain ⟨v, hvae, hmatch⟩ := exists_ae_eq_of_continuous_representatives
    hVo hVc (fun _ => inter_subset_right) (fun i => (hfh i).continuousOn hα hA) hf
  refine ⟨v, hvae, ?_⟩
  let ρ := R / (32 * Real.sqrt d)
  have hρN : R / 2 ≤ (N : ℝ) * ρ := by
    dsimp [ρ]
    have hpos : 0 < 32 * Real.sqrt d := by positivity
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    have hh := mul_le_mul_of_nonneg_right hN.le hR.le
    calc
      R / 2 * (32 * Real.sqrt d) = 16 * Real.sqrt d * R := by ring
      _ ≤ _ := hh
  have hdiam (x : Vec d) (hx : x ∈ W) (y : Vec d) (hy : y ∈ W) :
      ‖x - y‖ ≤ R / 2 := by
    rw [hWball, Metric.mem_ball] at hx hy
    rw [← dist_eq_norm]
    exact (dist_triangle x c y).trans (by rw [dist_comm c y]; linarith only [hx, hy])
  have hnear (x : Vec d) (hx : x ∈ W) (y : Vec d) (hy : y ∈ W) (hxy : ‖x - y‖ ≤ ρ) :
      |v x - v y| ≤ (Real.sqrt d * A) * ‖x - y‖ ^ α := by
    let i : W := ⟨x, hx⟩
    have hyV : y ∈ V i := by
      refine ⟨(mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ?_, hy⟩
      have hxy' : ‖y - x‖ ≤ ρ := by rw [norm_sub_rev]; exact hxy
      have h := (vecEuclideanNorm_le_sqrt_natCast_mul_norm (y - x)).trans
        (mul_le_mul_of_nonneg_left hxy' (Real.sqrt_nonneg _))
      have hr : Real.sqrt d * ρ = R / 32 := by
        dsimp [ρ]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (d : ℝ))).ne']
      exact h.trans_lt (by rw [hr]; linarith only [hR])
    have hsv := euclideanHolderSeminormLE_to_sup (hfh i) hα.le hA x (hVc i) y hyV
    rw [hmatch i (hVc i), hmatch i hyV]
    refine hsv.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    rw [mul_comm (Real.sqrt d)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hsqrt hα₁) hA
  have hsup := abs_sub_le_of_localHolder_on_convex
    (isOpenBoundedConvexDomain_centeredAxisCube c (R / 2 / 2)).convex
    hdiam hα (mul_nonneg (Real.sqrt_nonneg _) hA) hN₀ hρN hnear
  have hsup' : SupHolderSeminormLE W v α
      (((N : ℝ) * (Real.sqrt d * C)) * α⁻¹ * Real.sqrt K) := by
    intro x hx y hy
    simpa only [A, mul_assoc] using hsup x hx y hy
  exact supHolderSeminormLE_to_euclidean hsup' hα.le (by positivity)

end IsotropicDrift.Foundations.Scaling
