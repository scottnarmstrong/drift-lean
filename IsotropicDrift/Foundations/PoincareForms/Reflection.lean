/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
public import PDEFoundation.Sobolev.W1p.Basic
public import Homogenization.Sobolev.CubeEmbedding.Fold
import Homogenization.Sobolev.CubeEmbedding.FoldNorm
import Homogenization.Sobolev.CubeEmbedding.Extension
import IsotropicDrift.Foundations.Extension.CubeFiniteP
import IsotropicDrift.Foundations.PoincareForms.ZeroPoincare
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-! # Even reflection across the faces of a cube

A `W^{1,p}` function on a cube `Q` of side `R` extends by even reflection to the
concentric cube `3Q` of side `3R`, with dimensional constants
(Section 11 of an earlier version, Section 15 of an earlier version). The coordinate fold does not increase
Euclidean distances.

The construction wraps `Foundations.Extension.exists_w1p_extension_of_lipschitz_fold`
as in `Foundations.Extension.exists_w1p_reflectCube`, with the larger target cube.
The Lipschitz bound for the one-dimensional fold repeats the private lemma of
`Foundations.Extension.CubeFiniteP`.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The even fold onto the cube of side `R` centred at `c`. -/
@[expose] noncomputable def cubeFold (c : Vec d) (R : ℝ) : Vec d → Vec d :=
  Homogenization.Fold (fun i => c i - R / 2) (fun i => c i + R / 2)

private theorem abs_foldR_sub_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |Homogenization.foldR a b x - Homogenization.foldR a b y| ≤ |x - y| := by
  have h (t : ℝ) : Homogenization.foldR a b t = min (max t (2 * a - t)) (2 * b - t) := by
    unfold Homogenization.foldR
    by_cases ha : t < a
    · rw [ite_eq_left ha, max_eq_right (by linarith), min_eq_left (by linarith)]
    · rw [ite_eq_right ha, max_eq_left (by linarith [not_lt.1 ha])]
      by_cases hb : b < t
      · rw [ite_eq_left hb, min_eq_right (by linarith)]
      · rw [ite_eq_right hb, min_eq_left (by linarith [not_lt.1 hb])]
  have hneg (e : ℝ) : LipschitzWith 1 (fun t : ℝ => e - t) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show e - x - (e - y) = -(x - y) by ring, abs_neg]
  have hL : LipschitzWith 1 (Homogenization.foldR a b) := by
    rw [funext h]
    simpa only [sup_idem, id_eq] using
      (LipschitzWith.id.max (hneg (2 * a))).min (hneg (2 * b))
  have := hL.dist_le_mul x y
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this

/-- The fold does not increase Euclidean distances. -/
theorem vecEuclideanNorm_cubeFold_sub_le (c : Vec d) {R : ℝ} (hR : 0 ≤ R) (x y : Vec d) :
    vecEuclideanNorm (cubeFold c R x - cubeFold c R y) ≤ vecEuclideanNorm (x - y) := by
  unfold vecEuclideanNorm
  refine Real.sqrt_le_sqrt ?_
  rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  have hab : c i - R / 2 ≤ c i + R / 2 := by linarith only [hR]
  exact sq_le_sq.mpr (abs_foldR_sub_le hab _ _)

/-- The fold is the identity on the cube. -/
theorem cubeFold_of_mem (c : Vec d) {R : ℝ} {x : Vec d} (hx : x ∈ cube c R) :
    cubeFold c R x = x :=
  Homogenization.Fold_of_mem fun i =>
    ⟨(mem_univ_pi.1 hx i).1.le, (mem_univ_pi.1 hx i).2.le⟩

/-- The fold does not increase the distance to a point of the cube. -/
theorem vecEuclideanNorm_cubeFold_sub_le_of_mem (c : Vec d) {R : ℝ} (hR : 0 < R)
    {y : Vec d} (hy : y ∈ cube c R) (x : Vec d) :
    vecEuclideanNorm (cubeFold c R x - y) ≤ vecEuclideanNorm (x - y) := by
  have h := vecEuclideanNorm_cubeFold_sub_le c hR.le x y
  rwa [cubeFold_of_mem c hy] at h

/-- Even reflection from a cube of side `R` to the concentric cube of side `3R`,
for every `1 ≤ p < ∞`. -/
theorem exists_evenReflection_cube (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube c R) (ENNReal.ofReal p),
        ∃ v : W1pFunction (cube c (3 * R)) (ENNReal.ofReal p),
          v.toFun = u.toFun ∘ cubeFold c R ∧
          EqOn v.toFun u.toFun (cube c R) ∧ EqOn v.grad u.grad (cube c R) ∧
          eLpNorm v.toFun (ENNReal.ofReal p) (volume.restrict (cube c (3 * R))) ≤
            ENNReal.ofReal C *
              eLpNorm u.toFun (ENNReal.ofReal p) (volume.restrict (cube c R)) ∧
          eLpNorm (fun x => vecEuclideanNorm (v.grad x)) (ENNReal.ofReal p)
              (volume.restrict (cube c (3 * R))) ≤
            ENNReal.ofReal C *
              eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
                (volume.restrict (cube c R)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let M : ℝ := (3 : ℝ) ^ (n + 1)
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hsN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by
    dsimp only [N]
    exact_mod_cast Nat.succ_pos n)
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.succ_pos n
  have hC : M ≤ N * (Real.sqrt N * M) := by
    refine (le_mul_of_one_le_left (zero_le_one.trans hM) hsN).trans
      (le_mul_of_one_le_left (by positivity) hN)
  refine ⟨N * (Real.sqrt N * M), lt_of_lt_of_le (zero_lt_one.trans_le hM) hC, ?_⟩
  intro p hp c R hR u
  let lo : Vec (n + 1) := fun i => c i - R / 2
  let hi : Vec (n + 1) := fun i => c i + R / 2
  have hlt (i : Fin (n + 1)) : lo i < hi i := by dsimp [lo, hi]; linarith
  have hBox : cube c R = Homogenization.Box lo hi := rfl
  have h3 : cube c (3 * R) = Homogenization.Box3 lo hi := by
    rw [Homogenization.Box3_eq_Box]
    unfold cube Homogenization.Box
    refine congrArg (Set.pi univ) (funext fun i => ?_)
    dsimp only [lo, hi]
    congr 1 <;> ring
  have hsub : cube c R ⊆ cube c (3 * R) := by
    intro x hx
    refine mem_univ_pi.2 fun i => ?_
    have h := mem_univ_pi.1 hx i
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hopen : IsOpen (cube c R) := isOpen_cube c R
  have hbd : Bornology.IsBounded (cube c R) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
  have hdir : Extension.HasLocalInwardDirections (cube c R) :=
    Extension.hasLocalInwardDirections_openCube c (half_pos hR)
  have hLip : LipschitzWith 1 (Homogenization.Fold lo hi) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    refine le_trans ?_ (dist_le_pi_dist x y i)
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_foldR_sub_le (hlt i).le _ _
  have hfix : EqOn (Homogenization.Fold lo hi) id (cube c R ∩ cube c (3 * R)) :=
    fun x hx => cubeFold_of_mem c hx.1
  have hPush : Measure.map (Homogenization.Fold lo hi) (volumeOn (cube c (3 * R))) ≤
      (((3 : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) • volumeOn (cube c R) := by
    rw [h3, hBox]
    refine le_of_eq ?_
    simpa only [volumeOn, ENNReal.coe_pow, ENNReal.coe_ofNat] using
      Homogenization.map_Fold_restrict lo hi hlt
  obtain ⟨v, hv, _, hvfix, hgfix, hval, hgrad⟩ :=
    Extension.exists_w1p_extension_of_lipschitz_fold hopen hbd hdir
      (isOpen_cube c (3 * R)) hLip hfix hPush hp u
  have hfac : (((3 : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) ^ (1 / ENNReal.ofReal p).toReal ≤
      ENNReal.ofReal M := by
    have hbase : (((3 : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal M := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.coe_pow, ENNReal.ofReal_ofNat,
        ENNReal.coe_ofNat]
    have hexp : (1 / ENNReal.ofReal p).toReal ≤ 1 := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal (zero_le_one.trans hp)]
      exact inv_le_one_of_one_le₀ hp
    rw [hbase]
    refine (ENNReal.rpow_le_rpow_of_exponent_le ?_ hexp).trans_eq (ENNReal.rpow_one _)
    exact ENNReal.one_le_ofReal.mpr hM
  refine ⟨v, hv, fun x hx => hvfix ⟨hx, hsub hx⟩, fun x hx => hgfix ⟨hx, hsub hx⟩, ?_, ?_⟩
  · exact hval.trans (mul_le_mul_left (hfac.trans (ENNReal.ofReal_le_ofReal hC)) _)
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
    refine (eLpNorm_vecEuclideanNorm_le_sum h1
      (fun i => (v.gradMemLp i).aestronglyMeasurable)).trans ?_
    set G := eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
      (volume.restrict (cube c R))
    have hi' (i : Fin (n + 1)) :
        eLpNorm (fun x => v.grad x i) (ENNReal.ofReal p)
            (volume.restrict (cube c (3 * R))) ≤
          ENNReal.ofReal (Real.sqrt N * M) * G := by
      refine (hgrad i).trans (mul_le_mul_left ?_ _)
      rw [NNReal.coe_one, mul_one, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact mul_le_mul_right hfac _
    refine (Finset.sum_le_sum fun i _ => hi' i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.ofReal_mul (zero_le_one.trans hN)]
    simp only [N, ENNReal.ofReal_natCast]

/-- Even reflection in underlined norms: the normalized gradient norm on `3Q` is
at most a dimensional constant times that on `Q`. -/
theorem exists_evenReflection_cube_avg (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube c R) (ENNReal.ofReal p),
        ∃ v : W1pFunction (cube c (3 * R)) (ENNReal.ofReal p),
          v.toFun = u.toFun ∘ cubeFold c R ∧
          EqOn v.toFun u.toFun (cube c R) ∧ EqOn v.grad u.grad (cube c R) ∧
          avgLpNorm (ENNReal.ofReal p) (cube c (3 * R)) v.toFun ≤
            ENNReal.ofReal C * avgLpNorm (ENNReal.ofReal p) (cube c R) u.toFun ∧
          avgLpNorm (ENNReal.ofReal p) (cube c (3 * R))
              (fun x => vecEuclideanNorm (v.grad x)) ≤
            ENNReal.ofReal C *
              avgLpNorm (ENNReal.ofReal p) (cube c R)
                (fun x => vecEuclideanNorm (u.grad x)) := by
  obtain ⟨C, hC, h⟩ := exists_evenReflection_cube d hd
  refine ⟨C, hC, fun p hp c R hR u => ?_⟩
  obtain ⟨v, hv, hvu, hgu, hval, hgrad⟩ := h p hp c R hR u
  have h3R : 0 < 3 * R := by positivity
  have hsub : cube c R ⊆ cube c (3 * R) := by
    intro x hx
    refine mem_univ_pi.2 fun i => ?_
    have h := mem_univ_pi.1 hx i
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have htransfer {f g : Vec d → ℝ}
      (hfg : eLpNorm f (ENNReal.ofReal p) (volume.restrict (cube c (3 * R))) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) (volume.restrict (cube c R))) :
      avgLpNorm (ENNReal.ofReal p) (cube c (3 * R)) f ≤
        ENNReal.ofReal C * avgLpNorm (ENNReal.ofReal p) (cube c R) g := by
    rw [avgLpNorm_eq_mul_eLpNorm _ (volume_cube_lt_top c h3R).ne,
      avgLpNorm_eq_mul_eLpNorm _ (volume_cube_lt_top c hR).ne, mul_left_comm (ENNReal.ofReal C)]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (measure_mono hsub))
      ENNReal.toReal_nonneg) hfg
  exact ⟨v, hv, hvu, hgu, htransfer hval, htransfer hgrad⟩

end IsotropicDrift.Foundations.PoincareForms

end
