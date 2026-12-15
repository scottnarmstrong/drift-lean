/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Cube
public import IsotropicDrift.Foundations.Extension.LipschitzFold
public import IsotropicDrift.Foundations.Extension.BoundaryGeometry

/-!
# Even reflection for finite Sobolev exponents on cubes

Section 16 of an earlier version. The coordinate fold used in the H¹
construction is also an extension for the finite W¹ᵖ exponents used for the
physical datum. A common inward direction for the cube gives smooth density.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE MeasureTheory Set
open scoped ENNReal NNReal

private theorem foldR_lipschitz {a b : ℝ} (hab : a ≤ b) :
    LipschitzWith 1 (Homogenization.foldR a b) := by
  have h (t : ℝ) : Homogenization.foldR a b t = min (max t (2 * a - t)) (2 * b - t) := by
    unfold Homogenization.foldR
    by_cases ha : t < a
    · rw [ite_eq_left ha, max_eq_right (by linarith), min_eq_left (by linarith)]
    · rw [ite_eq_right ha, max_eq_left (by linarith [not_lt.1 ha])]
      by_cases hb : b < t
      · rw [ite_eq_left hb, min_eq_right (by linarith)]
      · rw [ite_eq_right hb, min_eq_left (by linarith [not_lt.1 hb])]
  rw [funext h]
  have hneg (c : ℝ) : LipschitzWith 1 (fun t : ℝ => c - t) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show c - x - (c - y) = -(x - y) by ring, abs_neg]
  simpa only [sup_idem, id_eq] using (LipschitzWith.id.max (hneg (2 * a))).min (hneg (2 * b))

private theorem fold_lipschitz {d : ℕ} {lo hi : Vec d} (hlt : ∀ i, lo i ≤ hi i) :
    LipschitzWith 1 (Homogenization.Fold lo hi) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have hi := (foldR_lipschitz (hlt i)).dist_le_mul (x i) (y i)
  rw [NNReal.coe_one, one_mul] at hi
  exact hi.trans ((dist_pi_le_iff (dist_nonneg : 0 ≤ dist x y)).mp le_rfl i)

/-- The open cube admits inward translations at all corners, edges and faces. -/
theorem hasLocalInwardDirections_openCube {d : ℕ} (c : Vec d) {r : ℝ} (hr : 0 < r) :
    HasLocalInwardDirections (openCube c r) := by
  let f : (Fin d × Bool) → Vec d → ℝ := fun k x =>
    if k.2 then c k.1 + r - x k.1 else x k.1 - (c k.1 - r)
  have hf (k : Fin d × Bool) : ContDiff ℝ 1 (f k) := by
    obtain ⟨i, b⟩ := k
    cases b
    · exact (contDiff_apply ℝ ℝ i).sub contDiff_const
    · exact contDiff_const.sub (contDiff_apply ℝ ℝ i)
  have hV : openCube c r = ⋃ _ : Unit, {x | ∀ k ∈ (Finset.univ : Finset (Fin d × Bool)),
      0 < f k x} := by
    ext x
    simp only [openCube, Homogenization.Box, mem_univ_pi, mem_Ioo, mem_iUnion,
      Finset.mem_univ, true_implies, exists_const, mem_ofPred_eq, Prod.forall,
      Bool.forall_bool, f, Bool.false_eq_true, ite_false, ite_true, sub_pos]
  rw [hV]
  apply hasLocalInwardDirections_iUnion_constraints f (fun _ : Unit => Finset.univ) hf
  intro x _
  refine ⟨c - x, ?_⟩
  rintro ⟨i, b⟩ hb
  have hp : fderiv ℝ (fun y : Vec d => y i) x = ContinuousLinearMap.proj i :=
    (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt.fderiv
  cases b
  · change x i - (c i - r) = 0 at hb
    change 0 < fderiv ℝ (fun y : Vec d => y i - (c i - r)) x (c - x)
    rw [fderiv_sub_const, hp, ContinuousLinearMap.proj_apply, Pi.sub_apply]
    linarith
  · change c i + r - x i = 0 at hb
    change 0 < fderiv ℝ (fun y : Vec d => c i + r - y i) x (c - x)
    rw [fderiv_const_sub, hp, neg_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply]
    linarith

/-- The same even fold extends finite W¹ᵖ data from a cube to its concentric
double, with dimensional bounds on values and coordinate derivatives. -/
theorem exists_w1p_reflectCube {n : ℕ} (c : Vec (n + 1)) {r : ℝ} (hr : 0 < r)
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction (openCube c r) (ENNReal.ofReal p)) :
    ∃ v : W1pFunction (openCube c (2 * r)) (ENNReal.ofReal p),
      v.toFun = u.toFun ∘ Homogenization.Fold (fun i => c i - r) (fun i => c i + r) ∧
      EqOn v.toFun u.toFun (openCube c r) ∧ EqOn v.grad u.grad (openCube c r) ∧
      eLpNorm v.toFun (ENNReal.ofReal p) (volumeOn (openCube c (2 * r))) ≤
        ((3 : ℝ≥0∞) ^ (n + 1)) ^ (1 / ENNReal.ofReal p).toReal *
          eLpNorm u.toFun (ENNReal.ofReal p) (volumeOn (openCube c r)) ∧
      ∀ i, eLpNorm (fun x => v.grad x i) (ENNReal.ofReal p) (volumeOn (openCube c (2 * r))) ≤
        (ENNReal.ofReal (Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          ((3 : ℝ≥0∞) ^ (n + 1)) ^ (1 / ENNReal.ofReal p).toReal) *
            eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volumeOn (openCube c r)) := by
  let lo : Vec (n + 1) := fun i => c i - r
  let hi : Vec (n + 1) := fun i => c i + r
  have hlt (i : Fin (n + 1)) : lo i < hi i := by dsimp [lo, hi]; linarith
  have hB : openCube c r ⊆ openCube c (2 * r) := by
    intro x hx
    refine mem_univ_pi.2 fun i => ?_
    have h := mem_univ_pi.1 hx i
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h3 : openCube c (2 * r) ⊆ Homogenization.Box3 lo hi := by
    rw [Homogenization.Box3_eq_Box]
    intro x hx
    refine mem_univ_pi.2 fun i => ?_
    have h := mem_univ_pi.1 hx i
    dsimp [lo, hi]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hOpen := Homogenization.isOpen_Box lo hi
  have hBound : Bornology.IsBounded (openCube c r) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
  have hLip := fold_lipschitz (fun i => (hlt i).le)
  have hfix : EqOn (Homogenization.Fold lo hi) id (openCube c r ∩ openCube c (2 * r)) :=
    fun _ hx => Homogenization.Fold_of_mem fun i =>
      ⟨(mem_univ_pi.1 hx.1 i).1.le, (mem_univ_pi.1 hx.1 i).2.le⟩
  have hPush : Measure.map (Homogenization.Fold lo hi) (volumeOn (openCube c (2 * r))) ≤
      (((3 : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) • volumeOn (openCube c r) := by
    have hle := Measure.map_mono
      (Measure.restrict_mono h3 (le_refl (volume : Measure (Vec (n + 1)))))
      hLip.continuous.measurable
    exact hle.trans_eq (by simpa only [openCube, lo, hi, volumeOn, ENNReal.coe_pow, ENNReal.coe_ofNat] using
      Homogenization.map_Fold_restrict lo hi hlt)
  obtain ⟨v, hv, _, hvfix, hgfix, hval, hgrad⟩ :=
    exists_w1p_extension_of_lipschitz_fold hOpen hBound
      (hasLocalInwardDirections_openCube c hr) (Homogenization.isOpen_Box _ _)
      hLip hfix hPush hp u
  refine ⟨v, hv, fun _ hx => hvfix ⟨hx, hB hx⟩, fun _ hx => hgfix ⟨hx, hB hx⟩, ?_, ?_⟩
  · simpa only [openCube, lo, hi, ENNReal.coe_pow, ENNReal.coe_ofNat] using hval
  · simpa only [openCube, lo, hi, ENNReal.coe_pow, ENNReal.coe_ofNat, NNReal.coe_one, mul_one] using hgrad

end IsotropicDrift.Foundations.Extension
