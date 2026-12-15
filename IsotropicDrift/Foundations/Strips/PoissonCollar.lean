/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.SobolevBoxCollar
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-!
# The two Poisson estimates on the full cube collar

The collar is the union of the equal-width strips at the true faces.
These are the two inequalities used in p.local.affine#value-duality
(Section 18 of an earlier version).
-/

public section

namespace IsotropicDrift.Foundations.Strips

open PDE MeasureTheory Set Filter
open scoped ENNReal

variable {n : ℕ}

/-- A strip of width w at the lower or upper face in coordinate i. -/
private def cubeFaceStrip (x₀ : Vec (n + 1)) (R w : ℝ) (i : Fin (n + 1)) (upper : Bool) :
    Set (Vec (n + 1)) :=
  if upper then cubeNormalSlab x₀ R i (x₀ i + R / 2 - w) (x₀ i + R / 2)
  else cubeNormalSlab x₀ R i (x₀ i - R / 2) (x₀ i - R / 2 + w)

/-- The union of the interior strips of normal width w at the true faces. -/
private def cubeOuterCollar (x₀ : Vec (n + 1)) (R w : ℝ) : Set (Vec (n + 1)) :=
  ⋃ k : Fin (n + 1) × Bool, cubeFaceStrip x₀ R w k.1 k.2

private theorem cubeFaceStrip_subset {x₀ : Vec (n + 1)} {R w : ℝ}
    (hw : w ≤ R) (k : Fin (n + 1) × Bool) :
    cubeFaceStrip x₀ R w k.1 k.2 ⊆ cube x₀ R := by
  rcases k with ⟨i, b⟩
  cases b
  · exact cubeNormalSlab_subset le_rfl (by linarith only [hw])
  · exact cubeNormalSlab_subset (by linarith only [hw]) le_rfl

private theorem setIntegral_nonneg_iUnion_le_sum {X I : Type*} [MeasurableSpace X]
    [Fintype I] {μ : Measure X} {Q : Set X} (D : I → Set X) (hD : ∀ i, D i ⊆ Q)
    {f : X → ℝ} (hf : IntegrableOn f Q μ) (hn : ∀ x, 0 ≤ f x) :
    (∫ x in ⋃ i, D i, f x ∂μ) ≤ ∑ i, ∫ x in D i, f x ∂μ := by
  have hp (S : Set X) (hS : S ⊆ Q) :
      ENNReal.ofReal (∫ x in S, f x ∂μ) = ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hf.mono_set hS) (.of_forall hn)
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun _ _ => integral_nonneg hn))).mp
  rw [hp _ (iUnion_subset hD), ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => integral_nonneg hn)]
  simp_rw [fun i => hp (D i) (hD i)]
  exact (lintegral_iUnion_le D _).trans_eq (tsum_fintype _)

private theorem faceStrip_scalar_grad {x₀ : Vec (n + 1)} {R w : ℝ}
    (hR : 0 < R) (hw₀ : 0 ≤ w) (hw : w ≤ R)
    (u : H1Function (cube x₀ R)) (k : Fin (n + 1) × Bool) :
    (∫ x in cubeFaceStrip x₀ R w k.1 k.2, u x ^ 2) ≤
      w * (R⁻¹ * (∫ x in cube x₀ R, u x ^ 2) +
        2 * (Real.sqrt (∫ x in cube x₀ R, u x ^ 2) *
          Real.sqrt (∫ x in cube x₀ R, (u.grad x k.1) ^ 2))) := by
  rcases k with ⟨i, b⟩
  cases b
  · change (∫ x in cubeNormalSlab x₀ R i (x₀ i - R / 2) (x₀ i - R / 2 + w), u x ^ 2) ≤ _
    simpa only [add_sub_cancel_left] using integral_sq_cubeNormalSlab_le hR i le_rfl
      (by linarith only [hw₀] : x₀ i - R / 2 ≤ x₀ i - R / 2 + w)
      (by linarith only [hw]) u
  · change (∫ x in cubeNormalSlab x₀ R i (x₀ i + R / 2 - w) (x₀ i + R / 2), u x ^ 2) ≤ _
    simpa only [sub_sub_cancel] using integral_sq_cubeNormalSlab_le hR i
      (by linarith only [hw] : x₀ i - R / 2 ≤ x₀ i + R / 2 - w)
      (by linarith only [hw₀]) le_rfl u

private theorem faceStrip_scalar_value {x₀ : Vec (n + 1)} {R w : ℝ}
    (hR : 0 < R) (hw₀ : 0 ≤ w) (hw : w ≤ R)
    (u : H10Function (cube x₀ R)) (k : Fin (n + 1) × Bool) :
    (∫ x in cubeFaceStrip x₀ R w k.1 k.2, u.toFun x ^ 2) ≤
      w ^ 2 * ∫ x in cubeFaceStrip x₀ R w k.1 k.2, (u.grad x k.1) ^ 2 := by
  rcases k with ⟨i, b⟩
  cases b
  · change (∫ x in cubeNormalSlab x₀ R i (x₀ i - R / 2) (x₀ i - R / 2 + w),
        u.toFun x ^ 2) ≤ w ^ 2 * ∫ x in cubeNormalSlab x₀ R i
          (x₀ i - R / 2) (x₀ i - R / 2 + w), (u.grad x i) ^ 2
    simpa only [add_sub_cancel_left] using integral_sq_cubeNormalSlab_le_of_zeroTrace hR i le_rfl
      (by linarith only [hw₀] : x₀ i - R / 2 ≤ x₀ i - R / 2 + w)
      (by linarith only [hw]) (Or.inl rfl) u
  · change (∫ x in cubeNormalSlab x₀ R i (x₀ i + R / 2 - w) (x₀ i + R / 2),
        u.toFun x ^ 2) ≤ w ^ 2 * ∫ x in cubeNormalSlab x₀ R i
          (x₀ i + R / 2 - w) (x₀ i + R / 2), (u.grad x i) ^ 2
    simpa only [sub_sub_cancel] using integral_sq_cubeNormalSlab_le_of_zeroTrace hR i
      (by linarith only [hw] : x₀ i - R / 2 ≤ x₀ i + R / 2 - w)
      (by linarith only [hw₀]) le_rfl (Or.inr rfl) u

/-- The width-weighted collar estimate for a scalar H¹ field.
Summing it over the gradient coordinates gives the first inequality
of Section 18 of an earlier version with the full Hessian norm. -/
private theorem integral_sq_cubeOuterCollar_le {x₀ : Vec (n + 1)} {R w : ℝ}
    (hR : 0 < R) (hw₀ : 0 ≤ w) (hw : w ≤ R) (u : H1Function (cube x₀ R)) :
    (∫ x in cubeOuterCollar x₀ R w, u x ^ 2) ≤
      (4 * (n + 1 : ℝ)) * w * (R⁻¹ * (∫ x in cube x₀ R, u x ^ 2) +
        Real.sqrt (∫ x in cube x₀ R, u x ^ 2) *
          Real.sqrt (∫ x in cube x₀ R, vecNormSq (u.grad x))) := by
  let D := fun k : Fin (n + 1) × Bool => cubeFaceStrip x₀ R w k.1 k.2
  have hn (x : Vec (n + 1)) (i : Fin (n + 1)) : (u.grad x i) ^ 2 ≤ vecNormSq (u.grad x) := by
    rw [vecNormSq_eq_sum_sq]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hgrad := integrableOn_vecNormSq_of_memVectorL2On u.gradMemL2
  calc
    _ ≤ ∑ k, ∫ x in D k, u x ^ 2 :=
      setIntegral_nonneg_iUnion_le_sum D (cubeFaceStrip_subset hw) u.memL2.integrable_sq
        (fun _ => sq_nonneg _)
    _ ≤ ∑ _k : Fin (n + 1) × Bool, w *
          (R⁻¹ * (∫ x in cube x₀ R, u x ^ 2) + 2 *
            (Real.sqrt (∫ x in cube x₀ R, u x ^ 2) *
              Real.sqrt (∫ x in cube x₀ R, vecNormSq (u.grad x)))) := by
      refine Finset.sum_le_sum fun k _ => (faceStrip_scalar_grad hR hw₀ hw u k).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (integral_mono (u.gradMemL2 k.1).integrable_sq hgrad
            (fun x => hn x k.1))) (Real.sqrt_nonneg _)) two_pos.le)) hw₀
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
      have hnonneg : 0 ≤ R⁻¹ * (∫ x in cube x₀ R, u x ^ 2) :=
        mul_nonneg (inv_nonneg.mpr hR.le) (integral_nonneg fun _ => sq_nonneg _)
      linear_combination (n + 1 : ℝ) * 2 * w * hnonneg

/-- The zero-trace value inequality on the entire collar. Its
right side uses the gradient on the collar itself (Section 18 of an earlier version). -/
private theorem integral_sq_cubeOuterCollar_le_of_zeroTrace {x₀ : Vec (n + 1)} {R w : ℝ}
    (hR : 0 < R) (hw₀ : 0 ≤ w) (hw : w ≤ R) (u : H10Function (cube x₀ R)) :
    (∫ x in cubeOuterCollar x₀ R w, u.toFun x ^ 2) ≤
      (2 * (n + 1 : ℝ)) * w ^ 2 * ∫ x in cubeOuterCollar x₀ R w, vecNormSq (u.grad x) := by
  let D := fun k : Fin (n + 1) × Bool => cubeFaceStrip x₀ R w k.1 k.2
  let S := cubeOuterCollar x₀ R w
  have hSQ : S ⊆ cube x₀ R := iUnion_subset (cubeFaceStrip_subset hw)
  have hgrad := integrableOn_vecNormSq_of_memVectorL2On u.toH1Function.gradMemL2
  calc
    _ ≤ ∑ k, ∫ x in D k, u.toFun x ^ 2 :=
      setIntegral_nonneg_iUnion_le_sum D (cubeFaceStrip_subset hw)
        u.toH1Function.memL2.integrable_sq (fun _ => sq_nonneg _)
    _ ≤ ∑ _k : Fin (n + 1) × Bool, w ^ 2 * ∫ x in S, vecNormSq (u.grad x) := by
      refine Finset.sum_le_sum fun k _ => (faceStrip_scalar_value hR hw₀ hw u k).trans ?_
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
      have hi : IntegrableOn (fun x => u.grad x k.1 ^ 2) (cube x₀ R) :=
        (u.toH1Function.gradMemL2 k.1).integrable_sq
      refine (integral_mono
        (hi.mono_set (cubeFaceStrip_subset hw k))
        (hgrad.mono_set (cubeFaceStrip_subset hw k)) (fun x => ?_)).trans ?_
      · rw [vecNormSq_eq_sum_sq]
        exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k.1)
      · exact setIntegral_mono_set (hgrad.mono_set hSQ) (.of_forall fun _ => vecNormSq_nonneg _)
          (.of_forall (subset_iUnion D k))
    _ = _ := by simp [Fintype.card_prod, Fintype.card_fin]; ring


/-- The strip inside a cube at distance strictly less than `t` from its boundary. -/
@[expose] def cubeBoundaryStrip {d : ℕ} (z : Vec d) (R t : ℝ) : Set (Vec d) :=
  {x ∈ cube z R | Metric.infDist x (frontier (cube z R)) < t}

private theorem mem_normalSlab_iff {z y : Vec (n + 1)} {R c e : ℝ} {i : Fin (n + 1)}
    (hc : z i - R / 2 ≤ c) (he : e ≤ z i + R / 2) :
    y ∈ cubeNormalSlab z R i c e ↔ y ∈ cube z R ∧ y i ∈ Ioo c e := by
  constructor
  · exact fun h => ⟨cubeNormalSlab_subset hc he h, h.1⟩
  · intro h
    exact ⟨h.2, fun k => h.1 (i.succAbove k) (mem_univ _)⟩

/-- Normal face slabs give the entire strip for the cube metric. -/
private theorem cubeOuterCollar_eq_boundaryStrip {z : Vec (n + 1)} {R t : ℝ}
    (ht : t ≤ R) :
    cubeOuterCollar z R t = cubeBoundaryStrip z R t := by
  classical
  let U := cube z R
  have hU := PoincareForms.isOpen_cube z R
  have hc : U ≠ univ := by
    intro heq
    have h := (show (fun i => z i + R / 2) ∈ U by rw [heq]; exact mem_univ _) 0 (mem_univ _)
    exact (lt_irrefl _ h.2)
  have hdist {x : Vec (n + 1)} (hx : x ∈ U) :
      Metric.infDist x (frontier U) = Metric.infDist x Uᶜ := by
    obtain ⟨y, hy, he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hc
    refine le_antisymm ((Metric.infDist_le_dist_of_mem hy).trans_eq he.symm) ?_
    apply Metric.infDist_le_infDist_of_subset _ ⟨y, hy⟩
    exact fun x hx => by
      have hh := hx.2
      rwa [hU.interior_eq] at hh
  have hlo (i : Fin (n + 1)) :
      z i - R / 2 + t ≤ z i + R / 2 := by linarith only [ht]
  have hhi (i : Fin (n + 1)) :
      z i - R / 2 ≤ z i + R / 2 - t := by linarith only [ht]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨i,b⟩, h⟩ := mem_iUnion.mp hx
    have hxU := cubeFaceStrip_subset ht (i,b) h
    have hnear (v : ℝ) (hv : v = z i - R / 2 ∨ v = z i + R / 2)
        (hl : dist (x i) v < t) : x ∈ cubeBoundaryStrip z R t := by
      let y := Function.update x i v
      have hy : y ∈ Uᶜ := by
        intro hy
        have hii := hy i (mem_univ _)
        change z i - R / 2 < y i ∧ y i < z i + R / 2 at hii
        simp only [y, Function.update_self] at hii
        rcases hv with he | he
        · exact hii.1.ne he.symm
        · exact hii.2.ne he
      have hd : dist x y ≤ dist (x i) v := by
        apply (dist_pi_le_iff dist_nonneg).mpr
        intro j
        by_cases hji : j = i
        · subst j
          simp only [y, Function.update_self, le_rfl]
        · simp only [y, Function.update_of_ne hji, dist_self, dist_nonneg]
      exact ⟨hxU, (hdist hxU).trans_lt (((Metric.infDist_le_dist_of_mem hy).trans hd).trans_lt hl)⟩
    cases b
    · have hh := (mem_normalSlab_iff le_rfl (hlo i)).mp h
      exact hnear _ (Or.inl rfl) (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hh.2.1)]
        linarith only [hh.2.2])
    · have hh := (mem_normalSlab_iff (hhi i) le_rfl).mp h
      exact hnear _ (Or.inr rfl) (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hh.2.2)]
        linarith only [hh.2.1])
  · rintro ⟨hxU, h⟩
    change Metric.infDist x (frontier U) < t at h
    rw [hdist hxU] at h
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff (nonempty_compl.mpr hc)).mp h
    have hi : ∃ i, y i ≤ z i - R / 2 ∨ z i + R / 2 ≤ y i := by
      by_contra! hh
      exact hy (fun i _ => hh i)
    obtain ⟨i, hi | hi⟩ := hi
    · have hx := hxU i (mem_univ _)
      have hxyi := (dist_pi_lt_iff (dist_nonneg.trans_lt hxy)).mp hxy i
      rw [Real.dist_eq, abs_lt] at hxyi
      apply mem_iUnion.mpr
      refine ⟨(i,false), (mem_normalSlab_iff le_rfl (hlo i)).mpr ⟨hxU, hx.1, ?_⟩⟩
      linarith only [hxyi.2, hi]
    · have hx := hxU i (mem_univ _)
      have hxyi := (dist_pi_lt_iff (dist_nonneg.trans_lt hxy)).mp hxy i
      rw [Real.dist_eq, abs_lt] at hxyi
      apply mem_iUnion.mpr
      refine ⟨(i,true), (mem_normalSlab_iff (hhi i) le_rfl).mpr ⟨hxU, ?_, hx.2⟩⟩
      linarith only [hxyi.1, hi]

/-- Both normal-slice estimates with ordinary Lebesgue norms.
The paper, Section 15 of an earlier version (`e.end.slice`). -/
theorem exists_cube_boundary_slice_bounds (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R t : ℝ}, 0 < t → t ≤ R →
      let U := cube z R
      let S := cubeBoundaryStrip z R t
      (∀ v : H10Function U, Real.sqrt (∫ x in S, v.toFun x ^ 2) ≤
        C * t * Real.sqrt (∫ x in S, vecNormSq (v.grad x))) ∧
      (∀ v : H1Function U, (∫ x in S, v.toFun x ^ 2) ≤
        C * t * (R⁻¹ * (∫ x in U, v.toFun x ^ 2) +
          Real.sqrt (∫ x in U, v.toFun x ^ 2) *
            Real.sqrt (∫ x in U, vecNormSq (v.grad x)))) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let A : ℝ := Real.sqrt (2 * (n + 1 : ℝ))
    let B : ℝ := 4 * (n + 1 : ℝ)
    have hA : 0 ≤ A := Real.sqrt_nonneg _
    have hB : 0 ≤ B := by positivity
    refine ⟨A + B, add_nonneg hA hB, fun z {R t} ht htR => ?_⟩
    dsimp only
    have hR := ht.trans_le htR
    rw [← cubeOuterCollar_eq_boundaryStrip htR]
    constructor
    · intro v
      have h := Real.sqrt_le_sqrt (integral_sq_cubeOuterCollar_le_of_zeroTrace hR ht.le htR v)
      rw [Real.sqrt_mul (by positivity : 0 ≤ (2 * (n + 1 : ℝ)) * t ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * (n + 1 : ℝ)), Real.sqrt_sq ht.le] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) ht.le) (Real.sqrt_nonneg _))
    · intro v
      refine (integral_sq_cubeOuterCollar_le hR ht.le htR v).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hA) ht.le)
        (add_nonneg (mul_nonneg (inv_nonneg.mpr hR.le) (integral_nonneg fun _ => sq_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end IsotropicDrift.Foundations.Strips
