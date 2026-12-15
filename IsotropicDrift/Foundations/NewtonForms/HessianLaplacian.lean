/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PDEFoundation.Sobolev.ClassicalLaplacian
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # The Hessian and the Laplacian have the same `L²` norm

For a smooth function vanishing on the faces of a box, the integral of the
squared Frobenius norm of the Hessian equals the integral of the squared
Laplacian. The consequence for compactly supported smooth functions is the
identity `‖D²φ‖₂ = ‖Δφ‖₂` used in Section 8 (harmonic approximation, the
projection error). The box form also serves the Dirichlet sine series on a
cube (Sections 11 and 15).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.NewtonForms

open PDE

variable {d : ℕ}

/-- A tangential derivative of a function vanishing on a coordinate hyperplane
vanishes on that hyperplane. -/
theorem coordDeriv_eq_zero_of_hyperplane {f : Vec d → ℝ} (hf : Differentiable ℝ f)
    {i j : Fin d} (hij : i ≠ j) {c : ℝ} (h0 : ∀ y : Vec d, y j = c → f y = 0)
    {x : Vec d} (hx : x j = c) : euclideanCoordDeriv i f x = 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • basisVec i) (basisVec i) 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • basisVec i) := by
    rw [zero_smul, add_zero]
    exact (hf x).hasFDerivAt
  have hcomp := hfx.comp_hasDerivAt (0 : ℝ) hline
  have hzero : (f ∘ fun t : ℝ => x + t • basisVec i) = fun _ => (0 : ℝ) := by
    funext t
    apply h0
    simp [basisVec_apply, Ne.symm hij, hx]
  rw [hzero] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- The integral over a box of a coordinate derivative of a function vanishing on
the two corresponding faces is zero. -/
theorem setIntegral_Icc_coordDeriv_eq_zero {a b : Vec d} (hab : a ≤ b) (j : Fin d)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    (h0 : ∀ y : Vec d, y j = a j ∨ y j = b j → g y = 0) :
    (∫ x in Icc a b, euclideanCoordDeriv j g x) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := j.pos; omega⟩
  let f : Fin (n + 1) → Vec (n + 1) → ℝ := fun i x => if i = j then g x else 0
  let f' : Fin (n + 1) → Vec (n + 1) → Vec (n + 1) →L[ℝ] ℝ :=
    fun i x => if i = j then fderiv ℝ g x else 0
  have hsum (x : Vec (n + 1)) :
      (∑ i, f' i x (Pi.single i 1)) = euclideanCoordDeriv j g x := by
    rw [Finset.sum_eq_single j]
    · simp only [f', ite_true]
      rfl
    · intro i _ hi
      simp only [f', ite_eq_right hi, zero_apply]
    · exact fun h => (h (Finset.mem_univ j)).elim
  have hcont : Continuous (euclideanCoordDeriv j g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab f f' ∅ countable_empty
    (fun i => by
      by_cases hi : i = j
      · simp only [f, ite_eq_left hi]
        exact hg.continuous.continuousOn
      · simp only [f, ite_eq_right hi]
        exact continuousOn_const)
    (fun x _ i => by
      by_cases hi : i = j
      · simp only [f, f', ite_eq_left hi]
        exact (hg.differentiable one_ne_zero x).hasFDerivAt
      · simp only [f, f', ite_eq_right hi]
        exact hasFDerivAt_const (0 : ℝ) x)
    (by
      simp only [hsum]
      exact hcont.integrableOn_Icc)
  simp only [hsum] at hdiv
  rw [hdiv]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = j
  · subst i
    have hb : ∀ y : Fin n → ℝ, f j (j.insertNth (b j) y) = 0 := fun y => by
      simp only [f, ite_true]
      exact h0 _ (Or.inr (Fin.insertNth_apply_same _ _ _))
    have ha : ∀ y : Fin n → ℝ, f j (j.insertNth (a j) y) = 0 := fun y => by
      simp only [f, ite_true]
      exact h0 _ (Or.inl (Fin.insertNth_apply_same _ _ _))
    simp only [hb, ha, integral_zero, sub_self]
  · simp only [f, ite_eq_right hi, integral_zero, sub_self]

private theorem integral_sq_mixed_eq (a b : Vec d) (hab : a ≤ b) {u : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (h0 : ∀ (i : Fin d) (y : Vec d), y i = a i ∨ y i = b i → u y = 0) (i j : Fin d) :
    (∫ x in Icc a b, euclideanCoordSecondDeriv i j u x ^ 2) =
      ∫ x in Icc a b, euclideanCoordSecondDeriv i i u x * euclideanCoordSecondDeriv j j u x := by
  by_cases hij : i = j
  · subst j
    simp only [sq]
  have hvi := contDiff_euclideanCoordDeriv hu i
  have hmix := contDiff_euclideanCoordSecondDeriv hu i j
  have hjj := contDiff_euclideanCoordSecondDeriv hu j j
  have hdiff {v : Vec d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) : Differentiable ℝ v :=
    hv.differentiable (by simp)
  have hmul (k : Fin d) {v w : Vec d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
      (hw : ContDiff ℝ (⊤ : ℕ∞) w) (x : Vec d) :
      euclideanCoordDeriv k (fun y => v y * w y) x =
        v x * euclideanCoordDeriv k w x + w x * euclideanCoordDeriv k v x := by
    unfold euclideanCoordDeriv
    rw [fderiv_fun_mul (hdiff hv x) (hdiff hw x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have htan : ∀ y : Vec d, y j = a j ∨ y j = b j → euclideanCoordDeriv i u y = 0 := by
    intro y hy
    rcases hy with hy | hy
    · exact coordDeriv_eq_zero_of_hyperplane (hdiff hu) hij
        (fun z hz => h0 j z (Or.inl hz)) hy
    · exact coordDeriv_eq_zero_of_hyperplane (hdiff hu) hij
        (fun z hz => h0 j z (Or.inr hz)) hy
  have hnormal : ∀ c : ℝ, c = a i ∨ c = b i → ∀ y : Vec d, y i = c →
      euclideanCoordSecondDeriv j j u y = 0 := by
    intro c hc y hy
    have hbase : ∀ z : Vec d, z i = c → u z = 0 := fun z hz =>
      h0 i z (hc.imp (fun h => hz.trans h) (fun h => hz.trans h))
    have hfirst : ∀ z : Vec d, z i = c → euclideanCoordDeriv j u z = 0 := fun z hz =>
      coordDeriv_eq_zero_of_hyperplane (hdiff hu) (Ne.symm hij) hbase hz
    exact coordDeriv_eq_zero_of_hyperplane (hdiff (contDiff_euclideanCoordDeriv hu j))
      (Ne.symm hij) hfirst hy
  have h₁ := setIntegral_Icc_coordDeriv_eq_zero hab j
    (g := fun x => euclideanCoordSecondDeriv i j u x * euclideanCoordDeriv i u x)
    ((hmix.mul hvi).of_le (by simp)) (fun y hy => by rw [htan y hy, mul_zero])
  have h₂ := setIntegral_Icc_coordDeriv_eq_zero hab i
    (g := fun x => euclideanCoordSecondDeriv j j u x * euclideanCoordDeriv i u x)
    ((hjj.mul hvi).of_le (by simp))
    (fun y hy => by
      have h : euclideanCoordSecondDeriv j j u y = 0 := by
        rcases hy with hy | hy
        · exact hnormal _ (Or.inl rfl) y hy
        · exact hnormal _ (Or.inr rfl) y hy
      rw [h, zero_mul])
  have hthird (x : Vec d) :
      euclideanCoordDeriv i (euclideanCoordSecondDeriv j j u) x =
        euclideanCoordDeriv j (euclideanCoordSecondDeriv i j u) x := by
    calc
      euclideanCoordDeriv i (euclideanCoordSecondDeriv j j u) x
          = euclideanCoordThirdDeriv j j i u x := rfl
      _ = euclideanCoordThirdDeriv i j j u x :=
          (euclideanCoordThirdDeriv_diag_right_comm hu i j x).symm
      _ = euclideanCoordDeriv j (euclideanCoordSecondDeriv i j u) x := rfl
  have hintegrand (x : Vec d) :
      euclideanCoordDeriv j
            (fun y => euclideanCoordSecondDeriv i j u y * euclideanCoordDeriv i u y) x -
          euclideanCoordDeriv i
            (fun y => euclideanCoordSecondDeriv j j u y * euclideanCoordDeriv i u y) x =
        euclideanCoordSecondDeriv i j u x ^ 2 -
          euclideanCoordSecondDeriv i i u x * euclideanCoordSecondDeriv j j u x := by
    rw [hmul j hmix hvi, hmul i hjj hvi, hthird]
    change euclideanCoordSecondDeriv i j u x * euclideanCoordSecondDeriv i j u x +
          euclideanCoordDeriv i u x *
            euclideanCoordDeriv j (euclideanCoordSecondDeriv i j u) x -
        (euclideanCoordSecondDeriv j j u x * euclideanCoordSecondDeriv i i u x +
          euclideanCoordDeriv i u x *
            euclideanCoordDeriv j (euclideanCoordSecondDeriv i j u) x) = _
    ring
  have hint {v : Vec d → ℝ} (hv : Continuous v) : IntegrableOn v (Icc a b) :=
    hv.integrableOn_Icc
  have hcd (k : Fin d) {v : Vec d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
      Continuous (euclideanCoordDeriv k v) := (contDiff_euclideanCoordDeriv hv k).continuous
  have hsq : IntegrableOn (fun x => euclideanCoordSecondDeriv i j u x ^ 2) (Icc a b) :=
    hint (hmix.continuous.pow 2)
  have hprod : IntegrableOn
      (fun x => euclideanCoordSecondDeriv i i u x * euclideanCoordSecondDeriv j j u x)
      (Icc a b) :=
    hint ((contDiff_euclideanCoordSecondDeriv hu i i).continuous.mul hjj.continuous)
  rw [← sub_eq_zero, ← integral_sub hsq hprod]
  rw [show (∫ x in Icc a b, euclideanCoordSecondDeriv i j u x ^ 2 -
        euclideanCoordSecondDeriv i i u x * euclideanCoordSecondDeriv j j u x) =
      ∫ x in Icc a b,
        euclideanCoordDeriv j
            (fun y => euclideanCoordSecondDeriv i j u y * euclideanCoordDeriv i u y) x -
          euclideanCoordDeriv i
            (fun y => euclideanCoordSecondDeriv j j u y * euclideanCoordDeriv i u y) x from
    integral_congr_ae (Filter.Eventually.of_forall fun x => (hintegrand x).symm)]
  rw [integral_sub (hint (hcd j (hmix.mul hvi))) (hint (hcd i (hjj.mul hvi))), h₁, h₂, sub_zero]

/-- For a smooth function vanishing on all faces of a box, the Hessian and the
Laplacian have the same square integral over the box. -/
theorem setIntegral_Icc_sum_sq_secondDeriv_eq_sq_laplacian {a b : Vec d} (hab : a ≤ b)
    {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (h0 : ∀ (i : Fin d) (y : Vec d), y i = a i ∨ y i = b i → u y = 0) :
    (∫ x in Icc a b, ∑ i, ∑ j, euclideanCoordSecondDeriv i j u x ^ 2) =
      ∫ x in Icc a b, euclideanCoordLaplacian u x ^ 2 := by
  have hsq (i j : Fin d) :
      IntegrableOn (fun x => euclideanCoordSecondDeriv i j u x ^ 2) (Icc a b) :=
    ((contDiff_euclideanCoordSecondDeriv hu i j).continuous.pow 2).integrableOn_Icc
  have hprod (i j : Fin d) : IntegrableOn
      (fun x => euclideanCoordSecondDeriv i i u x * euclideanCoordSecondDeriv j j u x)
      (Icc a b) :=
    ((contDiff_euclideanCoordSecondDeriv hu i i).continuous.mul
      (contDiff_euclideanCoordSecondDeriv hu j j).continuous).integrableOn_Icc
  have hlap (x : Vec d) : euclideanCoordLaplacian u x ^ 2 =
      ∑ i, ∑ j, euclideanCoordSecondDeriv i i u x * euclideanCoordSecondDeriv j j u x := by
    rw [sq, euclideanCoordLaplacian, Finset.sum_mul_sum]
  simp_rw [hlap]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hsq i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hprod i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hsq i j), integral_finsetSum _ (fun j _ => hprod i j)]
  exact Finset.sum_congr rfl fun j _ => integral_sq_mixed_eq a b hab hu h0 i j

/-- The identity `‖D²φ‖₂² = ‖Δφ‖₂²` for a smooth compactly supported function,
with the Frobenius norm of the Hessian. -/
theorem integral_sum_sq_secondDeriv_eq_integral_sq_laplacian {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x, ∑ i, ∑ j, euclideanCoordSecondDeriv i j φ x ^ 2) =
      ∫ x, euclideanCoordLaplacian φ x ^ 2 := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : Vec d)
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by
    have := le_max_right R 0
    dsimp only [M]
    linarith
  let a : Vec d := fun _ => -M
  let b : Vec d := fun _ => M
  have hab : a ≤ b := fun _ => by dsimp only [a, b]; linarith
  have hout : ∀ x : Vec d, (∃ i, M ≤ |x i|) → x ∉ tsupport φ := by
    rintro x ⟨i, hi⟩ hx
    have h := hR hx
    rw [mem_closedBall_zero_iff] at h
    have h' : |x i| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans h
    have := le_max_left R 0
    dsimp only [M] at hi
    linarith
  have hface : ∀ (i : Fin d) (y : Vec d), y i = a i ∨ y i = b i → φ y = 0 := by
    intro i y hy
    refine image_eq_zero_of_notMem_tsupport (hout y ⟨i, ?_⟩)
    rcases hy with hy | hy
    · rw [hy]
      dsimp only [a]
      rw [abs_neg, abs_of_pos hM]
    · rw [hy]
      dsimp only [b]
      rw [abs_of_pos hM]
  have hsupp : ∀ x ∉ Icc a b, x ∉ tsupport φ := by
    intro x hx
    apply hout x
    by_contra h
    push Not at h
    exact hx ⟨fun i => (abs_lt.mp (h i)).1.le, fun i => (abs_lt.mp (h i)).2.le⟩
  have hfirst : ∀ (i : Fin d) (x : Vec d), x ∉ tsupport φ →
      ∀ j, euclideanCoordSecondDeriv i j φ x = 0 := by
    intro i x hx j
    have h : x ∉ tsupport (euclideanCoordDeriv i φ) := fun h => hx (by
      refine closure_minimal ?_ (isClosed_tsupport φ) h
      exact support_euclideanCoordDeriv_subset_tsupport i φ)
    refine Function.notMem_support.mp fun hs => h ?_
    exact support_euclideanCoordDeriv_subset_tsupport j (euclideanCoordDeriv i φ) hs
  have h := setIntegral_Icc_sum_sq_secondDeriv_eq_sq_laplacian hab hφ hface
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_] at h
  · exact h
  · rw [euclideanCoordLaplacian,
      Finset.sum_eq_zero fun i _ => hfirst i x (hsupp x hx) i, zero_pow two_ne_zero]
  · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hfirst i x (hsupp x hx) j, zero_pow two_ne_zero]

end IsotropicDrift.Foundations.NewtonForms
