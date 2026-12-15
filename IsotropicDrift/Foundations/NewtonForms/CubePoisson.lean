/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeSineWeak
import IsotropicDrift.Foundations.CZ.CubeSineBasis
import IsotropicDrift.Foundations.CZ.CubeSineDirichlet
import IsotropicDrift.Foundations.NewtonForms.CubeSineSums
import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Sobolev.W1p.Closure

/-! # The Dirichlet Poisson problem on a cube, from the sine series

For `η ∈ L²(U)` on a cube `U` of full side `R` and `σ > 0`, the weak solution
`φ ∈ H¹₀(U)` of `-σ Δφ = η` exists, has a weak Hessian `H` with
`‖H‖₂ = σ⁻¹ ‖η‖₂` (so `‖D²φ‖₂ = ‖Δφ‖₂` up to the boundary), and satisfies
`‖∇φ‖₂² ≤ R² / (d π²) · σ⁻² ‖η‖₂²`.

These are the sine-series estimates of Section 11 (proof of the constitutive
estimate, `‖∇²φ‖ + H'⁻¹‖∇φ‖ ≤ C‖η‖`) and of Section 15 (`Poisson solutions`,
`‖∇²φ‖ ≤ 2‖h‖` and `‖∇φ‖ ≤ CR‖h‖` for `σ ≥ 1/2`). All norms are with
respect to ordinary Lebesgue measure on the cube; the estimates are
homogeneous, so the same constants hold for volume-normalized norms.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace IsotropicDrift.Foundations.NewtonForms

open PDE CZ RoughDrift

noncomputable section

variable {d : ℕ}

local notation "Q" => Extension.openCube

private theorem norm_toLp_sq {μ : Measure (Vec d)} {g : Vec d → ℝ} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx, sq]

private theorem norm_sq_eq_integral_sq {μ : Measure (Vec d)} (F : Lp ℝ 2 μ) :
    ‖F‖ ^ 2 = ∫ x, F x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ⟪F x, F x⟫_ℝ = F x ^ 2
  rw [Real.inner_apply, sq]

/-- The weak formulation of `-σ Δφ = η` determines the gradient class from the
functional `w ↦ σ⁻¹ ∫ η w`. -/
private theorem inner_gradient_eq_of_weak (z : Vec d) {R σ : ℝ} (hσ : 0 < σ)
    {η : Vec d → ℝ} (hη : MemLp η 2 (volumeOn (Q z (R / 2))))
    (φ : H10Function (Q z (R / 2)))
    (hφ : ∀ ψ : H10Function (Q z (R / 2)),
      σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
        ∫ x in Q z (R / 2), η x * ψ.toFun x)
    (w : Rellich.H10HilbertGraph (isOpen_cube z R)) :
    ⟪h10Gradient (isOpen_cube z R) (toH10HilbertGraph (isOpen_cube z R) φ),
        h10Gradient (isOpen_cube z R) w⟫_ℝ =
      ⟪σ⁻¹ • hη.toLp η, h10Value (isOpen_cube z R) w⟫_ℝ := by
  let hU := isOpen_cube z R
  obtain ⟨ψ, rfl⟩ := exists_toH10HilbertGraph hU w
  have hg : (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
      ⟪h10Gradient hU (toH10HilbertGraph hU φ), h10Gradient hU (toH10HilbertGraph hU ψ)⟫_ℝ := by
    rw [h10Gradient_toH10HilbertGraph, h10Gradient_toH10HilbertGraph]
    exact φ.toH1Function.setIntegral_vecDot_grad_eq_inner ψ.toH1Function
  have hv : ⟪hη.toLp η, h10Value hU (toH10HilbertGraph hU ψ)⟫_ℝ =
      ∫ x in Q z (R / 2), η x * ψ.toFun x := by
    rw [h10Value_toH10HilbertGraph, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hη.coeFn_toLp, ψ.toH1Function.memL2.coeFn_toLp] with x h₁ h₂
    rw [Real.inner_apply, h₁, h₂]
  rw [← hg, real_inner_smul_left, hv, ← hφ ψ, inv_mul_cancel_left₀ hσ.ne']

/-- The Dirichlet problem `-σ Δφ = η` on a cube is solvable in `H¹₀`. -/
theorem exists_cube_dirichlet_poisson [NeZero d] (z : Vec d) {R σ : ℝ} (hR : 0 < R)
    (hσ : 0 < σ) {η : Vec d → ℝ} (hη : MemLp η 2 (volumeOn (Q z (R / 2)))) :
    ∃ φ : H10Function (Q z (R / 2)), ∀ ψ : H10Function (Q z (R / 2)),
      σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
        ∫ x in Q z (R / 2), η x * ψ.toFun x := by
  let hU := isOpen_cube z R
  obtain ⟨v, hv, -, -, -⟩ := exists_cube_dirichlet_sine_expansion z hR
    ((innerSL ℝ (σ⁻¹ • hη.toLp η)).comp (h10Value hU))
  obtain ⟨φ, rfl⟩ := exists_toH10HilbertGraph hU v
  refine ⟨φ, fun ψ => ?_⟩
  have h := hv (toH10HilbertGraph hU ψ)
  rw [h10Gradient_toH10HilbertGraph, h10Gradient_toH10HilbertGraph] at h
  have hg : (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
      ⟪φ.gradMemL2.toHilbertVectorLp, ψ.gradMemL2.toHilbertVectorLp⟫_ℝ :=
    φ.toH1Function.setIntegral_vecDot_grad_eq_inner ψ.toH1Function
  have hval : ⟪hη.toLp η, h10Value hU (toH10HilbertGraph hU ψ)⟫_ℝ =
      ∫ x in Q z (R / 2), η x * ψ.toFun x := by
    rw [h10Value_toH10HilbertGraph, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hη.coeFn_toLp, ψ.toH1Function.memL2.coeFn_toLp] with x h₁ h₂
    rw [Real.inner_apply, h₁, h₂]
  change _ = ⟪σ⁻¹ • hη.toLp η, h10Value hU (toH10HilbertGraph hU ψ)⟫_ℝ at h
  rw [hg, h, real_inner_smul_left, hval, mul_inv_cancel_left₀ hσ.ne']

/-- The sine expansion of a weak solution: the gradient class is the limit of the
finite sine sums, and its norm is controlled by the first eigenvalue. -/
private theorem sine_expansion_of_weak [NeZero d] (z : Vec d) {R σ : ℝ} (hR : 0 < R)
    (hσ : 0 < σ) {η : Vec d → ℝ} (hη : MemLp η 2 (volumeOn (Q z (R / 2))))
    (φ : H10Function (Q z (R / 2)))
    (hφ : ∀ ψ : H10Function (Q z (R / 2)),
      σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
        ∫ x in Q z (R / 2), η x * ψ.toFun x) :
    let f := σ⁻¹ • hη.toLp η
    let c := fun k : CubeSineIndex d => ⟪cubeSineLp z hR k, f⟫_ℝ /
      cubeDirichletEigenvalue R k.val
    HasSum (fun k => h10Gradient (isOpen_cube z R) (c k • cubeSineGraph z hR k))
        φ.gradMemL2.toHilbertVectorLp ∧
      ‖φ.gradMemL2.toHilbertVectorLp‖ ^ 2 ≤ R ^ 2 / ((d : ℝ) * Real.pi ^ 2) * ‖f‖ ^ 2 := by
  intro f c
  let hU := isOpen_cube z R
  obtain ⟨v, hv, hsum, -, hgrad⟩ := exists_cube_dirichlet_sine_expansion z hR
    ((innerSL ℝ f).comp (h10Value hU))
  have hF (k : CubeSineIndex d) : ((innerSL ℝ f).comp (h10Value hU)) (cubeSineGraph z hR k) =
      ⟪cubeSineLp z hR k, f⟫_ℝ := by
    change ⟪f, h10Value hU (cubeSineGraph z hR k)⟫_ℝ = _
    rw [show h10Value hU (cubeSineGraph z hR k) = cubeSineLp z hR k from
      h10Value_cubeSineGraph z hR k, real_inner_comm]
  have heq : h10Gradient hU v = h10Gradient hU (toH10HilbertGraph hU φ) := by
    have h : ∀ w, ⟪h10Gradient hU v - h10Gradient hU (toH10HilbertGraph hU φ),
        h10Gradient hU w⟫_ℝ = 0 := by
      intro w
      rw [inner_sub_left, hv w, inner_gradient_eq_of_weak z hσ hη φ hφ w]
      exact sub_self _
    have h0 := h (v - toH10HilbertGraph hU φ)
    rw [map_sub] at h0
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp h0)
  rw [h10Gradient_toH10HilbertGraph] at heq
  constructor
  · have h := hsum.mapL (h10Gradient hU)
    rw [heq] at h
    refine h.congr_fun fun k => ?_
    simp only [hF, c]
  · rw [← heq]
    have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hb : 0 < (d : ℝ) * Real.pi ^ 2 / R ^ 2 := by positivity [Real.pi_pos]
    have hpars : HasSum (fun k => ⟪cubeSineLp z hR k, f⟫_ℝ ^ 2) (‖f‖ ^ 2) := by
      have h := (cubeDirichletSineBasis z hR).hasSum_inner_mul_inner f f
      rw [real_inner_self_eq_norm_sq] at h
      refine h.congr_fun fun k => ?_
      rw [cubeDirichletSineBasis_apply, real_inner_comm f, sq]
    refine hasSum_le (fun k => ?_) hgrad
      (hpars.mul_left (R ^ 2 / ((d : ℝ) * Real.pi ^ 2)))
    simp only [hF]
    rw [show R ^ 2 / ((d : ℝ) * Real.pi ^ 2) = ((d : ℝ) * Real.pi ^ 2 / R ^ 2)⁻¹ by
      rw [inv_div], inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hb
      (cube_dirichlet_eigenvalue_lower_bound R k.prop)

/-- The gradient estimate for the cube Dirichlet problem `-σ Δφ = η`, with the
first Dirichlet eigenvalue `d π² / R²`. -/
theorem cube_dirichlet_poisson_integral_grad_le [NeZero d] (z : Vec d) {R σ : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) {η : Vec d → ℝ} (hη : MemLp η 2 (volumeOn (Q z (R / 2))))
    (φ : H10Function (Q z (R / 2)))
    (hφ : ∀ ψ : H10Function (Q z (R / 2)),
      σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
        ∫ x in Q z (R / 2), η x * ψ.toFun x) :
    (∫ x in Q z (R / 2), vecNormSq (φ.grad x)) ≤
      R ^ 2 / ((d : ℝ) * Real.pi ^ 2) * (σ⁻¹ ^ 2 * ∫ x in Q z (R / 2), η x ^ 2) := by
  have h := (sine_expansion_of_weak z hR hσ hη φ hφ).2
  rw [setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp φ.gradMemL2, ← norm_toLp_sq hη]
  refine h.trans_eq ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem integral_laplacian_diff [NeZero d] (z : Vec d) {R : ℝ} (hR : 0 < R)
    (f : Lp ℝ 2 (volumeOn (Q z (R / 2)))) (s t : Finset (CubeSineIndex d)) :
    let c := fun k : CubeSineIndex d => ⟪cubeSineLp z hR k, f⟫_ℝ /
      cubeDirichletEigenvalue R k.val
    (∫ x in Q z (R / 2), (euclideanCoordLaplacian (cubeSineSum z R c s) x -
        euclideanCoordLaplacian (cubeSineSum z R c t) x) ^ 2) =
      ‖(∑ k ∈ s, ⟪cubeSineLp z hR k, f⟫_ℝ • cubeSineLp z hR k) -
        ∑ k ∈ t, ⟪cubeSineLp z hR k, f⟫_ℝ • cubeSineLp z hR k‖ ^ 2 := by
  intro c
  have hrep (u : Finset (CubeSineIndex d)) :
      ∀ᵐ x ∂volumeOn (Q z (R / 2)),
        (∑ k ∈ u, ⟪cubeSineLp z hR k, f⟫_ℝ • cubeSineLp z hR k : Lp ℝ 2 _) x =
          -euclideanCoordLaplacian (cubeSineSum z R c u) x := by
    have hsum := Lp.coeFn_finsetSum u
      (fun k => ⟪cubeSineLp z hR k, f⟫_ℝ • cubeSineLp z hR k)
    have hterm : ∀ᵐ x ∂volumeOn (Q z (R / 2)), ∀ k ∈ u,
        (⟪cubeSineLp z hR k, f⟫_ℝ • cubeSineLp z hR k : Lp ℝ 2 _) x =
          ⟪cubeSineLp z hR k, f⟫_ℝ * cubeDirichletSine z R k.val x := by
      refine (Filter.eventually_all_finset u).mpr fun k _ => ?_
      filter_upwards [Lp.coeFn_smul ⟪cubeSineLp z hR k, f⟫_ℝ (cubeSineLp z hR k),
        cubeSineLp_ae_eq z hR k] with x h₁ h₂
      rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
    filter_upwards [hsum, hterm] with x h₁ h₂
    rw [h₁, Finset.sum_apply, laplacian_cubeSineSum, neg_neg]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h₂ k hk]
    have hpos : cubeDirichletEigenvalue R k.val ≠ 0 := by
      have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
      exact (lt_of_lt_of_le (by positivity [Real.pi_pos])
        (cube_dirichlet_eigenvalue_lower_bound R k.prop)).ne'
    dsimp only [c]
    rw [div_mul_cancel₀ _ hpos]
  rw [norm_sq_eq_integral_sq]
  refine integral_congr_ae ?_
  filter_upwards [hrep s, hrep t, Lp.coeFn_sub
    (∑ k ∈ s, ⟪cubeSineLp z hR k, f⟫_ℝ • cubeSineLp z hR k)
    (∑ k ∈ t, ⟪cubeSineLp z hR k, f⟫_ℝ • cubeSineLp z hR k)] with x h₁ h₂ h₃
  rw [h₃, Pi.sub_apply, h₁, h₂]
  ring

/-- The Hessian identity for the cube Dirichlet problem: the weak solution of
`-σ Δφ = η` has a weak Hessian `H` on the cube, with
`∑ᵢⱼ ‖Hᵢⱼ‖₂² = σ⁻² ‖η‖₂²`, that is `‖D²φ‖₂ = ‖Δφ‖₂`. -/
theorem exists_cube_dirichlet_poisson_hessian_eq [NeZero d] (z : Vec d) {R σ : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) {η : Vec d → ℝ} (hη : MemLp η 2 (volumeOn (Q z (R / 2))))
    (φ : H10Function (Q z (R / 2)))
    (hφ : ∀ ψ : H10Function (Q z (R / 2)),
      σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
        ∫ x in Q z (R / 2), η x * ψ.toFun x) :
    ∃ H : Vec d → Mat d,
      (∀ i j, HasWeakPartialDerivOn (Q z (R / 2)) j (fun x => φ.grad x i)
        (fun x => H x i j)) ∧
      (∀ i j, MemLp (fun x => H x i j) 2 (volumeOn (Q z (R / 2)))) ∧
      (∑ i, ∑ j, ∫ x in Q z (R / 2), H x i j ^ 2) =
        σ⁻¹ ^ 2 * ∫ x in Q z (R / 2), η x ^ 2 := by
  let U := Q z (R / 2)
  let μ := volumeOn U
  let f : Lp ℝ 2 μ := σ⁻¹ • hη.toLp η
  let c := fun k : CubeSineIndex d => ⟪cubeSineLp z hR k, f⟫_ℝ / cubeDirichletEigenvalue R k.val
  obtain ⟨S, hS⟩ := Filter.exists_seq_tendsto
    (atTop : Filter (Finset (CubeSineIndex d)))
  let u := fun n => cubeSineSum z R c (S n)
  have hu (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (u n) := contDiff_cubeSineSum z R c (S n)
  have hD (n : ℕ) (i : Fin d) : MemLp (euclideanCoordDeriv i (u n)) 2 μ :=
    memLp_two_cube_of_continuous z R (contDiff_euclideanCoordDeriv (hu n) i).continuous
  have hDD (n : ℕ) (i j : Fin d) : MemLp (euclideanCoordSecondDeriv i j (u n)) 2 μ :=
    memLp_two_cube_of_continuous z R (contDiff_euclideanCoordSecondDeriv (hu n) i j).continuous
  let P := fun n => ∑ k ∈ S n, ⟪cubeSineLp z hR k, f⟫_ℝ • cubeSineLp z hR k
  have hP : Tendsto P atTop (𝓝 f) := (hasSum_cubeSineLp z hR f).comp hS
  let h := fun (i j : Fin d) (n : ℕ) => (hDD n i j).toLp _
  -- the Hessian and Laplacian identity for differences of partial sums
  have hdiff (n m : ℕ) :
      (∑ i, ∑ j, ‖h i j n - h i j m‖ ^ 2) = ‖P n - P m‖ ^ 2 := by
    classical
    let e : CubeSineIndex d → ℝ := fun k =>
      (if k ∈ S n then c k else 0) - (if k ∈ S m then c k else 0)
    let w := cubeSineSum z R e (S n ∪ S m)
    have hw : w = fun x => u n x - u m x := by
      funext x
      have hsplit (A : Finset (CubeSineIndex d)) (hA : A ⊆ S n ∪ S m) :
          (∑ k ∈ S n ∪ S m, (if k ∈ A then c k else 0) * cubeDirichletSine z R k.val x) =
            ∑ k ∈ A, c k * cubeDirichletSine z R k.val x := by
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
      change (∑ k ∈ S n ∪ S m, e k * cubeDirichletSine z R k.val x) = _
      simp only [e, sub_mul, Finset.sum_sub_distrib]
      rw [hsplit _ Finset.subset_union_left, hsplit _ Finset.subset_union_right]
      rfl
    have hsm : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_cubeSineSum z R e _
    have hsub1 (i : Fin d) (v v' : Vec d → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
        (hv' : ContDiff ℝ (⊤ : ℕ∞) v') :
        euclideanCoordDeriv i (fun x => v x - v' x) =
          fun x => euclideanCoordDeriv i v x - euclideanCoordDeriv i v' x := by
      funext x
      unfold euclideanCoordDeriv
      rw [fderiv_fun_sub (hv.differentiable (by simp) x) (hv'.differentiable (by simp) x),
        sub_apply]
    have hsub2 (i j : Fin d) (x : Vec d) : euclideanCoordSecondDeriv i j w x =
        euclideanCoordSecondDeriv i j (u n) x - euclideanCoordSecondDeriv i j (u m) x := by
      change euclideanCoordDeriv j (euclideanCoordDeriv i w) x = _
      rw [hw, hsub1 i _ _ (hu n) (hu m),
        hsub1 j _ _ (contDiff_euclideanCoordDeriv (hu n) i)
          (contDiff_euclideanCoordDeriv (hu m) i)]
      rfl
    have hlap (x : Vec d) : euclideanCoordLaplacian w x =
        euclideanCoordLaplacian (u n) x - euclideanCoordLaplacian (u m) x := by
      unfold euclideanCoordLaplacian
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hsub2 i i x
    have hid := integral_sum_sq_secondDeriv_cubeSineSum z hR e (S n ∪ S m)
    change (∫ x in U, ∑ i, ∑ j, euclideanCoordSecondDeriv i j w x ^ 2) =
      ∫ x in U, euclideanCoordLaplacian w x ^ 2 at hid
    simp only [hlap] at hid
    rw [integral_laplacian_diff z hR f] at hid
    refine Eq.trans ?_ hid
    have hint (i j : Fin d) :
        Integrable (fun x => euclideanCoordSecondDeriv i j w x ^ 2) μ :=
      (memLp_two_cube_of_continuous z R
        (contDiff_euclideanCoordSecondDeriv hsm i j).continuous).integrable_sq
    change _ = ∫ x, (∑ i, ∑ j, euclideanCoordSecondDeriv i j w x ^ 2) ∂μ
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h i j n) (h i j m), (hDD n i j).coeFn_toLp,
      (hDD m i j).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, hsub2]
  have hcauchy (i j : Fin d) : CauchySeq (h i j) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hP.cauchySeq ε hε
    refine ⟨N, fun n hn m hm => lt_of_le_of_lt ?_ (hN n hn m hm)⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← hdiff n m]
    refine le_trans ?_ (Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖h i j n - h i j m‖)
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => ‖h i j n - h i j m‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  choose G hG using fun i j => cauchySeq_tendsto_of_complete (hcauchy i j)
  -- convergence of the gradients
  have hgrad : Tendsto (fun n => h10Gradient (isOpen_cube z R)
      (∑ k ∈ S n, c k • cubeSineGraph z hR k)) atTop (𝓝 φ.gradMemL2.toHilbertVectorLp) := by
    have hs := (sine_expansion_of_weak z hR hσ hη φ hφ).1
    refine (Filter.Tendsto.comp hs hS).congr fun n => ?_
    rw [Function.comp_apply, map_sum]
  refine ⟨fun x i j => G i j x, fun i j => ?_, fun i j => Lp.memLp (G i j), ?_⟩
  · -- the weak derivative passes to the limit
    have hvalue : Tendsto (fun n => eLpNorm
        (euclideanCoordDeriv i (u n) - fun x => φ.grad x i) 2 μ) atTop (𝓝 0) := by
      have h0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hgrad
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ => bot_le) fun n => ?_
      refine eLpNorm_mono_ae ((hD n i).sub (φ.gradMemL2 i)).aestronglyMeasurable ?_
      filter_upwards [h10Gradient_sum_cubeSineGraph_ae z hR c (S n),
        φ.gradMemL2.coeFn_toHilbertVectorLp] with x h₁ h₂
      have h₁' := congrFun h₁ i
      refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
      rw [Pi.sub_apply, Pi.sub_apply, PiLp.sub_apply, h₂]
      change ‖euclideanCoordDeriv i (u n) x - φ.grad x i‖ = ‖_ - φ.grad x i‖
      rw [show euclideanCoordDeriv i (u n) x = classicalGradient (u n) x i from rfl, ← h₁']
      rfl
    have hsecond (j : Fin d) : Tendsto (fun n => eLpNorm
        (fun x => euclideanCoordSecondDeriv i j (u n) x - G i j x) 2 μ) atTop (𝓝 0) := by
      have h0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hG i j)
      refine h0.congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [(hDD n i j).coeFn_toLp] with x hx
      rw [Pi.sub_apply, hx]
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    have hweak : HasWeakGradientOn U (fun x => φ.grad x i) (fun x j => G i j x) :=
      HasWeakGradientOn.of_tendsto_eLpNorm (p := 2)
        (uSeq := fun n => euclideanCoordDeriv i (u n))
        (DuSeq := fun n => classicalGradient (euclideanCoordDeriv i (u n)))
        (φ.gradMemL2 i) (fun j => Lp.memLp (G i j)) (fun n => hD n i)
        (fun n j => hDD n i j)
        (fun n => HasWeakGradientOn.of_contDiff
          ((contDiff_euclideanCoordDeriv (hu n) i).of_le (by simp)))
        hvalue hsecond
    exact hweak j
  · have hlim : Tendsto (fun n => ∑ i, ∑ j, ‖h i j n‖ ^ 2) atTop
        (𝓝 (∑ i, ∑ j, ‖G i j‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hG i j).norm.pow 2
    have heq (n : ℕ) : (∑ i, ∑ j, ‖h i j n‖ ^ 2) = ‖P n‖ ^ 2 := by
      have hid := integral_sum_sq_secondDeriv_cubeSineSum z hR c (S n)
      have hlap : (∫ x in U, euclideanCoordLaplacian (u n) x ^ 2) = ‖P n‖ ^ 2 := by
        have h0 := integral_laplacian_diff z hR f (S n) ∅
        have hz (x : Vec d) : euclideanCoordLaplacian (cubeSineSum z R c ∅) x = 0 := by
          rw [laplacian_cubeSineSum, Finset.sum_empty, neg_zero]
        simp only [Finset.sum_empty, sub_zero] at h0
        simp only [c] at hz
        simp only [hz, sub_zero] at h0
        exact h0
      change (∫ x in U, ∑ i, ∑ j, euclideanCoordSecondDeriv i j (u n) x ^ 2) =
        ∫ x in U, euclideanCoordLaplacian (u n) x ^ 2 at hid
      rw [← hlap, ← hid]
      change _ = ∫ x, (∑ i, ∑ j, euclideanCoordSecondDeriv i j (u n) x ^ 2) ∂μ
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hDD n i j).integrable_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hDD n i j).integrable_sq]
      exact Finset.sum_congr rfl fun j _ => norm_toLp_sq (hDD n i j)
    have hnorm : (∑ i, ∑ j, ‖G i j‖ ^ 2) = ‖f‖ ^ 2 :=
      tendsto_nhds_unique (hlim.congr heq) (hP.norm.pow 2)
    calc
      (∑ i, ∑ j, ∫ x in U, G i j x ^ 2) = ∑ i, ∑ j, ‖G i j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          (norm_sq_eq_integral_sq (G i j)).symm
      _ = ‖f‖ ^ 2 := hnorm
      _ = σ⁻¹ ^ 2 * ∫ x in U, η x ^ 2 := by
        change ‖σ⁻¹ • hη.toLp η‖ ^ 2 = _
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_toLp_sq hη]

end

end IsotropicDrift.Foundations.NewtonForms
