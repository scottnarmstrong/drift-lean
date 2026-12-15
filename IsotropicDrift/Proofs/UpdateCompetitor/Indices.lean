/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Annular

/-!
# Index sets and classical gradients for the initial competitor

The sets `𝒮'` and the roots meeting `U` are finite; on `U` the sums weighted by `λ_i` are finite
sums and `Π = 1 - Σ_i λ_i`.  Rules for `classicalGradient`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-! ### The finite index sets -/

/-- The cells of `𝒮'` form a finite set. -/
theorem finite_cmpCells (p : ConstructionParams d) (n ν : ℕ) (z z0 : Fin d → ℤ)
    (Pm : Set (Vec d)) : (cmpCells p n ν z z0 Pm).Finite := by
  set H := p.rShifted (n + 1) with hH
  have hHpos : 0 < H := by
    rw [hH]
    unfold ConstructionParams.rShifted
    positivity
  set R := 6 * substepScale p n (ν + 1) - 4 * H with hR
  set M : ℝ := (R + ‖latticePoint z0 - latticePoint z‖ + |R|) / H with hM
  refine (Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈M⌉) ⌈M⌉).finite_toSet.subset ?_
  intro k hk
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hc : cellCenter p n z k ∈ cube (cellCenter p n z k) (2 * H) := by
    refine cmp_mem_cube.mpr fun j => ?_
    rw [sub_self, abs_zero]
    linarith only [hHpos]
  have h : vecEuclideanNorm (cellCenter p n z k - latticePoint z0) < R := hk.1 hc
  have h1 := (abs_apply_le_vecEuclideanNorm _ i).trans h.le
  have he : (cellCenter p n z k - latticePoint z0) i =
      H * (k i : ℝ) - (latticePoint z0 - latticePoint z) i := by
    simp only [cellCenter, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hH,
      latticePoint]
    ring
  rw [he] at h1
  have h2 : |(latticePoint z0 - latticePoint z) i| ≤ ‖latticePoint z0 - latticePoint z‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (latticePoint z0 - latticePoint z) i
  have h3 : |(k i : ℝ)| ≤ M := by
    rw [hM, le_div_iff₀ hHpos]
    have h4 := abs_sub_abs_le_abs_sub (H * (k i : ℝ)) ((latticePoint z0 - latticePoint z) i)
    rw [abs_mul, abs_of_pos hHpos] at h4
    rw [mul_comm]
    linarith only [h1, h2, h4, abs_nonneg R]
  have h5 := abs_le.mp (h3.trans (Int.le_ceil M))
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩

/-- The root balls whose `1.62`-ball meets `U`. -/
@[expose] def cmpRootsIn (p : ConstructionParams d) (st : State d) (U : Set (Vec d)) :
    Set (Label d) :=
  {i ∈ oldRoots p st | (eBall i.center (1.62 * i.radius) ∩ U).Nonempty}

section Roots

variable {p : ConstructionParams d} {st : State d} {H : ℝ}

/-- On `U` the sum over all root balls with weights `λ_i` is the sum over those meeting `U`. -/
theorem cmp_finsum_lam_eq (G : CmpRootGeometry p st H) {U : Set (Vec d)} {I : Finset (Label d)}
    (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st U) {y : Vec d} (hy : y ∈ U) (a : Label d → ℝ) :
    ∑ᶠ i ∈ oldRoots p st, lamAnn p st i y * a i = ∑ i ∈ I, lamAnn p st i y * a i := by
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext i
  refine ⟨fun ⟨hi, hne⟩ => ⟨?_, hne⟩, fun ⟨hi, hne⟩ => ⟨((hI i).mp hi).1, hne⟩⟩
  refine (hI i).mpr ⟨hi, y, ?_, hy⟩
  have h := G.mem_ball_of_lam_ne hi (left_ne_zero_of_mul hne)
  exact h.trans_le (mul_le_mul_of_nonneg_right (by norm_num) (G.radius i hi).1.le)

/-- `Π = 1 - Σ_i λ_i` on `U`. -/
theorem cmp_piAnn_eq (G : CmpRootGeometry p st H) {U : Set (Vec d)} {I : Finset (Label d)}
    (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st U) {y : Vec d} (hy : y ∈ U) :
    piAnn p st y = 1 - ∑ i ∈ I, lamAnn p st i y := by
  have h := cmp_finsum_lam_eq G hI hy fun _ => 1
  simp only [mul_one] at h
  have hu := G.unity y
  rw [h] at hu
  linarith only [hu]

end Roots

/-! ### Classical gradients -/

theorem cmp_cgrad_mul {f g : Vec d → ℝ} {y : Vec d} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    classicalGradient (fun x => f x * g x) y =
      f y • classicalGradient g y + g y • classicalGradient f y := by
  funext j
  change fderiv ℝ (f * g) y (basisVec j) = _
  rw [fderiv_mul hf hg]
  rfl

theorem cmp_cgrad_add {f g : Vec d → ℝ} {y : Vec d} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    classicalGradient (fun x => f x + g x) y =
      classicalGradient f y + classicalGradient g y := by
  funext j
  change fderiv ℝ (f + g) y (basisVec j) = _
  rw [fderiv_add hf hg]
  rfl

theorem cmp_cgrad_sub {f g : Vec d → ℝ} {y : Vec d} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    classicalGradient (fun x => f x - g x) y =
      classicalGradient f y - classicalGradient g y := by
  funext j
  change fderiv ℝ (f - g) y (basisVec j) = _
  rw [fderiv_sub hf hg]
  rfl

theorem cmp_cgrad_sum {ι : Type*} (t : Finset ι) {f : ι → Vec d → ℝ} {y : Vec d}
    (hf : ∀ i ∈ t, DifferentiableAt ℝ (f i) y) :
    classicalGradient (fun x => ∑ i ∈ t, f i x) y = ∑ i ∈ t, classicalGradient (f i) y := by
  funext j
  change fderiv ℝ (fun x => ∑ i ∈ t, f i x) y (basisVec j) = _
  rw [fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
  rfl

/-- The affine function `y ↦ q · (y - c)` has gradient `q`. -/
theorem cmp_hasFDerivAt_dot (q c y : Vec d) :
    HasFDerivAt (fun x : Vec d => vecDot q (x - c))
      (∑ i, q i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y := by
  have h : HasFDerivAt (fun x : Vec d => ∑ i, q i * (x i - c i))
      (∑ i, q i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
      (x := y)).sub_const (c i)).const_mul (q i)
  exact h

theorem cmp_differentiableAt_dot (q c y : Vec d) :
    DifferentiableAt ℝ (fun x : Vec d => vecDot q (x - c)) y :=
  (cmp_hasFDerivAt_dot q c y).differentiableAt

theorem cmp_cgrad_dot (q c y : Vec d) :
    classicalGradient (fun x : Vec d => vecDot q (x - c)) y = q := by
  funext j
  change fderiv ℝ (fun x : Vec d => vecDot q (x - c)) y (basisVec j) = _
  rw [(cmp_hasFDerivAt_dot q c y).fderiv]
  simp [basisVec, Pi.single_apply]

end IsotropicDrift.UpdateCompetitor
