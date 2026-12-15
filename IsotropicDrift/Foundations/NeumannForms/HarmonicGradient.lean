/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.Harmonic
public import IsotropicDrift.Foundations.NeumannForms.HarmonicProjection

/-!
# Interior gradient bound for harmonic functions on concentric balls

Section 8 (`p.harmonic`, interior step): a harmonic function `g` on `B(x, 1.55 s)` has
`sup_{B(x, 1.51 s)} |∇g| ≤ C s⁻¹ (⨍_{B(x, 1.55 s)} (g - c)²)^{1/2}` for every constant `c`, with
`C = C(d)`. Since the harmonic projection is `L²`-contractive and fixes constants, the same bound
holds for `g` the projection of any `H ∈ L²(B(x, 1.55 s))`, with `H - c` on the right.
-/

@[expose] public section

open MeasureTheory PDE

namespace IsotropicDrift.Foundations.NeumannForms

variable {d : ℕ}

private theorem coordDeriv_sub_const (v : Vec d → ℝ) (c : ℝ) (i : Fin d) :
    euclideanCoordDeriv i (fun y => v y - c) = euclideanCoordDeriv i v := by
  funext y
  simp [euclideanCoordDeriv, fderiv_sub_const]

private theorem laplacian_sub_const (v : Vec d → ℝ) (c : ℝ) :
    euclideanCoordLaplacian (fun y => v y - c) = euclideanCoordLaplacian v := by
  funext y
  simp [euclideanCoordLaplacian, euclideanCoordSecondDeriv, coordDeriv_sub_const]

/-- The gradient bound at a point with a certified interior ball. -/
theorem vecEuclideanNorm_gradient_le_of_buffer (hd : 0 < d) {v : Vec d → ℝ} {c y : Vec d}
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hsub : euclideanBall y ρ ⊆ euclideanBall c R)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall c R))
    (hharm : ∀ z ∈ euclideanBall c R, euclideanCoordLaplacian v z = 0)
    (hL2 : IntegrableOn (fun z => v z ^ 2) (euclideanBall c R)) :
    vecEuclideanNorm (fun i => euclideanCoordDeriv i v y) ≤
      Real.sqrt d * ((4 * harmonicKernelDerivConst d / ρ) *
        ((2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ d * ((R / ρ) ^ d *
          integralAverage (euclideanBall c R) (fun z => v z ^ 2))))) := by
  have hs : 0 ≤ (2 : ℝ) ^ d := by positivity
  set B := (4 * harmonicKernelDerivConst d / ρ) *
    ((2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ d * ((R / ρ) ^ d *
      integralAverage (euclideanBall c R) (fun z => v z ^ 2)))) with hBdef
  have hK := harmonicKernelDerivConst_nonneg (d := d)
  have hB : 0 ≤ B := by
    have : 0 ≤ integralAverage (euclideanBall c R) (fun z => v z ^ 2) :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall fun _ => sq_nonneg _))
    positivity
  have hnorm : ‖((fun i => euclideanCoordDeriv i v y) : Vec d)‖ ≤ B := by
    rw [pi_norm_le_iff_of_nonneg hB]
    intro i
    simpa only [Real.norm_eq_abs, iteratedCoordDeriv, Nat.cast_one, mul_one, pow_one, B]
      using Scaling.abs_iteratedCoordDeriv_le_of_buffer hd hR hρ hsub hv hharm hL2 1 le_rfl
        (fun _ => i)
  exact (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
    (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

/-- Interior gradient bound of `p.harmonic` for a harmonic function on `B(x, 1.55 s)`:
`sup_{B(x, 1.51 s)} |∇g| ≤ C s⁻¹ (⨍_{B(x, 1.55 s)} (g - c)²)^{1/2}`, `C = C(d)`. -/
theorem exists_harmonic_gradient_bound (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) {s : ℝ}, 0 < s → ∀ (g : Vec d → ℝ) (c : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) g (euclideanBall x (155 / 100 * s)) →
      (∀ z ∈ euclideanBall x (155 / 100 * s), euclideanCoordLaplacian g z = 0) →
      MemLp g 2 (volumeOn (euclideanBall x (155 / 100 * s))) →
      ∀ y ∈ euclideanBall x (151 / 100 * s),
        vecEuclideanNorm (fun i => euclideanCoordDeriv i g y) ≤ C / s *
          Real.sqrt (integralAverage (euclideanBall x (155 / 100 * s)) (fun z => (g z - c) ^ 2)) := by
  have hK := harmonicKernelDerivConst_nonneg (d := d)
  set A : ℝ := Real.sqrt d * ((4 * harmonicKernelDerivConst d / (4 / 100)) *
    ((2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ d * (155 / 4) ^ d))) with hA
  refine ⟨A + 1, by positivity, fun x s hs g c hg hh hL y hy => ?_⟩
  have hR : 0 < 155 / 100 * s := by positivity
  have hρ : 0 < 4 / 100 * s := by positivity
  have hyn := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy
  have hsub : euclideanBall y (4 / 100 * s) ⊆ euclideanBall x (155 / 100 * s) :=
    euclideanBall_subset_of_center_norm_add_le hρ hR (by linarith)
  have : IsFiniteMeasure (volumeOn (euclideanBall x (155 / 100 * s))) :=
    (isOpenBoundedConvexDomain_euclideanBall x hR).isBoundedDomain.isFiniteMeasure_volumeOn
  have hL2 : IntegrableOn (fun z => (g z - c) ^ 2) (euclideanBall x (155 / 100 * s)) :=
    (hL.sub (memLp_const c)).integrable_sq
  have key := vecEuclideanNorm_gradient_le_of_buffer hd hR hρ hsub (hg.sub contDiffOn_const)
    (fun z hz => by rw [laplacian_sub_const]; exact hh z hz) hL2
  simp only [coordDeriv_sub_const] at key
  set m := integralAverage (euclideanBall x (155 / 100 * s)) (fun z => (g z - c) ^ 2) with hm
  have e1 : 155 / 100 * s / (4 / 100 * s) = 155 / 4 := by field_simp
  have e2 : 4 * harmonicKernelDerivConst d / (4 / 100 * s) =
      (4 * harmonicKernelDerivConst d / (4 / 100)) / s := by field_simp
  have e3 : Real.sqrt ((2 : ℝ) ^ d * ((155 / 4 : ℝ) ^ d * m)) =
      Real.sqrt ((2 : ℝ) ^ d * (155 / 4) ^ d) * Real.sqrt m := by
    rw [← Real.sqrt_mul (by positivity), mul_assoc]
  rw [e1, e2, e3] at key
  have hmn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := by positivity
  calc _ ≤ _ := key
    _ = A / s * Real.sqrt m := by rw [hA]; ring
    _ ≤ (A + 1) / s * Real.sqrt m := by gcongr; linarith

private theorem integral_sq_eq_norm_sq {x : Vec d} {r : ℝ} (u : L2Ball x r) (w : Vec d → ℝ)
    (hw : u =ᵐ[volumeOn (euclideanBall x r)] w) :
    ∫ y in euclideanBall x r, w y ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_L2Ball]
  exact integral_congr_ae (hw.mono fun y hy => by simp only [hy, sq])

private theorem laplacian_const (c : ℝ) :
    euclideanCoordLaplacian (fun _ : Vec d => c) = 0 := by
  have h : ∀ i, euclideanCoordDeriv i (fun _ : Vec d => c) = 0 := fun i => by
    funext y; simp [euclideanCoordDeriv]
  funext y
  simp [euclideanCoordLaplacian, euclideanCoordSecondDeriv, h]

private theorem integral_sq_sub_projection_le (hd : 0 < d) {x : Vec d} {R : ℝ} (hR : 0 < R)
    (f : L2Ball x R) (c : ℝ) (g : Vec d → ℝ)
    (hae : harmonicProjection x R f =ᵐ[volumeOn (euclideanBall x R)] g) :
    ∫ z in euclideanBall x R, (g z - c) ^ 2 ≤ ∫ z in euclideanBall x R, (f z - c) ^ 2 := by
  have : IsFiniteMeasure (volumeOn (euclideanBall x R)) :=
    (isOpenBoundedConvexDomain_euclideanBall x hR).isBoundedDomain.isFiniteMeasure_volumeOn
  let cL : L2Ball x R := (memLp_const c).toLp (fun _ => c)
  have hcL : cL ∈ harmonicL2 x R :=
    (mem_harmonicL2_iff hd hR cL).mpr ⟨fun _ => c, contDiffOn_const, fun z _ => by
      rw [laplacian_const]; rfl, MemLp.coeFn_toLp _⟩
  have hproj : harmonicProjection x R f - cL = (harmonicL2 x R).starProjection (f - cL) := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hcL]; rfl
  have h1 : ∫ z in euclideanBall x R, (g z - c) ^ 2 = ‖harmonicProjection x R f - cL‖ ^ 2 := by
    refine integral_sq_eq_norm_sq _ _ ?_
    filter_upwards [Lp.coeFn_sub (harmonicProjection x R f) cL, hae,
      MemLp.coeFn_toLp (memLp_const c)] with z h1 h2 h3
    have h3' : (cL : Vec d → ℝ) z = c := h3
    rw [h1, Pi.sub_apply, h2, h3']
  have h2 : ∫ z in euclideanBall x R, (f z - c) ^ 2 = ‖f - cL‖ ^ 2 := by
    refine integral_sq_eq_norm_sq _ _ ?_
    filter_upwards [Lp.coeFn_sub f cL, MemLp.coeFn_toLp (memLp_const c)] with z h1 h3
    have h3' : (cL : Vec d → ℝ) z = c := h3
    rw [h1, Pi.sub_apply, h3']
  rw [h1, h2, hproj]
  gcongr
  exact Submodule.norm_starProjection_apply_le _ _

/-- Interior gradient bound for the harmonic projection `g` of `f ∈ L²(B(x, 1.55 s))`:
`sup_{B(x, 1.51 s)} |∇g| ≤ C s⁻¹ (⨍_{B(x, 1.55 s)} (f - c)²)^{1/2}` for every constant `c`. -/
theorem exists_harmonicProjection_gradient_bound (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) {s : ℝ}, 0 < s → ∀ (f : L2Ball x (155 / 100 * s)) (c : ℝ),
      ∃ g : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g (euclideanBall x (155 / 100 * s)) ∧
        (∀ z ∈ euclideanBall x (155 / 100 * s), euclideanCoordLaplacian g z = 0) ∧
        harmonicProjection x (155 / 100 * s) f =ᵐ[volumeOn (euclideanBall x (155 / 100 * s))] g ∧
        ∀ y ∈ euclideanBall x (151 / 100 * s),
          vecEuclideanNorm (fun i => euclideanCoordDeriv i g y) ≤ C / s *
            Real.sqrt (integralAverage (euclideanBall x (155 / 100 * s))
              (fun z => (f z - c) ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := exists_harmonic_gradient_bound hd
  refine ⟨C, hC, fun x s hs f c => ?_⟩
  have hR : 0 < 155 / 100 * s := by positivity
  have : IsFiniteMeasure (volumeOn (euclideanBall x (155 / 100 * s))) :=
    (isOpenBoundedConvexDomain_euclideanBall x hR).isBoundedDomain.isFiniteMeasure_volumeOn
  obtain ⟨g, hg, hh, hae⟩ := (mem_harmonicL2_iff hd hR _).mp
    (Submodule.starProjection_apply_mem (harmonicL2 x (155 / 100 * s)) f)
  have hae' : harmonicProjection x (155 / 100 * s) f =ᵐ[volumeOn (euclideanBall x (155 / 100 * s))] g :=
    hae
  refine ⟨g, hg, hh, hae', fun y hy => ?_⟩
  have hgL : MemLp g 2 (volumeOn (euclideanBall x (155 / 100 * s))) :=
    (Lp.memLp (harmonicProjection x (155 / 100 * s) f)).ae_eq hae'
  refine (hbd x hs g c hg hh hgL y hy).trans ?_
  unfold integralAverage
  have := integral_sq_sub_projection_le hd hR f c g hae'
  gcongr

end IsotropicDrift.Foundations.NeumannForms
