/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.SmoothBoxCollar
public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.W1p.ConvexApprox.Density
import PDEFoundation.Measure.LpTendsto
import PDEFoundation.Euler.L2Limit

/-!
# The Sobolev face-slab estimates

For p.local.affine#value-duality (Section 18 of an earlier version), the full-box
gradient bound passes through convex approximation. The zero-face
estimate uses the compactly supported approximation of the dual test.
-/

public section

namespace IsotropicDrift.Foundations.Strips

open PDE MeasureTheory Filter Set
open scoped Topology ENNReal

variable {n : ℕ}

/-- The part of a cube with a shortened normal interval in coordinate i.
The other coordinates retain their full cube intervals. -/
@[expose] def cubeNormalSlab (x₀ : Vec (n + 1)) (R : ℝ) (i : Fin (n + 1)) (c e : ℝ) :
    Set (Vec (n + 1)) :=
  normalBox i (fun j => x₀ (i.succAbove j) - R / 2)
    (fun j => x₀ (i.succAbove j) + R / 2) c e

/-- The complete normal interval produces the original cube. -/
theorem cubeNormalSlab_full (x₀ : Vec (n + 1)) (R : ℝ) (i : Fin (n + 1)) :
    cubeNormalSlab x₀ R i (x₀ i - R / 2) (x₀ i + R / 2) = cube x₀ R := by
  ext x
  simp only [cubeNormalSlab, normalBox, cube, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
  constructor
  · rintro ⟨hi, he⟩ j
    obtain rfl | ⟨k, rfl⟩ := i.eq_self_or_eq_succAbove j
    · exact hi
    · exact he k
  · exact fun h => ⟨h i, fun j => h (i.succAbove j)⟩

/-- A normal subinterval inside the full cube interval defines a subset
of the cube. -/
theorem cubeNormalSlab_subset {x₀ : Vec (n + 1)} {R c e : ℝ} {i : Fin (n + 1)}
    (hc : x₀ i - R / 2 ≤ c) (he : e ≤ x₀ i + R / 2) :
    cubeNormalSlab x₀ R i c e ⊆ cube x₀ R := by
  rw [← cubeNormalSlab_full x₀ R i]
  exact normalBox_mono hc he

private theorem integral_sq_tendsto_restrict {d : ℕ} {U S : Set (Vec d)}
    (hSU : S ⊆ U) {f : Vec d → ℝ} {F : ℕ → Vec d → ℝ}
    (hf : MemL2On U f) (hF : ∀ k, MemL2On U (F k))
    (h : Tendsto (fun k => eLpNorm (F k - f) 2 (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in S, F k x ^ 2) atTop (𝓝 (∫ x in S, f x ^ 2)) := by
  have hm : volumeOn S ≤ volumeOn U := Measure.restrict_mono hSU le_rfl
  have hfS := hf.mono_measure hm
  have hFS (k : ℕ) := (hF k).mono_measure hm
  have hL := tendsto_eLpNorm_of_tendsto_sub (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun k => (hFS k).aestronglyMeasurable) hfS.aestronglyMeasurable hfS.eLpNorm_ne_top
    (tendsto_const_nhds.squeeze h (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hm))
  have hL' := (ENNReal.continuousAt_toReal hfS.eLpNorm_ne_top).tendsto.comp hL
  convert hL'.pow 2 using 1
  · funext k
    exact (toReal_eLpNorm_two_sq_eq_integral_sq (hFS k)).symm
  · exact congrArg nhds (toReal_eLpNorm_two_sq_eq_integral_sq hfS).symm

private theorem smooth_memL2_cube {x₀ : Vec (n + 1)} {R : ℝ}
    {f : Vec (n + 1) → ℝ} (hf : ContDiff ℝ 1 f) :
    MemL2On (cube x₀ R) f ∧
      ∀ i, MemL2On (cube x₀ R) (fun x => classicalGradient f x i) := by
  let i₀ : Fin (n + 1) := 0
  have h (g : Vec (n + 1) → ℝ) (hg : Continuous g) : MemL2On (cube x₀ R) g := by
    rw [← cubeNormalSlab_full x₀ R i₀]
    exact memL2On_normalBox_of_continuous hg _ _ _ _ _
  refine ⟨h _ hf.continuous, fun i => h _ ?_⟩
  simp only [classicalGradient_apply]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The first collar estimate on a single face-normal slab for an H¹
field. For a gradient coordinate, its normal derivative is the
corresponding Hessian entry. -/
theorem integral_sq_cubeNormalSlab_le {x₀ : Vec (n + 1)} {R c e : ℝ} (hR : 0 < R)
    (i : Fin (n + 1)) (hc : x₀ i - R / 2 ≤ c) (hce : c ≤ e) (he : e ≤ x₀ i + R / 2)
    (u : H1Function (cube x₀ R)) :
    (∫ x in cubeNormalSlab x₀ R i c e, u x ^ 2) ≤
      (e - c) * (R⁻¹ * (∫ x in cube x₀ R, u x ^ 2) +
        2 * (Real.sqrt (∫ x in cube x₀ R, u x ^ 2) *
          Real.sqrt (∫ x in cube x₀ R, (u.grad x i) ^ 2))) := by
  let Q := cube x₀ R
  let S := cubeNormalSlab x₀ R i c e
  let lo : Vec (n + 1) := fun j => x₀ j - R / 2
  have hQ : IsOpenBoundedConvexDomain Q := PoincareForms.isOpenBoundedConvexDomain_cube x₀ R
  have hr : 0 < R / 4 := by positivity
  have hball : Metric.closedBall x₀ (R / 4) ⊆ Q := by
    intro x hx
    change x ∈ cube x₀ R
    intro j _
    have hnorm : ‖x - x₀‖ ≤ R / 4 := by
      simpa only [← dist_eq_norm] using Metric.mem_closedBall.mp hx
    have h := (norm_le_pi_norm (x - x₀) j).trans hnorm
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h
    exact ⟨by linarith only [h.1, hR], by linarith only [h.2, hR]⟩
  let f (k : ℕ) := W1pFunction.convexApproxSmoothW1p hQ
    (by norm_num) u.toW1pFunction x₀ hr k
  have hf (k : ℕ) : ContDiff ℝ 1 (f k).toFun :=
    (W1pFunction.contDiff_convexApproxSmoothW1p_toFun hQ
      (by norm_num) u.toW1pFunction x₀ hr k).of_le (by simp)
  have hv := W1pFunction.tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub
    hQ (by norm_num) (by norm_num) u.toW1pFunction hball hr
  have hg := W1pFunction.tendsto_convexApproxSmoothW1p_grad_coord_eLpNorm_sub
    hQ (by norm_num) (by norm_num) u.toW1pFunction hball hr i
  have hs := cubeNormalSlab_subset hc he
  have hSlim := integral_sq_tendsto_restrict hs u.memL2 (fun k => (f k).memLp) hv
  have hQlim := integral_sq_tendsto_restrict (subset_refl Q) u.memL2 (fun k => (f k).memLp) hv
  have hGlim := integral_sq_tendsto_restrict (subset_refl Q) (u.gradMemL2 i)
    (fun k => (f k).grad_memLp i) hg
  refine le_of_tendsto_of_tendsto' hSlim
    (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hQlim).add
      (tendsto_const_nhds.mul (hQlim.sqrt.mul hGlim.sqrt)))) ?_
  intro k
  have h := setIntegral_normalBox_collar_sq_le i
    (fun j => lo (i.succAbove j)) (fun j => x₀ (i.succAbove j) + R / 2)
    (show lo i < x₀ i + R / 2 from by dsimp [lo]; linarith only [hR])
    hc hce he (hf k)
  change (∫ x in S, (f k).toFun x ^ 2) ≤
    (e - c) * (((x₀ i + R / 2 - (x₀ i - R / 2))⁻¹ *
      (∫ x in cubeNormalSlab x₀ R i (x₀ i - R / 2) (x₀ i + R / 2), (f k).toFun x ^ 2)) +
      2 * ∫ x in cubeNormalSlab x₀ R i (x₀ i - R / 2) (x₀ i + R / 2),
        |(f k).toFun x * classicalGradient (f k).toFun x i|) at h
  rw [cubeNormalSlab_full, show x₀ i + R / 2 - (x₀ i - R / 2) = R by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ two_pos.le)) (sub_nonneg.mpr hce))
  obtain ⟨hv, hg⟩ := smooth_memL2_cube (R := R) (x₀ := x₀) (hf k)
  have hcs := (le_abs_self _).trans (abs_integral_mul_le_eLpNorm_two (hv.norm) (hg i).norm)
  change _ ≤ Real.sqrt (∫ x in cube x₀ R, (f k).toFun x ^ 2) *
    Real.sqrt (∫ x in cube x₀ R, classicalGradient (f k).toFun x i ^ 2)
  rw [← toReal_eLpNorm_two_sq_eq_integral_sq hv, ← toReal_eLpNorm_two_sq_eq_integral_sq (hg i),
    Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [eLpNorm_norm _ hv.aestronglyMeasurable, eLpNorm_norm _ (hg i).aestronglyMeasurable] at hcs
  simpa only [Real.norm_eq_abs, ← abs_mul] using hcs

/-- The zero-trace collar estimate on a slab touching either true
face. The gradient integral on the right is over the same slab. -/
theorem integral_sq_cubeNormalSlab_le_of_zeroTrace {x₀ : Vec (n + 1)} {R c e : ℝ}
    (hR : 0 < R) (i : Fin (n + 1)) (hc : x₀ i - R / 2 ≤ c) (hce : c ≤ e)
    (he : e ≤ x₀ i + R / 2) (hface : c = x₀ i - R / 2 ∨ e = x₀ i + R / 2)
    (u : H10Function (cube x₀ R)) :
    (∫ x in cubeNormalSlab x₀ R i c e, u.toFun x ^ 2) ≤
      (e - c) ^ 2 * ∫ x in cubeNormalSlab x₀ R i c e, (u.grad x i) ^ 2 := by
  let S := cubeNormalSlab x₀ R i c e
  have hs := cubeNormalSlab_subset hc he
  have hf (k : ℕ) : ContDiff ℝ 1 (u.approx k) := (u.approx_smooth k).of_le (by simp)
  have hdata (k : ℕ) := smooth_memL2_cube (R := R) (x₀ := x₀) (hf k)
  have hv := integral_sq_tendsto_restrict hs u.toH1Function.memL2
    (fun k => (hdata k).1) u.tendsto_approx
  have hg := integral_sq_tendsto_restrict hs (u.toH1Function.gradMemL2 i)
    (fun k => (hdata k).2 i) (u.tendsto_approx_grad i)
  refine le_of_tendsto_of_tendsto' hv (tendsto_const_nhds.mul hg) ?_
  intro k
  have hnot (t : ℝ) (z : Vec n) (ht : t = x₀ i - R / 2 ∨ t = x₀ i + R / 2) :
      u.approx k (i.insertNth t z) = 0 := by
    by_contra h
    have hx := u.approx_support_subset k (subset_tsupport _ h)
    have hxi := hx i (mem_univ _)
    simp only [Fin.insertNth_apply_same] at hxi
    exact ht.elim (fun heq => (ne_of_gt hxi.1) heq) (fun heq => hxi.2.ne heq)
  exact setIntegral_normalBox_endpoint_sq_le i
    (fun j => x₀ (i.succAbove j) - R / 2) (fun j => x₀ (i.succAbove j) + R / 2)
    (by linarith only [hR]) hc hce he (hf k) (fun z _ =>
      hface.elim (fun h => Or.inl (hnot c z (Or.inl h)))
        (fun h => Or.inr (hnot e z (Or.inr h))))

end IsotropicDrift.Foundations.Strips
