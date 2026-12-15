/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.l_rough_newton
public import IsotropicDrift.Foundations.RoughGradient.Localization
public import PDEFoundation.Ambient.MatrixPerturbation
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra

/-!
# Graph node `l.rough#localize`

Section 6: for `ψ ∈ C_c^∞(B)`, testing the reduced equation
`-∇·c∇u = ∇·F + f̃` in `B`, `c = Id + m`, with `ψ φ`, `φ ∈ C_c^∞(ℝ^d)`, shows that
`w = ψ u ∈ H¹(ℝ^d)` satisfies `-Δw = ∇·(m∇w + G)`, `G = ψF - u c∇ψ - ∇Φ`, where `Φ` is the
Newtonian potential of `h = ψ f̃ - ∇ψ·(F + c∇u)`, so that `-ΔΦ = h`.

`B` may be any open set of finite measure.  `m` is extended by zero outside `B`; only its
boundedness is used here.  `h` is `RoughGradient.cutoffSource`, `ψF - u c∇ψ` is
`RoughGradient.cutoffForcing`, `Φ = Γ * h` is `graphNodeBNewtonPotential h` and `∇Φ` is
`NewtonForms.newtonPotentialDeriv · h`.  The weak form of `-Δw = ∇·H` is
`∫ ∇w·∇φ = -∫ H·∇φ`.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Foundations IsotropicDrift.Foundations.NewtonForms
  IsotropicDrift.Foundations.RoughGradient

variable {d : ℕ}

/-- The Sobolev exponent `2d/(d+2)` lies in `(1, 2)` and its Sobolev conjugate is `2`. -/
theorem graphNodeB_rough_exponent (hd : 3 ≤ d) :
    1 < 2 * (d : ℝ) / (d + 2) ∧ 2 * (d : ℝ) / (d + 2) < 2 ∧ 2 * (d : ℝ) / (d + 2) < d ∧
      (d : ℝ) * (2 * d / (d + 2)) / (d - 2 * d / (d + 2)) = 2 := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h5 : (0 : ℝ) < d + 2 := by linarith only [h3]
  have h2 : 2 * (d : ℝ) / (d + 2) < 2 := by
    rw [div_lt_iff₀ h5]
    linarith only
  refine ⟨?_, h2, h2.trans (by linarith only [h3]), ?_⟩
  · rw [lt_div_iff₀ h5]
    linarith only [h3]
  have hden : (d : ℝ) - 2 * d / (d + 2) = d * d / (d + 2) := by
    field_simp
    ring
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [hden]
  field_simp

private theorem graphNodeB_memLp_exponent_of_support {g : Vec d → ℝ} {p q : ℝ≥0∞}
    {K : Set (Vec d)} (hK : IsCompact K) (hg : MemLp g q volume) (hpq : p ≤ q)
    (hs : ∀ x ∉ K, g x = 0) : MemLp g p volume :=
  hg.mono_exponent_of_measure_support_ne_top hs hK.measure_lt_top.ne hpq

/-- **`l.rough#localize`** (Section 6).  Let `v ∈ H¹(V)` solve
`-∇·((Id + m)∇v) = ∇·F + f` weakly in the open set `V` of finite measure, with `F ∈ L²(V)` and
`f ∈ L^{2d/(d+2)}(V)`, and let `ψ ∈ C_c^∞(V)`.  Put `h = ψ f - ∇ψ·(F + (Id + m)∇v)`.  Then:
`w = ψ v ∈ H¹(ℝ^d)`; `h ∈ L^{2d/(d+2)}(ℝ^d)` has compact support; its Newtonian potential `Φ`
has the weak gradient `∇Φ ∈ L²(ℝ^d)` and `-ΔΦ = h`; and with
`G = ψF - v (Id + m)∇ψ - ∇Φ ∈ L²(ℝ^d)`, `-Δw = ∇·(m∇w + G)` on `ℝ^d`. -/
theorem graphNodeB_l_rough_localize (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V)
    [IsFiniteMeasure (volumeOn V)] {m : Vec d → Mat d} {δ : ℝ}
    (hm : ∀ i j, AEStronglyMeasurable (fun x => m x i j) volume)
    (hδ : ∀ᵐ x ∂volume, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (m x) ξ) ≤ δ * vecEuclideanNorm ξ)
    (v : H1Function V) (ψ : WeakTestFunction V) {F : Vec d → Vec d} {f : Vec d → ℝ}
    (hF : ∀ i, MemLp (fun x => F x i) 2 (volumeOn V))
    (hf : MemLp f (ENNReal.ofReal (2 * (d : ℝ) / (d + 2))) (volumeOn V))
    (heq : ∀ φ : WeakTestFunction V,
      ∫ x in V, vecDot (matVecMul (1 + m x) (v.grad x)) (φ.grad x) =
        -(∫ x in V, vecDot (F x) (φ.grad x)) + ∫ x in V, f x * φ x) :
    let c : Vec d → Mat d := fun x => 1 + m x
    let h := cutoffSource c v ψ F f
    ∃ w : H1Function (univ : Set (Vec d)),
      w.toFun = (fun x => ψ x * v.toFun x) ∧
      w.grad = (fun x i => ψ x * v.grad x i + v.toFun x * ψ.grad x i) ∧
      MemLp h (ENNReal.ofReal (2 * (d : ℝ) / (d + 2))) volume ∧
      HasCompactSupport h ∧
      HasWeakGradientOn univ (graphNodeBNewtonPotential h)
        (fun x i => newtonPotentialDeriv i h x) ∧
      (∀ i, MemLp (newtonPotentialDeriv i h) 2 volume) ∧
      (∀ φ : WeakTestFunction (univ : Set (Vec d)),
        ∫ x, vecDot (fun i => newtonPotentialDeriv i h x) (φ.grad x) = ∫ x, h x * φ x) ∧
      let G : Vec d → Vec d := fun x i =>
        cutoffForcing c v ψ F x i - newtonPotentialDeriv i h x
      (∀ i, MemLp (fun x => G x i) 2 volume) ∧
      ∀ φ : WeakTestFunction (univ : Set (Vec d)),
        ∫ x, vecDot (w.grad x) (φ.grad x) =
          -∫ x, vecDot (matVecMul (m x) (w.grad x) + G x) (φ.grad x) := by
  intro c h
  obtain ⟨hq1, hq2, hqd, hqq⟩ := graphNodeB_rough_exponent hd
  set q : ℝ := 2 * (d : ℝ) / (d + 2) with hqdef
  have hqE : ENNReal.ofReal q ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hq2.le
  have hVm := hV.measurableSet
  obtain ⟨w, hwf, hwg⟩ := exists_h1_cutoff hV v ψ (subset_univ V)
  -- the coefficient
  have hc : ∀ i j, AEStronglyMeasurable (fun x => c x i j) volume := fun i j =>
    aestronglyMeasurable_const.add (hm i j)
  have hpert : ∀ᵐ x ∂(volume : Measure (Vec d)), IsMatrixPerturbationLE δ (c x) 1 := by
    filter_upwards [hδ] with x hx ξ
    rw [show c x - 1 = m x from add_sub_cancel_left _ _]
    exact hx ξ
  -- compact supports
  set K : Set (Vec d) := tsupport ψ.toFun with hKdef
  have hK : IsCompact K := ψ.hasCompactSupport
  have hψ0 : ∀ x ∉ K, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hDψ0 : ∀ x ∉ K, ∀ i, ψ.grad x i = 0 := fun x hx i =>
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ ψ.toFun y (basisVec i))
      fun h => hx (tsupport_fderiv_apply_subset ℝ (basisVec i) h)
  have hDψc (i : Fin d) : Continuous (fun x => ψ.grad x i) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDψs (i : Fin d) : HasCompactSupport (fun x => ψ.grad x i) :=
    ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have hDψt (i : Fin d) : tsupport (fun x => ψ.grad x i) ⊆ V :=
    (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans ψ.tsupport_subset
  have h0 : ∀ x ∉ K, h x = 0 := fun x hx => by
    simp only [h, cutoffSource, hψ0 x hx, zero_mul, hDψ0 x hx, Finset.sum_const_zero, add_zero,
      sub_zero]
  have hhs : HasCompactSupport h := HasCompactSupport.intro hK h0
  -- the flux `c ∇v` is square integrable on `V`
  have hflux (i : Fin d) : MemLp (fun x => matVecMul (c x) (v.grad x) i) 2 (volumeOn V) := by
    have hb : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (c x) ξ) ≤ (1 + |δ|) * vecEuclideanNorm ξ := by
      filter_upwards [hδ] with x hx ξ
      have e : matVecMul (c x) ξ = ξ + matVecMul (m x) ξ := by
        change (1 + m x) *ᵥ ξ = ξ + m x *ᵥ ξ
        rw [add_mulVec, one_mulVec]
      rw [e, add_mul, one_mul]
      exact (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl
        ((hx ξ).trans (mul_le_mul_of_nonneg_right (le_abs_self δ)
          (vecEuclideanNorm_nonneg _))))
    have htop (i j : Fin d) : MemLp (fun x => c x i j) ∞ (volumeOn V) := by
      refine memLp_top_of_bound (hc i j).restrict (1 + |δ|) (ae_restrict_of_ae ?_)
      filter_upwards [hb] with x hx
      rw [Real.norm_eq_abs]
      exact abs_apply_le_of_norm_matVecMul_le hx i j
    exact memLp_finsetSum _ fun j _ => (htop i j).fun_mul (r := 2) (v.gradMemL2 j)
  have h1 : MemLp (fun x => ψ x * f x) (ENNReal.ofReal q) volume :=
    memLp_mul_of_tsupport_subset hVm ψ.contDiff.continuous ψ.hasCompactSupport
      ψ.tsupport_subset hf
  have h2 {g : Vec d → ℝ} (hg : MemLp g 2 (volumeOn V)) (i : Fin d) :
      MemLp (fun x => ψ.grad x i * g x) (ENNReal.ofReal q) volume :=
    graphNodeB_memLp_exponent_of_support (hDψs i)
      (memLp_mul_of_tsupport_subset hVm (hDψc i) (hDψs i) (hDψt i) hg) hqE
      (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := fun x => ψ.grad x i) hx, zero_mul])
  have hh : MemLp h (ENNReal.ofReal q) volume :=
    h1.sub ((memLp_finsetSum _ fun i _ => h2 (hF i) i).add
      (memLp_finsetSum _ fun i _ => h2 (hflux i) i))
  have hhint : Integrable h volume := by
    rw [← memLp_one_iff_integrable]
    exact graphNodeB_memLp_exponent_of_support hK hh (ENNReal.one_le_ofReal.mpr hq1.le) h0
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
  have hs : ∀ y, ρ < ‖y‖ → h y = 0 := fun y hy => h0 y fun hyK => by
    have := hρ hyK
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact absurd this (not_le.mpr hy)
  obtain ⟨-, -, hweak, hpois⟩ := graphNodeB_newtonPotential_weak hd hhint hs
  have hD2 (i : Fin d) : MemLp (newtonPotentialDeriv i h) 2 volume := by
    have := graphNodeB_newtonPotential_grad_memLp hd hq1 hqd hh hhint hs i
    rwa [hqq, ENNReal.ofReal_ofNat] at this
  -- the forcing
  have hforce (i : Fin d) : MemLp (fun x => cutoffForcing c v ψ F x i) 2 volume := by
    have a1 : MemLp (fun x => ψ x * F x i) 2 volume :=
      memLp_mul_of_tsupport_subset hVm ψ.contDiff.continuous ψ.hasCompactSupport
        ψ.tsupport_subset (hF i)
    have a2 : MemLp (fun x => ∑ j, ψ.grad x j * (v.toFun x * c x i j)) 2 volume := by
      refine memLp_finsetSum _ fun j _ =>
        memLp_mul_of_tsupport_subset hVm (hDψc j) (hDψs j) (hDψt j) ?_
      have htop : MemLp (fun x => c x i j) ∞ (volumeOn V) := by
        refine memLp_top_of_bound (hc i j).restrict (1 + |δ|) (ae_restrict_of_ae ?_)
        filter_upwards [hδ] with x hx
        rw [Real.norm_eq_abs]
        refine abs_apply_le_of_norm_matVecMul_le (c := c x) (fun ξ => ?_) i j
        have e : matVecMul (c x) ξ = ξ + matVecMul (m x) ξ := by
          change (1 + m x) *ᵥ ξ = ξ + m x *ᵥ ξ
          rw [add_mulVec, one_mulVec]
        rw [e, add_mul, one_mul]
        exact (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl
          ((hx ξ).trans (mul_le_mul_of_nonneg_right (le_abs_self δ)
            (vecEuclideanNorm_nonneg _))))
      exact v.memL2.mul (r := 2) htop
    refine (a1.sub a2).ae_eq (Eventually.of_forall fun x => ?_)
    change ψ x * F x i - (∑ j, ψ.grad x j * (v.toFun x * c x i j)) =
      ψ x * F x i - v.toFun x * ∑ j, c x i j * ψ.grad x j
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hG (i : Fin d) : MemLp (fun x => cutoffForcing c v ψ F x i -
      newtonPotentialDeriv i h x) 2 volume := (hforce i).sub (hD2 i)
  refine ⟨w, hwf, hwg, hh, hhs, hweak, hD2, fun φ => (hpois φ).2, hG, fun φ => ?_⟩
  have hfint : Integrable f (volumeOn V) :=
    hf.integrable (ENNReal.one_le_ofReal.mpr hq1.le)
  have hcut := integral_cutoff_equation (W := univ) hc hpert v ψ hF hfint heq
    (subset_univ V) w hwg φ
  simp only [Measure.restrict_univ] at hcut
  have htest (i : Fin d) : MemLp (fun x => φ.grad x i) 2 volume := by
    have h : MemLp (fun x => φ.grad x i) 2 (volume.restrict (univ : Set (Vec d))) :=
      φ.memLp_partialDeriv i 2
    rwa [Measure.restrict_univ] at h
  have hdot {X : Vec d → Vec d} (hX : ∀ i, MemLp (fun x => X x i) 2 volume) :
      Integrable (fun x => vecDot (X x) (φ.grad x)) volume :=
    integrable_finsetSum _ fun i _ => (hX i).integrable_mul (htest i)
  have hwgrad (i : Fin d) : MemLp (fun x => w.grad x i) 2 volume := by
    have h : MemLp (fun x => w.grad x i) 2 (volume.restrict (univ : Set (Vec d))) :=
      w.gradMemL2 i
    rwa [Measure.restrict_univ] at h
  have hmw (i : Fin d) : MemLp (fun x => matVecMul (m x) (w.grad x) i) 2 volume := by
    have htop (j : Fin d) : MemLp (fun x => m x i j) ∞ volume := by
      refine memLp_top_of_bound (hm i j) |δ| ?_
      filter_upwards [hδ] with x hx
      rw [Real.norm_eq_abs]
      exact abs_apply_le_of_norm_matVecMul_le (c := m x) (fun ξ => (hx ξ).trans
        (mul_le_mul_of_nonneg_right (le_abs_self δ) (vecEuclideanNorm_nonneg _))) i j
    exact memLp_finsetSum _ fun j _ => (htop j).fun_mul (r := 2) (hwgrad j)
  have e1 : ∫ x, vecDot (matVecMul (c x) (w.grad x)) (φ.grad x) =
      (∫ x, vecDot (w.grad x) (φ.grad x)) +
        ∫ x, vecDot (matVecMul (m x) (w.grad x)) (φ.grad x) := by
    rw [← integral_add (hdot hwgrad) (hdot hmw)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ((1 + m x) *ᵥ w.grad x) ⬝ᵥ φ.grad x =
      w.grad x ⬝ᵥ φ.grad x + (m x *ᵥ w.grad x) ⬝ᵥ φ.grad x
    rw [add_mulVec, one_mulVec, add_dotProduct]
  have e2 : ∫ x, vecDot (matVecMul (m x) (w.grad x) +
        fun i => cutoffForcing c v ψ F x i - newtonPotentialDeriv i h x) (φ.grad x) =
      (∫ x, vecDot (matVecMul (m x) (w.grad x)) (φ.grad x)) +
        ((∫ x, vecDot (cutoffForcing c v ψ F x) (φ.grad x)) -
          ∫ x, vecDot (fun i => newtonPotentialDeriv i h x) (φ.grad x)) := by
    rw [← integral_sub (hdot hforce) (hdot hD2),
      ← integral_add (hdot hmw) (by exact (hdot hforce).sub (hdot hD2))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (m x *ᵥ w.grad x + (cutoffForcing c v ψ F x -
        fun i => newtonPotentialDeriv i h x)) ⬝ᵥ φ.grad x =
      (m x *ᵥ w.grad x) ⬝ᵥ φ.grad x + (cutoffForcing c v ψ F x ⬝ᵥ φ.grad x -
        (fun i => newtonPotentialDeriv i h x) ⬝ᵥ φ.grad x)
    rw [add_dotProduct, sub_dotProduct]
  rw [e2, (hpois φ).2]
  change _ = -(_ + (_ - ∫ x, cutoffSource c v ψ F f x * φ x))
  linarith only [hcut, e1]

end IsotropicDrift.GraphNodesB

end
