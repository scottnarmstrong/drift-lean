/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.MeasFields.DriftSolutions
import IsotropicDrift.Foundations.MeasFields.Transform
import IsotropicDrift.Foundations.PatchA.Flux
import IsotropicDrift.Foundations.PatchB.Linear
import PDEFoundation.Sobolev.H1.Mean
import IsotropicDrift.Foundations.Scaling.Affine
import IsotropicDrift.Foundations.Bogovskii.ZeroBoundaryScale
import IsotropicDrift.Foundations.UnitCore.CoefficientExtension
import IsotropicDrift.Proofs.UpdateMeasGeometry.Averages
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The nonlinear solve of `l.patch`(b) is a measurable random field

For random data `(c, 𝐯)` the solution `u ∈ 1 + H¹₀(B)` of `-∇·(𝐜ᵗ∇u + u 1_C 𝐯) = 0` on a random
ball `B = B_{r(ω)}(x₀(ω))` (Section 11) has, together with its gradient, jointly
measurable versions, cut off to `B`.  No smallness of `𝐯` is needed: the equation is pulled back
affinely to the unit ball, where it is the adjoint rough-drift problem with unit boundary values,
whose solution map is measurable (`hasMeasVersion_adjointSol`; its uniqueness is part of that
theorem).
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations
  IsotropicDrift.Foundations.MeasFields PDE
open scoped ENNReal Pointwise

namespace IsotropicDrift.Proofs.UpdateMeasPatch

open RoughDrift Scaling

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem pullback_dot_smul (t : ℝ) (x y : Vec d) :
    vecDot (t • x) y = t * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem pullback_dot_add (x y z : Vec d) :
    vecDot (x + y) z = vecDot x z + vecDot y z := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem pullback_mat_smul (A : Mat d) (t : ℝ) (x : Vec d) :
    matVecMul A (t • x) = t • matVecMul A x := by
  funext i
  simp only [matVecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The affine map `y ↦ x₀ + r y` pushes the volume of the unit ball to a multiple of the volume
of `B_r(x₀)`. -/
private theorem map_affine_unitBall (x₀ : Vec d) {r : ℝ} (hr : 0 < r) :
    Measure.map (fun y : Vec d => x₀ + r • y) (volume.restrict (eBall (0 : Vec d) 1)) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ (Vec d))⁻¹| • volume.restrict (eBall x₀ r) := by
  have hm : Measurable fun y : Vec d => x₀ + r • y :=
    (measurable_const_add x₀).comp (measurable_const_smul r)
  have hmap : Measure.map (fun y : Vec d => x₀ + r • y) volume =
      ENNReal.ofReal |(r ^ Module.finrank ℝ (Vec d))⁻¹| • volume := by
    have hcomp : (fun y : Vec d => x₀ + r • y) = (fun y => x₀ + y) ∘ fun y => r • y := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul r),
      Measure.map_addHaar_smul volume hr.ne', Measure.map_smul,
      (measurePreserving_add_left volume x₀).map_eq]
    exact (measurable_const_add x₀).aemeasurable
  have hpre : (fun y : Vec d => x₀ + r • y) ⁻¹' eBall x₀ r = eBall (0 : Vec d) 1 := by
    ext y
    change vecEuclideanNorm (x₀ + r • y - x₀) < r ↔ vecEuclideanNorm (y - 0) < 1
    rw [add_sub_cancel_left, sub_zero, vecEuclideanNorm_smul, abs_of_pos hr]
    exact mul_lt_iff_lt_one_right hr
  have hB : MeasurableSet (eBall x₀ r) :=
    (isOpen_lt (show Continuous fun x : Vec d => vecEuclideanNorm (x - x₀) by
      unfold vecEuclideanNorm vecNormSq vecDot
      fun_prop) continuous_const).measurableSet
  rw [← hpre, ← Measure.restrict_map hm hB, hmap, Measure.restrict_smul]

private theorem quasi_affine_unitBall (x₀ : Vec d) {r : ℝ} (hr : 0 < r) :
    Measure.QuasiMeasurePreserving (fun y : Vec d => x₀ + r • y)
      (volume.restrict (eBall (0 : Vec d) 1)) (volume.restrict (eBall x₀ r)) := by
  refine ⟨(measurable_const_add x₀).comp (measurable_const_smul r), ?_⟩
  rw [map_affine_unitBall x₀ hr]
  exact Measure.smul_absolutelyContinuous

/-- The integral over the unit ball of a pulled back function. -/
private theorem integral_affine_unitBall (x₀ : Vec d) {r : ℝ} (hr : 0 < r) {f : Vec d → ℝ}
    (hf : IntegrableOn f (eBall x₀ r) volume) :
    IntegrableOn (fun y => f (x₀ + r • y)) (eBall (0 : Vec d) 1) volume ∧
      ∫ y in eBall (0 : Vec d) 1, f (x₀ + r • y) =
        (ENNReal.ofReal |(r ^ Module.finrank ℝ (Vec d))⁻¹|).toReal *
          ∫ x in eBall x₀ r, f x := by
  have hm : Measurable fun y : Vec d => x₀ + r • y :=
    (measurable_const_add x₀).comp (measurable_const_smul r)
  have hint : Integrable f (Measure.map (fun y : Vec d => x₀ + r • y)
      (volume.restrict (eBall (0 : Vec d) 1))) := by
    rw [map_affine_unitBall x₀ hr]
    exact Integrable.smul_measure hf ENNReal.ofReal_ne_top
  refine ⟨hint.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable hint.aestronglyMeasurable, map_affine_unitBall x₀ hr,
    integral_smul_measure, smul_eq_mul]

/-- Coercivity and boundedness are preserved by the affine pull-back. -/
private theorem isBoundedCoercive_affine {x₀ : Vec d} {r : ℝ} (hr : 0 < r)
    {a : Vec d → Mat d} {μ M : ℝ} (ha : IsBoundedCoercive a (eBall x₀ r) μ M) :
    IsBoundedCoercive (fun y => a (x₀ + r • y)) (eBall (0 : Vec d) 1) μ M := by
  have hq := quasi_affine_unitBall x₀ hr
  exact
    { meas := fun i j => (ha.meas i j).comp_quasiMeasurePreserving hq
      bound_nonneg := ha.bound_nonneg
      bound := hq.ae ha.bound
      coercive := hq.ae ha.coercive }

/-- An `L^p` function on the whole space pulls back to an `L^p` function on the unit ball. -/
private theorem memLp_affine_unitBall (x₀ : Vec d) {r : ℝ} (hr : 0 < r) {q : ℝ≥0∞}
    {g : Vec d → ℝ} (hg : MemLp g q volume) :
    MemLp (fun y => g (x₀ + r • y)) q (volume.restrict (eBall (0 : Vec d) 1)) := by
  have hm : Measurable fun y : Vec d => x₀ + r • y :=
    (measurable_const_add x₀).comp (measurable_const_smul r)
  have h : MemLp g q (Measure.map (fun y : Vec d => x₀ + r • y)
      (volume.restrict (eBall (0 : Vec d) 1))) := by
    rw [map_affine_unitBall x₀ hr]
    exact (hg.mono_measure Measure.restrict_le_self).smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map hm.aemeasurable

private theorem h10_cast_apply {U V : Set (Vec d)} (h : U = V) (w : H10Function U) :
    (h ▸ w : H10Function V).toH1Function.toFun = w.toH1Function.toFun ∧
      (h ▸ w : H10Function V).toH1Function.grad = w.toH1Function.grad := by
  subst h
  exact ⟨rfl, rfl⟩

/-- **The pull-back of one solution** to the unit ball: it is the adjoint rough-drift solution with
unit boundary values, for the pulled back coefficient and the drift `r 1_C 𝐯 (x₀ + r ·)`. -/
private theorem exists_pullback {x₀ : Vec d} {r : ℝ} (hr : 0 < r)
    {c : Vec d → Mat d} {v : Vec d → Vec d} {C : Set (Vec d)} {μ M : ℝ}
    (hcoef : IsBoundedCoercive (fun x => (c x).transpose) (eBall x₀ r) μ M)
    {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hsol : IsDirichletSolution (eBall x₀ r) (fun x => (c x).transpose)
      (vecIndicator C (fun x => u x • v x)) (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du) :
    ∃ U : H1Function (eBall (0 : Vec d) 1),
      (∃ w : H10Function (eBall (0 : Vec d) 1),
        (∀ᵐ y ∂volumeOn (eBall (0 : Vec d) 1), U.toFun y - 1 = w.toH1Function.toFun y) ∧
          ∀ᵐ y ∂volumeOn (eBall (0 : Vec d) 1), U.grad y = w.toH1Function.grad y) ∧
      IsWeakAdjointSol (fun y => c (x₀ + r • y))
        (fun y => r • vecIndicator C v (x₀ + r • y)) (eBall (0 : Vec d) 1) U ∧
      (∀ᵐ y ∂volume.restrict (eBall (0 : Vec d) 1), U.toFun y = u (x₀ + r • y)) ∧
      (∀ᵐ y ∂volume.restrict (eBall (0 : Vec d) 1), U.grad y = r • Du (x₀ + r • y)) := by
  set B := eBall x₀ r with hB
  set U₁ := eBall (0 : Vec d) 1 with hU₁
  have hq := quasi_affine_unitBall x₀ hr
  have hBopen : IsOpen B := isOpen_lt (show Continuous fun x : Vec d =>
    vecEuclideanNorm (x - x₀) by
      unfold vecEuclideanNorm vecNormSq vecDot
      fun_prop) continuous_const
  have hU₁b : Bornology.IsBounded U₁ := Foundations.PatchA.isBounded_eBall _ _
  have : IsFiniteMeasure (volumeOn U₁) :=
    isFiniteMeasure_restrict.2 hU₁b.measure_lt_top.ne
  -- the zero-trace part of `u`
  obtain ⟨w, hw1, hw2⟩ := PatchB.exists_h10_of_isW10pIn hsol.2.2.2.2.2.2.1
  have hball : ∀ (c₀ : Vec d) {s : ℝ}, 0 < s → eBall c₀ s = euclideanBall c₀ s := fun c₀ s hs =>
    Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt hs).symm
  have hBaff : B = affineDomain x₀ r U₁ := by
    rw [hB, hU₁, hball x₀ hr, hball 0 one_pos, affineDomain_ball x₀ 0 hr one_pos, smul_zero,
      zero_add, mul_one]
  have hinv : translateSet (-(r⁻¹ • x₀)) (r⁻¹ • B) = U₁ := by
    change affineDomain (-(r⁻¹ • x₀)) r⁻¹ B = U₁
    rw [hBaff]
    exact affineDomain_inverse U₁ x₀ hr
  set W : H10Function U₁ := hinv ▸ Bogovskii.affineH10 w (-(r⁻¹ • x₀)) (inv_pos.2 hr) with hW
  have harg : ∀ y : Vec d, (r⁻¹)⁻¹ • (y - -(r⁻¹ • x₀)) = x₀ + r • y := by
    intro y
    rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne', add_comm]
  have hWf : ∀ y, W.toH1Function.toFun y = r⁻¹ * w.toH1Function.toFun (x₀ + r • y) := by
    intro y
    rw [hW, (h10_cast_apply hinv _).1]
    change r⁻¹ * w.toH1Function.toFun ((r⁻¹)⁻¹ • (y - -(r⁻¹ • x₀))) = _
    rw [harg]
  have hWg : ∀ y, W.toH1Function.grad y = w.toH1Function.grad (x₀ + r • y) := by
    intro y
    rw [hW, (h10_cast_apply hinv _).2]
    change w.toH1Function.grad ((r⁻¹)⁻¹ • (y - -(r⁻¹ • x₀))) = _
    rw [harg]
  have hWW : IsW10pIn 2 U₁ W.toH1Function.toFun W.toH1Function.grad :=
    ⟨W.toH1Function.toW1pFunction, W.hasSupportedSmoothApproximation,
      Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
  obtain ⟨Z, hZf0, hZg0⟩ := PatchB.exists_h10_of_isW10pIn (PatchB.isW10pIn_comb hWW hWW (r - 1))
  have hZf : ∀ᵐ y ∂volume.restrict U₁,
      Z.toH1Function.toFun y = w.toH1Function.toFun (x₀ + r • y) := by
    filter_upwards [hZf0] with y hy
    rw [hy, hWf]
    field_simp
    ring
  have hZg : ∀ᵐ y ∂volume.restrict U₁,
      Z.toH1Function.grad y = r • w.toH1Function.grad (x₀ + r • y) := by
    filter_upwards [hZg0] with y hy
    rw [hy, hWg, sub_smul, one_smul, add_sub_cancel]
  set V : H1Function U₁ := H1Function.const 1 + Z.toH1Function with hV
  have hVf : ∀ y, V.toFun y = 1 + Z.toH1Function.toFun y := fun _ => rfl
  have hVg : ∀ y, V.grad y = Z.toH1Function.grad y := fun y => by
    change (0 : Vec d) + Z.toH1Function.grad y = _
    rw [zero_add]
  have haeu : ∀ᵐ y ∂volume.restrict U₁, V.toFun y = u (x₀ + r • y) := by
    filter_upwards [hq.ae hw1, hZf] with y hy hz
    rw [hVf, hz, hy, add_sub_cancel]
  have haeg : ∀ᵐ y ∂volume.restrict U₁, V.grad y = r • Du (x₀ + r • y) := by
    filter_upwards [hq.ae hw2, hZg] with y hy hz
    rw [hVg, hz, hy, sub_zero]
  refine ⟨V, ⟨Z, Filter.Eventually.of_forall fun y => by rw [hVf, add_sub_cancel_left],
    Filter.Eventually.of_forall hVg⟩, fun φ => ?_, haeu, haeg⟩
  -- the weak equation, tested with the transported test function
  have hfwd : translateSet x₀ (r • U₁) = B := hBaff.symm
  set ψ : H10Function B := hfwd ▸ Bogovskii.affineH10 φ x₀ hr with hψ
  have hψg : ∀ y, ψ.toH1Function.grad (x₀ + r • y) = φ.toH1Function.grad y := by
    intro y
    rw [hψ, (h10_cast_apply hfwd _).2]
    change φ.toH1Function.grad (r⁻¹ • (x₀ + r • y - x₀)) = _
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  obtain ⟨hI1, -, heq⟩ := hsol.2.2.2.2.2.2.2 ψ
  set f : Vec d → ℝ := fun x => vecDot (matVecMul (c x).transpose (Du x) +
    vecIndicator C (fun x => u x • v x) x) (ψ.toH1Function.grad x) with hf
  set f1 : Vec d → ℝ := fun x => vecDot (matVecMul (c x).transpose (Du x))
    (ψ.toH1Function.grad x) with hf1
  have hDu : MemVectorL2On B Du := hsol.2.2.2.2.1
  have hI11 : IntegrableOn f1 B volume := by
    have h := hcoef.memVectorL2On_matVecMul hDu
    change Integrable f1 (volume.restrict B)
    unfold f1 vecDot
    exact integrable_finsetSum _ fun i _ => (h i).integrable_mul (ψ.toH1Function.gradMemL2 i)
  have hI12 : IntegrableOn (fun x => f x - f1 x) B volume := Integrable.sub hI1 hI11
  have hf0 : ∫ x in B, f x = 0 := by
    rw [hf]
    exact heq.trans (by simp only [zero_mul, integral_zero])
  obtain ⟨hJ1, he1⟩ := integral_affine_unitBall x₀ hr hI11
  obtain ⟨hJ2, he2⟩ := integral_affine_unitBall x₀ hr hI12
  have hA : (fun y => vecDot (matVecMul (c (x₀ + r • y)).transpose (V.grad y))
      (φ.toH1Function.grad y)) =ᵐ[volume.restrict U₁] fun y => r * f1 (x₀ + r • y) := by
    filter_upwards [haeg] with y hy
    simp only [hf1, hy, hψg, pullback_mat_smul, pullback_dot_smul]
  have hBB : (fun y => vecDot (r • vecIndicator C v (x₀ + r • y)) (φ.toH1Function.grad y) *
      V.toFun y) =ᵐ[volume.restrict U₁]
      fun y => r * (f (x₀ + r • y) - f1 (x₀ + r • y)) := by
    filter_upwards [haeu] with y hy
    have h1 : f (x₀ + r • y) - f1 (x₀ + r • y) =
        vecDot (vecIndicator C (fun x => u x • v x) (x₀ + r • y)) (φ.toH1Function.grad y) := by
      simp only [hf, hf1, hψg, pullback_dot_add, add_sub_cancel_left]
    have h2 : vecIndicator C (fun x => u x • v x) (x₀ + r • y) =
        u (x₀ + r • y) • vecIndicator C v (x₀ + r • y) := by
      unfold vecIndicator
      split_ifs
      · rfl
      · rw [smul_zero]
    rw [h1, h2, hy, pullback_dot_smul, pullback_dot_smul]
    ring
  have hi1 : IntegrableOn (fun y => vecDot (matVecMul (c (x₀ + r • y)).transpose (V.grad y))
      (φ.toH1Function.grad y)) U₁ volume := Integrable.congr (hJ1.const_mul r) hA.symm
  have hi2 : IntegrableOn (fun y => vecDot (r • vecIndicator C v (x₀ + r • y))
      (φ.toH1Function.grad y) * V.toFun y) U₁ volume :=
    Integrable.congr (hJ2.const_mul r) hBB.symm
  refine ⟨hi1, hi2, ?_⟩
  rw [integral_congr_ae hA, integral_congr_ae hBB, integral_const_mul, integral_const_mul,
    he1, he2, integral_sub (show Integrable f (volume.restrict B) from hI1) hI11, hf0]
  ring

/-- **The solution of the nonlinear solve and its gradient have measurable versions.** -/
theorem hasMeasVersion_unitTrace (hd : 3 ≤ d) {x₀ : Ω → Vec d} (hx₀ : Measurable x₀)
    {r : Ω → ℝ} (hr : Measurable r) (hr0 : ∀ ω, 0 < r ω)
    {c : Ω → Vec d → Mat d} (hc : MeasMatField c) {v : Ω → Vec d → Vec d} (hv : MeasVecField v)
    {C : Ω → Set (Vec d)} (hC : MeasurableSet {q : Ω × Vec d | q.2 ∈ C q.1})
    (hcoef : ∀ ω, ∃ μ M : ℝ, 0 < μ ∧
      IsBoundedCoercive (fun x => (c ω x).transpose) (eBall (x₀ ω) (r ω)) μ M)
    (hvL : ∀ ω, VecMemLp (2 * d : ℕ) (C ω) (v ω))
    {u : Ω → Vec d → ℝ} {Du : Ω → Vec d → Vec d}
    (hsol : ∀ ω, IsDirichletSolution (eBall (x₀ ω) (r ω)) (fun x => (c ω x).transpose)
      (vecIndicator (C ω) (fun x => u ω x • v ω x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (u ω) (Du ω)) :
    HasMeasVersion volume (fun ω => (eBall (x₀ ω) (r ω)).indicator (u ω)) ∧
      HasMeasVersion volume (fun ω => (eBall (x₀ ω) (r ω)).indicator (Du ω)) := by
  classical
  choose μ M hμ hbc using hcoef
  set U₁ := eBall (0 : Vec d) 1 with hU₁
  have hU₁open : IsOpen U₁ := isOpen_lt (show Continuous fun x : Vec d =>
    vecEuclideanNorm (x - 0) by
      unfold vecEuclideanNorm vecNormSq vecDot
      fun_prop) continuous_const
  have hU₁b : Bornology.IsBounded U₁ := Foundations.PatchA.isBounded_eBall _ _
  choose V htr hadj haeu haeg using fun ω =>
    exists_pullback (hr0 ω) (hbc ω) (hsol ω)
  have ha : HasMeasVersion (volume.restrict U₁) (fun ω y => c ω (x₀ ω + r ω • y)) :=
    (hc.hasMeasVersion.comp_affine hx₀ hr fun ω => (hr0 ω).ne').restrict _
  have hb : HasMeasVersion (volume.restrict U₁)
      (fun ω y => r ω • vecIndicator (C ω) (v ω) (x₀ ω + r ω • y)) := by
    have h1 : HasMeasVersion volume (fun ω => vecIndicator (C ω) (v ω)) :=
      IsotropicDrift.Proofs.UpdateMeasGeometry.hasMeasVersion_vecIndicator hv.hasMeasVersion hC
    exact ((HasMeasVersion.of_param hr).smul
      (h1.comp_affine hx₀ hr fun ω => (hr0 ω).ne')).restrict _
  have hbc' : ∀ ω, IsBoundedCoercive (fun y => c ω (x₀ ω + r ω • y)) U₁ (μ ω) (M ω) := by
    intro ω
    have h := UnitCore.isBoundedCoercive_transpose (hbc ω)
    simp only [Matrix.transpose_transpose] at h
    exact isBoundedCoercive_affine (hr0 ω) h
  have hdr : ∀ ω, MemDriftLpOn U₁
      (fun y => r ω • vecIndicator (C ω) (v ω) (x₀ ω + r ω • y)) := by
    intro ω
    refine memDriftLpOn_of_components fun i => ?_
    have hCm : MeasurableSet (C ω) := hC.preimage (measurable_prodMk_left (x := ω))
    have h1 : MemLp (fun x => vecIndicator (C ω) (v ω) x i) (2 * d : ℕ) volume := by
      have h2 : MemLp ((C ω).indicator (fun x => v ω x i)) (2 * d : ℕ) volume :=
        (memLp_indicator_iff_restrict hCm).mpr (hvL ω i)
      have he : (fun x => vecIndicator (C ω) (v ω) x i) =
          (C ω).indicator (fun x => v ω x i) := by
        funext x
        by_cases hx : x ∈ C ω
        · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
        · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]
      rwa [he]
    exact (memLp_affine_unitBall (x₀ ω) (hr0 ω) h1).const_mul (r ω)
  obtain ⟨hV, hDV⟩ := hasMeasVersion_adjointSol hd hU₁open hU₁b ha hb V hμ hbc' hdr htr hadj
  have hU₁m := hU₁open.measurableSet
  have hS : Measurable fun ω => -((r ω)⁻¹ • x₀ ω) := (hr.inv.smul hx₀).neg
  have harg : ∀ (ω : Ω) (x : Vec d),
      -((r ω)⁻¹ • x₀ ω) + (r ω)⁻¹ • x = (r ω)⁻¹ • (x - x₀ ω) := by
    intro ω x
    rw [smul_sub, neg_add_eq_sub]
  have hmem : ∀ (ω : Ω) (x : Vec d),
      (r ω)⁻¹ • (x - x₀ ω) ∈ U₁ ↔ x ∈ eBall (x₀ ω) (r ω) := by
    intro ω x
    change vecEuclideanNorm ((r ω)⁻¹ • (x - x₀ ω) - 0) < 1 ↔
      vecEuclideanNorm (x - x₀ ω) < r ω
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.2 (hr0 ω)),
      inv_mul_lt_iff₀ (hr0 ω), mul_one]
  have hback : ∀ (ω : Ω) (x : Vec d), x₀ ω + r ω • ((r ω)⁻¹ • (x - x₀ ω)) = x := by
    intro ω x
    rw [smul_inv_smul₀ (hr0 ω).ne', add_sub_cancel]
  have hpull : ∀ (ω : Ω) (P : Vec d → Prop), (∀ᵐ y ∂volume.restrict U₁, P y) →
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ eBall (x₀ ω) (r ω) →
        P ((r ω)⁻¹ • (x - x₀ ω)) := by
    intro ω P hP
    have h := (quasiMeasurePreserving_affine (-((r ω)⁻¹ • x₀ ω))
      (inv_ne_zero (hr0 ω).ne')).ae ((ae_restrict_iff' hU₁m).1 hP)
    filter_upwards [h] with x hx hxB
    simp only [harg] at hx
    exact hx ((hmem ω x).2 hxB)
  constructor
  · have h := ((HasMeasVersion.restrict_iff_indicator hU₁m).1 hV).comp_affine hS hr.inv
      fun ω => inv_ne_zero (hr0 ω).ne'
    refine h.congr fun ω => ?_
    filter_upwards [hpull ω _ (haeu ω)] with x hx
    simp only [Pi.inv_apply]
    rw [harg]
    by_cases hxB : x ∈ eBall (x₀ ω) (r ω)
    · rw [indicator_of_mem ((hmem ω x).2 hxB), indicator_of_mem hxB, hx hxB, hback]
    · rw [indicator_of_notMem (mt (hmem ω x).1 hxB), indicator_of_notMem hxB]
  · have h := (HasMeasVersion.of_param (α := Vec d) (μ := volume) hr.inv).smul
      (((HasMeasVersion.restrict_iff_indicator hU₁m).1 hDV).comp_affine hS hr.inv
        fun ω => inv_ne_zero (hr0 ω).ne')
    refine h.congr fun ω => ?_
    filter_upwards [hpull ω _ (haeg ω)] with x hx
    simp only [Pi.inv_apply]
    rw [harg]
    by_cases hxB : x ∈ eBall (x₀ ω) (r ω)
    · rw [indicator_of_mem ((hmem ω x).2 hxB), indicator_of_mem hxB, hx hxB, hback,
        inv_smul_smul₀ (hr0 ω).ne']
    · rw [indicator_of_notMem (mt (hmem ω x).1 hxB), indicator_of_notMem hxB, smul_zero]

end IsotropicDrift.Proofs.UpdateMeasPatch

end
