/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughGradient.Algebra
import PDEFoundation.Sobolev.WeakDerivative.Linear

/-! # Localization of an equation with rough coefficients

The "Localization" step of the proof of Lemma `l.rough`(ii) (Section 6): if
`v ∈ H¹(V)` solves `∫ a∇v · ∇φ = -∫ F · ∇φ + ∫ f φ` and `ψ` is a cutoff supported in `V`,
then `w = ψ v`, extended by zero to any larger set `W`, belongs to `H¹(W)` and solves the
same equation with the data `cutoffForcing` and `cutoffSource`.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.RoughGradient

open MeasureTheory PDE
open scoped ENNReal

variable {d : ℕ} {V W : Set (Vec d)}

/-- The vector datum `ψ F - v a∇ψ` of the localized equation. -/
noncomputable def cutoffForcing (a : Vec d → Mat d) (v : H1Function V) (ψ : WeakTestFunction V)
    (F : Vec d → Vec d) : Vec d → Vec d :=
  fun x i => ψ x * F x i - v.toFun x * matVecMul (a x) (ψ.grad x) i

/-- The scalar datum `ψ f - ∇ψ · (F + a∇v)` of the localized equation. -/
noncomputable def cutoffSource (a : Vec d → Mat d) (v : H1Function V) (ψ : WeakTestFunction V)
    (F : Vec d → Vec d) (f : Vec d → ℝ) : Vec d → ℝ :=
  fun x => ψ x * f x -
    ((∑ i, ψ.grad x i * F x i) + ∑ i, ψ.grad x i * matVecMul (a x) (v.grad x) i)

/-- A compactly supported continuous multiplier supported in `V` carries `L^p(V)` into
`L^p` of the whole space. -/
theorem memLp_mul_of_tsupport_subset {χ g : Vec d → ℝ} {p : ℝ≥0∞} (hV : MeasurableSet V)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hsub : tsupport χ ⊆ V)
    (hg : MemLp g p (volumeOn V)) :
    MemLp (fun x => χ x * g x) p volume := by
  have htop : MemLp χ ∞ (volumeOn V) := (hχ.memLp_of_hasCompactSupport hχc).restrict V
  have h : MemLp (V.indicator fun x => χ x * g x) p volume :=
    (memLp_indicator_iff_restrict hV).2 (htop.fun_mul hg)
  have hid : V.indicator (fun x => χ x * g x) = fun x => χ x * g x := by
    refine Set.indicator_eq_self.2 fun x hx => hsub (subset_tsupport χ fun h0 => hx ?_)
    simp [h0]
  rwa [hid] at h

private theorem continuous_grad_apply (ψ : WeakTestFunction V) (i : Fin d) :
    Continuous (fun x => ψ.grad x i) :=
  (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem hasCompactSupport_grad_apply (ψ : WeakTestFunction V) (i : Fin d) :
    HasCompactSupport (fun x => ψ.grad x i) :=
  ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i)

private theorem tsupport_grad_apply_subset (ψ : WeakTestFunction V) (i : Fin d) :
    tsupport (fun x => ψ.grad x i) ⊆ V :=
  (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans ψ.tsupport_subset

private theorem eq_zero_of_notMem (ψ : WeakTestFunction V) {x : Vec d} (hx : x ∉ V) :
    ψ.toFun x = 0 ∧ ∀ i, ψ.partialDeriv i x = 0 := by
  have hx' : x ∉ tsupport ψ.toFun := fun h => hx (ψ.tsupport_subset h)
  refine ⟨image_eq_zero_of_notMem_tsupport hx', fun i => ?_⟩
  simp [WeakTestFunction.partialDeriv, fderiv_of_notMem_tsupport ℝ hx']

/-- The product of two test functions, as a test function on the domain of the first. -/
private def mulTest (ψ : WeakTestFunction V) (φ : WeakTestFunction W) : WeakTestFunction V where
  toFun := fun x => ψ x * φ x
  contDiff := ψ.contDiff.mul φ.contDiff
  hasCompactSupport := ψ.hasCompactSupport.mul_right
  tsupport_subset := (tsupport_mul_subset_left (f := ψ.toFun) (g := φ.toFun)).trans
    ψ.tsupport_subset

private theorem mulTest_grad (ψ : WeakTestFunction V) (φ : WeakTestFunction W) (x : Vec d)
    (i : Fin d) : (mulTest ψ φ).grad x i = ψ x * φ.grad x i + φ x * ψ.grad x i := by
  change fderiv ℝ (ψ.toFun * φ.toFun) x (basisVec i) = _
  rw [fderiv_mul (ψ.contDiff.differentiable (by simp) x)
    (φ.contDiff.differentiable (by simp) x)]
  rfl

/-- The zero extension to `W` of the product of `v ∈ H¹(V)` with a cutoff supported
in `V`. -/
theorem exists_h1_cutoff (hV : IsOpen V) (v : H1Function V) (ψ : WeakTestFunction V)
    (hVW : V ⊆ W) :
    ∃ w : H1Function W, w.toFun = (fun x => ψ x * v.toFun x) ∧
      w.grad = fun x i => ψ x * v.grad x i + v.toFun x * ψ.grad x i := by
  have hval : MemLp (fun x => ψ x * v.toFun x) 2 volume :=
    memLp_mul_of_tsupport_subset hV.measurableSet ψ.contDiff.continuous ψ.hasCompactSupport
      ψ.tsupport_subset v.memL2
  have hgrad (i : Fin d) :
      MemLp (fun x => ψ x * v.grad x i + v.toFun x * ψ.grad x i) 2 volume := by
    have h1 := memLp_mul_of_tsupport_subset hV.measurableSet ψ.contDiff.continuous
      ψ.hasCompactSupport ψ.tsupport_subset (v.gradMemL2 i)
    have h2 := memLp_mul_of_tsupport_subset hV.measurableSet
      (continuous_grad_apply ψ i)
      (hasCompactSupport_grad_apply ψ i)
      (tsupport_grad_apply_subset ψ i) v.memL2
    refine (h1.add h2).ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  refine ⟨{ toFun := fun x => ψ x * v.toFun x
            grad := fun x i => ψ x * v.grad x i + v.toFun x * ψ.grad x i
            memL2 := hval.restrict W
            gradMemL2 := fun i => (hgrad i).restrict W
            hasWeakGradient := fun i φ hφ hφc hφW => ?_ }, rfl, rfl⟩
  let Φ : WeakTestFunction W := ⟨φ, hφ, hφc, hφW⟩
  have hweak := v.hasWeakGradient i (mulTest ψ Φ).toFun (mulTest ψ Φ).contDiff
    (mulTest ψ Φ).hasCompactSupport (mulTest ψ Φ).tsupport_subset
  have hshrink (g : Vec d → ℝ) (hg : ∀ x ∉ V, g x = 0) :
      ∫ x in W, g x = ∫ x in V, g x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg x fun h => hx (hVW h)]
  rw [hshrink, hshrink]
  rotate_left
  · intro x hx
    simp [(eq_zero_of_notMem ψ hx).1, (eq_zero_of_notMem ψ hx).2]
  · intro x hx
    simp [(eq_zero_of_notMem ψ hx).1]
  have hint1 : Integrable (fun x => v.toFun x * (ψ x * Φ.grad x i)) (volumeOn V) := by
    have h : MemLp (fun x => ψ x * Φ.grad x i) 2 (volumeOn V) :=
      (memLp_mul_of_tsupport_subset hV.measurableSet ψ.contDiff.continuous ψ.hasCompactSupport
        ψ.tsupport_subset ((Φ.memLp_partialDeriv i 2).mono_measure
          (Measure.restrict_mono hVW le_rfl))).restrict V
    exact v.memL2.integrable_mul h
  have hint2 : Integrable (fun x => v.toFun x * (Φ x * ψ.grad x i)) (volumeOn V) := by
    have h : MemLp (fun x => Φ x * ψ.grad x i) 2 (volumeOn V) :=
      (Φ.contDiff.continuous.mul (continuous_grad_apply ψ i)
        |>.memLp_of_hasCompactSupport Φ.hasCompactSupport.mul_right).restrict V
    exact v.memL2.integrable_mul h
  have hint3 : Integrable (fun x => v.grad x i * (ψ x * Φ x)) (volumeOn V) :=
    (v.gradMemL2 i).integrable_mul ((mulTest ψ Φ).memLp_toFun 2)
  have hlhs : ∫ x in V, v.toFun x * fderiv ℝ (mulTest ψ Φ).toFun x (basisVec i) =
      (∫ x in V, v.toFun x * (ψ x * Φ.grad x i)) +
        ∫ x in V, v.toFun x * (Φ x * ψ.grad x i) := by
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change v.toFun x * (mulTest ψ Φ).grad x i = _
    simp only [mulTest_grad]
    ring
  have hgoal1 : ∫ x in V, ψ x * v.toFun x * fderiv ℝ φ x (basisVec i) =
      ∫ x in V, v.toFun x * (ψ x * Φ.grad x i) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ψ x * v.toFun x * Φ.grad x i = v.toFun x * (ψ x * Φ.grad x i)
    ring
  have hgoal2 : ∫ x in V, (ψ x * v.grad x i + v.toFun x * ψ.grad x i) * φ x =
      (∫ x in V, v.grad x i * (ψ x * Φ x)) +
        ∫ x in V, v.toFun x * (Φ x * ψ.grad x i) := by
    rw [← integral_add hint3 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (ψ x * v.grad x i + v.toFun x * ψ.grad x i) * Φ x = _
    ring
  have hrhs : ∫ x in V, v.grad x i * (mulTest ψ Φ).toFun x =
      ∫ x in V, v.grad x i * (ψ x * Φ x) := rfl
  rw [hlhs, hrhs] at hweak
  rw [hgoal1, hgoal2]
  linarith only [hweak]

/-- The equation solved by a localized solution. -/
theorem integral_cutoff_equation [IsFiniteMeasure (volumeOn V)]
    {a : Vec d → Mat d} {δ : ℝ} (ha : ∀ i j, AEStronglyMeasurable (fun x => a x i j) volume)
    (hδ : ∀ᵐ x ∂volume, IsMatrixPerturbationLE δ (a x) 1)
    (v : H1Function V) (ψ : WeakTestFunction V) {F : Vec d → Vec d} {f : Vec d → ℝ}
    (hF : ∀ i, MemLp (fun x => F x i) 2 (volumeOn V)) (hf : Integrable f (volumeOn V))
    (heq : ∀ φ : WeakTestFunction V,
      ∫ x in V, vecDot (matVecMul (a x) (v.grad x)) (φ.grad x) =
        -(∫ x in V, vecDot (F x) (φ.grad x)) + ∫ x in V, f x * φ x)
    (hVW : V ⊆ W) (w : H1Function W)
    (hw : w.grad = fun x i => ψ x * v.grad x i + v.toFun x * ψ.grad x i)
    (φ : WeakTestFunction W) :
    ∫ x in W, vecDot (matVecMul (a x) (w.grad x)) (φ.grad x) =
      (∫ x in W, cutoffSource a v ψ F f x * φ x) -
        ∫ x in W, vecDot (cutoffForcing a v ψ F x) (φ.grad x) := by
  have haV (i j : Fin d) : AEStronglyMeasurable (fun x => a x i j) (volumeOn V) :=
    (ha i j).restrict
  have hδV : ∀ᵐ x ∂volumeOn V, IsMatrixPerturbationLE δ (a x) 1 := ae_restrict_of_ae hδ
  have htest (r : ℝ≥0∞) (i : Fin d) : MemLp (fun x => φ.grad x i) r (volumeOn V) :=
    (φ.memLp_partialDeriv i r).mono_measure (Measure.restrict_mono hVW le_rfl)
  -- reduce all integrals to `V`
  have hshrink (g : Vec d → ℝ) (hg : ∀ x ∉ V, g x = 0) :
      ∫ x in W, g x = ∫ x in V, g x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg x fun h => hx (hVW h)]
  have hw0 (x : Vec d) (hx : x ∉ V) : w.grad x = 0 := by
    funext i
    simp [hw, (eq_zero_of_notMem ψ hx).1, (eq_zero_of_notMem ψ hx).2]
  rw [hshrink, hshrink, hshrink]
  rotate_left
  · intro x hx
    simp [cutoffForcing, vecDot, matVecMul, (eq_zero_of_notMem ψ hx).1,
      (eq_zero_of_notMem ψ hx).2]
  · intro x hx
    simp [cutoffSource, (eq_zero_of_notMem ψ hx).1, (eq_zero_of_notMem ψ hx).2]
  · intro x hx
    simp [hw0 x hx, vecDot, matVecMul]
  -- integrability
  have hdot {X Y : Vec d → Vec d} (hX : ∀ i, MemLp (fun x => X x i) 2 (volumeOn V))
      (hY : ∀ i, MemLp (fun x => Y x i) 2 (volumeOn V)) :
      Integrable (fun x => vecDot (X x) (Y x)) (volumeOn V) :=
    integrableOn_vecDot_of_memVectorL2On hX hY
  have hav (i : Fin d) : MemLp (fun x => matVecMul (a x) (v.grad x) i) 2 (volumeOn V) :=
    memLp_matVecMul_of_isMatrixPerturbationLE_one haV hδV v.gradMemL2 i
  have haw (i : Fin d) : MemLp (fun x => matVecMul (a x) (w.grad x) i) 2 (volumeOn V) :=
    memLp_matVecMul_of_isMatrixPerturbationLE_one haV hδV
      (fun j => (w.gradMemL2 j).mono_measure (Measure.restrict_mono hVW le_rfl)) i
  have haψ (i : Fin d) : MemLp (fun x => matVecMul (a x) (ψ.grad x) i) ∞ (volumeOn V) :=
    memLp_matVecMul_of_isMatrixPerturbationLE_one haV hδV
      (fun j => (ψ.memLp_partialDeriv j ∞)) i
  have hG (i : Fin d) : MemLp (fun x => cutoffForcing a v ψ F x i) 2 (volumeOn V) := by
    have h1 : MemLp (fun x => ψ x * F x i) 2 (volumeOn V) :=
      (ψ.memLp_toFun ∞).fun_mul (hF i)
    have h2 : MemLp (fun x => v.toFun x * matVecMul (a x) (ψ.grad x) i) 2 (volumeOn V) :=
      v.memL2.fun_mul (haψ i)
    exact h1.sub h2
  have hs : Integrable (cutoffSource a v ψ F f) (volumeOn V) := by
    have h1 : Integrable (fun x => ψ x * f x) (volumeOn V) :=
      memLp_one_iff_integrable.1
        ((ψ.memLp_toFun ∞).fun_mul (memLp_one_iff_integrable.2 hf))
    have h2 : Integrable (fun x => ∑ i, ψ.grad x i * F x i) (volumeOn V) :=
      hdot (fun i => ψ.memLp_partialDeriv i 2) hF
    have h3 : Integrable (fun x => ∑ i, ψ.grad x i * matVecMul (a x) (v.grad x) i)
        (volumeOn V) :=
      hdot (fun i => ψ.memLp_partialDeriv i 2) hav
    exact h1.sub (h2.add h3)
  have hsφ : Integrable (fun x => cutoffSource a v ψ F f x * φ x) (volumeOn V) := by
    have htop : MemLp φ.toFun ∞ (volumeOn V) :=
      (φ.memLp_toFun ∞).mono_measure (Measure.restrict_mono hVW le_rfl)
    exact memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hs).mul htop)
  have hA : Integrable (fun x => vecDot (matVecMul (a x) (w.grad x)) (φ.grad x)) (volumeOn V) :=
    hdot haw (htest 2)
  have hB : Integrable (fun x => vecDot (cutoffForcing a v ψ F x) (φ.grad x)) (volumeOn V) :=
    hdot hG (htest 2)
  set χ := mulTest ψ φ with hχ
  have hT1 : Integrable (fun x => vecDot (matVecMul (a x) (v.grad x)) (χ.grad x)) (volumeOn V) :=
    hdot hav (fun i => χ.memLp_partialDeriv i 2)
  have hT2 : Integrable (fun x => vecDot (F x) (χ.grad x)) (volumeOn V) :=
    hdot hF (fun i => χ.memLp_partialDeriv i 2)
  have hT3 : Integrable (fun x => f x * χ x) (volumeOn V) :=
    memLp_one_iff_integrable.1
      ((memLp_one_iff_integrable.2 hf).mul (χ.memLp_toFun ∞))
  have hpt (x : Vec d) :
      vecDot (matVecMul (a x) (w.grad x)) (φ.grad x) +
          vecDot (cutoffForcing a v ψ F x) (φ.grad x) -
          cutoffSource a v ψ F f x * φ x =
        vecDot (matVecMul (a x) (v.grad x)) (χ.grad x) + vecDot (F x) (χ.grad x) -
          f x * χ x := by
    have hχg : χ.grad x = ψ x • φ.grad x + φ x • ψ.grad x := by
      funext i
      exact mulTest_grad ψ φ x i
    have hwg : w.grad x = ψ x • v.grad x + v.toFun x • ψ.grad x := by
      rw [hw]
      rfl
    have hG' : cutoffForcing a v ψ F x =
        ψ x • F x - v.toFun x • matVecMul (a x) (ψ.grad x) := rfl
    have hs' : cutoffSource a v ψ F f x = ψ x * f x -
        (vecDot (ψ.grad x) (F x) + vecDot (ψ.grad x) (matVecMul (a x) (v.grad x))) := rfl
    have hχv : χ x = ψ x * φ x := rfl
    have hmul : matVecMul (a x) (w.grad x) =
        ψ x • matVecMul (a x) (v.grad x) + v.toFun x • matVecMul (a x) (ψ.grad x) := by
      change (a x).mulVec (w.grad x) = _
      rw [hwg, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      rfl
    rw [hmul, hχg, hG', hs', hχv]
    simp only [show ∀ y z : Vec d, vecDot y z = y ⬝ᵥ z from fun _ _ => rfl,
      add_dotProduct, sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (ψ.grad x)]
    ring
  have hint := integral_congr_ae (μ := volumeOn V) (Filter.Eventually.of_forall hpt)
  have e1 := integral_sub (hA.add hB) hsφ
  have e2 := integral_add hA hB
  have e3 := integral_sub (hT1.add hT2) hT3
  have e4 := integral_add hT1 hT2
  simp only [Pi.add_apply] at e1 e3
  have e5 := heq χ
  linarith only [hint, e1, e2, e3, e4, e5]

end IsotropicDrift.Foundations.RoughGradient
