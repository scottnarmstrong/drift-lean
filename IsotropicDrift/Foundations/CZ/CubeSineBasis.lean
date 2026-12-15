/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeSineOrthogonality
public import IsotropicDrift.Foundations.CZ.SinePolynomial
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space
import IsotropicDrift.Foundations.CZ.CubeAffine
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # The Dirichlet sine basis in cube L²

Section 16 of an earlier version. Uniform approximation in the
coordinate cosines gives totality after multiplication by a positive weight.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction

namespace IsotropicDrift.Foundations.CZ

open PDE

noncomputable section

variable {d : ℕ}

/-- Positive frequency indices for the product sine basis. -/
abbrev CubeSineIndex (d : ℕ) := {k : Fin d → ℕ // ∀ i, 0 < k i}

local notation "Q" => Extension.openCube
local notation "L²[" z "," R "]" => Lp ℝ 2 (volumeOn (Q z (R / 2)))

private def angle (z : Vec d) (R : ℝ) (x : Vec d) (i : Fin d) : ℝ :=
  Real.pi / R * (x i - (z i - R / 2))

private theorem angle_mem (z : Vec d) {R : ℝ} (hR : 0 < R)
    {x : Vec d} (hx : x ∈ Q z (R / 2)) (i : Fin d) : angle z R x i ∈ Ioo 0 Real.pi := by
  have hi : z i - R / 2 < x i ∧ x i < z i + R / 2 := hx i (mem_univ i)
  refine ⟨mul_pos (div_pos Real.pi_pos hR) (sub_pos.mpr hi.1), ?_⟩
  change Real.pi / R * (x i - (z i - R / 2)) < Real.pi
  calc
    _ < Real.pi / R * R := mul_lt_mul_of_pos_left (by linarith [hi.2]) (div_pos Real.pi_pos hR)
    _ = Real.pi := div_mul_cancel₀ _ hR.ne'

private def clampAngles (z : Vec d) (R : ℝ) : C(Vec d, sineAngleCube d) :=
  ⟨fun x => ⟨fun i => min Real.pi (max 0 (angle z R x i)), fun _ _ =>
      ⟨le_min Real.pi_pos.le (le_max_left _ _), min_le_left _ _⟩⟩,
    (continuous_pi fun i =>
      continuous_const.min (continuous_const.max
        (continuous_const.mul ((continuous_apply i).sub continuous_const)))).subtype_mk _⟩

private theorem clampAngles_apply (z : Vec d) {R : ℝ} (hR : 0 < R)
    {x : Vec d} (hx : x ∈ Q z (R / 2)) (i : Fin d) :
    (clampAngles z R x).val i = angle z R x i := by
  have hi := angle_mem z hR hx i
  exact (congrArg (min Real.pi) (max_eq_right hi.1.le)).trans (min_eq_right hi.2.le)

private def fromAngles (z : Vec d) (R : ℝ) : C(sineAngleCube d, Vec d) :=
  ⟨fun x i => z i - R / 2 + (R / Real.pi) * x.val i,
    continuous_pi fun i => continuous_const.add
      (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))⟩

private theorem fromAngles_clampAngles (z : Vec d) {R : ℝ} (hR : 0 < R)
    {x : Vec d} (hx : x ∈ Q z (R / 2)) : fromAngles z R (clampAngles z R x) = x := by
  funext i
  change z i - R / 2 + R / Real.pi * (clampAngles z R x).val i = _
  rw [clampAngles_apply z hR hx i]
  unfold angle
  field_simp [hR.ne', Real.pi_ne_zero]
  ring

private theorem volume_cube_lt_top (z : Vec d) {R : ℝ} (hR : 0 < R) :
    volume (Q z (R / 2)) < ⊤ := by
  rw [open_cube_eq_translate_dilate z hR, volume_translateSet_eq,
    volume_smul_set_of_nonneg hR.le, Homogenization.volume_openCubeSet_originCube_zero, mul_one]
  exact ENNReal.ofReal_lt_top

private def angleToLp (z : Vec d) {R : ℝ} (hR : 0 < R) : C(sineAngleCube d, ℝ) →L[ℝ] L²[z,R] :=
  haveI : IsFiniteMeasure (volumeOn (Q z (R / 2))) := isFiniteMeasure_restrict.mpr (volume_cube_lt_top z hR).ne
  (BoundedContinuousFunction.toLp 2 (volumeOn (Q z (R / 2))) ℝ).comp <|
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ (clampAngles z R)).comp <|
      (ContinuousMap.linearIsometryBoundedOfCompact (sineAngleCube d) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem coe_angleToLp (z : Vec d) {R : ℝ} (hR : 0 < R)
    (f : C(sineAngleCube d, ℝ)) :
    angleToLp z hR f =ᵐ[volumeOn (Q z (R / 2))] fun x => f (clampAngles z R x) := by
  let : IsFiniteMeasure (volumeOn (Q z (R / 2))) := isFiniteMeasure_restrict.mpr (volume_cube_lt_top z hR).ne
  exact BoundedContinuousFunction.coeFn_toLp 2 _ ℝ _

/-- The positive Dirichlet modes as elements of ordinary cube L². -/
def cubeSineLp (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) : L²[z,R] :=
  (Real.sqrt (2 / R) ^ d) • angleToLp z hR (angleSineMode k.val)

/-- The L² mode has the explicit Lebesgue-normalized sine representative on the cube. -/
theorem cubeSineLp_ae_eq (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) :
    cubeSineLp z hR k =ᵐ[volumeOn (Q z (R / 2))] cubeDirichletSine z R k.val := by
  change ((Real.sqrt (2 / R) ^ d) • angleToLp z hR (angleSineMode k.val) : L²[z,R]) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (Real.sqrt (2 / R) ^ d) (angleToLp z hR (angleSineMode k.val)),
    coe_angleToLp z hR (angleSineMode k.val),
    ae_restrict_mem ((Homogenization.isOpen_Box _ _).measurableSet :
      MeasurableSet (Q z (R / 2)))] with x h₁ h₂ hx
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, cube_dirichlet_sine_apply]
  congr 1
  change (∏ i, Real.sin (k.val i * (clampAngles z R x).val i)) = _
  refine Finset.prod_congr rfl fun i _ => congrArg Real.sin ?_
  rw [clampAngles_apply z hR hx i]
  unfold angle cubeSineFrequency
  ring

private theorem cubeSineLp_orthonormal (z : Vec d) {R : ℝ} (hR : 0 < R) :
    Orthonormal ℝ (cubeSineLp z hR) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  have he := integral_congr_ae ((cubeSineLp_ae_eq z hR k).mul (cubeSineLp_ae_eq z hR l))
  change (∫ x in Q z (R / 2), cubeSineLp z hR k x * cubeSineLp z hR l x) =
    (∫ x in Q z (R / 2), cubeDirichletSine z R k.val x * cubeDirichletSine z R l.val x) at he
  rw [he, integral_cube_dirichlet_sine_mul z hR k.val l.val k.prop l.prop]
  by_cases h : k = l
  · subst l
    simp
  · rw [ite_eq_right h, ite_eq_right (fun he => h (Subtype.ext he))]

private theorem weighted_test_mem_sineClosure (z : Vec d) {R : ℝ} (hR : 0 < R)
    (g : C(sineAngleCube d, ℝ)) :
    angleToLp z hR (g * angleSineMode (fun _ => 1)) ∈
      (Submodule.span ℝ (range (cubeSineLp z hR))).topologicalClosure := by
  let M := Submodule.span ℝ (range (cubeSineLp z hR))
  have hp : Real.sqrt (2 / R) ^ d ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs : Set.MapsTo (angleToLp z hR)
      (↑(Submodule.span ℝ {f | ∃ k : Fin d → ℕ, (∀ i, 0 < k i) ∧ angleSineMode k = f}) :
        Set C(sineAngleCube d, ℝ)) M := by
    intro f hf
    exact (Submodule.span_le.mpr (fun f hf => by
      obtain ⟨k, hk, rfl⟩ := hf
      have hmem : cubeSineLp z hR ⟨k, hk⟩ ∈ M := Submodule.subset_span (mem_range_self _)
      have he : (Real.sqrt (2 / R) ^ d)⁻¹ • cubeSineLp z hR ⟨k, hk⟩ =
          angleToLp z hR (angleSineMode k) := by
        change (Real.sqrt (2 / R) ^ d)⁻¹ • ((Real.sqrt (2 / R) ^ d) •
          angleToLp z hR (angleSineMode k)) = _
        rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
      change angleToLp z hR (angleSineMode k) ∈ M
      rw [← he]
      exact M.smul_mem _ hmem) :
        Submodule.span ℝ _ ≤ M.comap (angleToLp z hR).toLinearMap) hf
  exact (hs.closure (angleToLp z hR).continuous) (mul_lowest_angleSineMode_mem_closure g)

private theorem cubeSineLp_total (z : Vec d) {R : ℝ} (hR : 0 < R) :
    (Submodule.span ℝ (range (cubeSineLp z hR)))ᗮ = ⊥ := by
  let μ := volumeOn (Q z (R / 2))
  let M := Submodule.span ℝ (range (cubeSineLp z hR))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_cube_lt_top z hR).ne
  apply le_antisymm _ bot_le
  intro w hw
  change w ∈ Mᗮ at hw
  have hw' : w ∈ M.topologicalClosureᗮ := by rwa [Submodule.orthogonal_closure]
  let s : Vec d → ℝ := fun x => angleSineMode (fun _ => 1) (clampAngles z R x)
  have hs : Continuous s := (angleSineMode _).continuous.comp (clampAngles z R).continuous
  have hs₁ : ∀ x, ‖s x‖ ≤ 1 := fun x => by
    change ‖∏ i : Fin d, Real.sin ((1 : ℕ) * (clampAngles z R x).val i)‖ ≤ 1
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin d, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _)
      _ = 1 := by simp
  have hm : MemLp (fun x => s x * w x) 2 μ := by
    apply (Lp.memLp w).of_le_mul (c := 1) (hs.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
    filter_upwards with x
    change ‖s x * w x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hs₁ x) (norm_nonneg _)
  let v := hm.toLp _
  have ht (f : Vec d →ᵇ ℝ) : ⟪v, BoundedContinuousFunction.toLp 2 μ ℝ f⟫_ℝ = 0 := by
    let g : C(sineAngleCube d, ℝ) := ⟨fun y => f (fromAngles z R y),
      f.continuous.comp (fromAngles z R).continuous⟩
    have hz := Submodule.inner_left_of_mem_orthogonal (weighted_test_mem_sineClosure z hR g) hw'
    rw [L2.inner_def] at hz ⊢
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [hm.coeFn_toLp, BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f,
      coe_angleToLp z hR (g * angleSineMode (fun _ => 1)),
      ae_restrict_mem ((Homogenization.isOpen_Box _ _).measurableSet :
        MeasurableSet (Q z (R / 2)))] with x hv hf hangle hx
    rw [Real.inner_apply, Real.inner_apply, hv, hf, hangle, ContinuousMap.mul_apply]
    have hg : g (clampAngles z R x) = f x := congrArg f (fromAngles_clampAngles z hR hx)
    rw [hg]
    change s x * w x * f x = w x * (f x * s x)
    ring
  have hdense := BoundedContinuousFunction.toLp_denseRange (p := 2) ℝ μ ℝ (by norm_num)
  have hzero : ⟪v, v⟫_ℝ = 0 :=
    (Set.MapsTo.closure_left (s := range (BoundedContinuousFunction.toLp 2 μ ℝ))
      (t := {0}) (by rintro _ ⟨f, rfl⟩; exact ht f)
      (innerSL ℝ v).continuous isClosed_singleton (hdense v))
  have he : v = 0 := inner_self_eq_zero.mp hzero
  apply (Submodule.mem_bot ℝ).mpr
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ,
    ae_restrict_mem ((Homogenization.isOpen_Box _ _).measurableSet :
      MeasurableSet (Q z (R / 2)))] with x hv hz hx
  have hpos : 0 < s x := by
    change 0 < ∏ i : Fin d, Real.sin ((1 : ℕ) * (clampAngles z R x).val i)
    refine Finset.prod_pos fun i _ => ?_
    rw [Nat.cast_one, one_mul, clampAngles_apply z hR hx i]
    exact Real.sin_pos_of_pos_of_lt_pi (angle_mem z hR hx i).1 (angle_mem z hR hx i).2
  change v x = _ at hv
  rw [he, hz] at hv
  exact ((mul_eq_zero.mp hv.symm).resolve_left hpos.ne').trans hz.symm

/-- The ordinary-Lebesgue L² Hilbert basis of a cube, indexed by positive frequencies. -/
def cubeDirichletSineBasis (z : Vec d) {R : ℝ} (hR : 0 < R) :
    HilbertBasis (CubeSineIndex d) ℝ L²[z,R] :=
  HilbertBasis.mkOfOrthogonalEqBot (cubeSineLp_orthonormal z hR) (cubeSineLp_total z hR)

/-- The Hilbert basis uses the explicitly normalized product sine modes. -/
theorem cubeDirichletSineBasis_apply (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) :
    cubeDirichletSineBasis z hR k = cubeSineLp z hR k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (cubeSineLp_orthonormal z hR)
    (cubeSineLp_total z hR)) k

/-- The Dirichlet sine coefficients give an unconditional ordinary-L² expansion. -/
theorem hasSum_cubeSineLp (z : Vec d) {R : ℝ} (hR : 0 < R) (f : L²[z,R]) :
    HasSum (fun k : CubeSineIndex d => ⟪cubeSineLp z hR k, f⟫_ℝ • cubeSineLp z hR k) f := by
  simpa only [HilbertBasis.repr_apply_apply, cubeDirichletSineBasis_apply] using
    (cubeDirichletSineBasis z hR).hasSum_repr f

end

end IsotropicDrift.Foundations.CZ
