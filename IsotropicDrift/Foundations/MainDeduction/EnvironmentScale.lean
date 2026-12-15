/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Foundations.MainDeduction.EquationScale
import PDEFoundation.Ambient.CoefficientField
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Normalization of (A1)–(A4) and the drift limit (Section 1
and Section 5). -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.MainDeduction

open PDE
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d}

private theorem restriction_smul {U : Set (Vec d)} (E : BoundedBorel U) (k : ℝ)
    (a : Vec d → Mat d) (bs : ℕ → Vec d → Vec d) :
    restrictField U (fun x => k • a x) (fun m x => k • bs m x) E =
      (k • (restrictField U a bs E).1, k • (restrictField U a bs E).2) := by
  apply Prod.ext
  · ext i j
    simp only [restrictField, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, integral_const_mul]
  · funext m i
    simp only [restrictField, Pi.smul_apply, smul_eq_mul, integral_const_mul]

private theorem restriction_map_scale {a' : Ω → Vec d → Mat d}
    {bs' : ℕ → Ω → Vec d → Vec d} (ha : IsRandomEnvironment a bs)
    (hb : IsRandomEnvironment a' bs') (k : ℝ)
    (he : P.map (fun ω => restrictField Set.univ (a' ω) (fun m => bs' m ω)) =
      P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω))) :
    P.map (fun ω => restrictField Set.univ (fun x => k • a' ω x) (fun m x => k • bs' m ω x)) =
      P.map (fun ω => restrictField Set.univ (fun x => k • a ω x) (fun m x => k • bs m ω x)) := by
  let T (q : BoundedBorel (Set.univ : Set (Vec d)) → Mat d × (ℕ → Vec d)) :=
    fun E => (k • (q E).1, k • (q E).2)
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro E
    exact ((measurable_pi_apply E).fst.const_smul k).prodMk
      ((measurable_pi_apply E).snd.const_smul k)
  have h := congrArg (Measure.map T) he
  rw [Measure.map_map hT (Foundations.measurable_restrictField hb _),
    Measure.map_map hT (Foundations.measurable_restrictField ha _)] at h
  have hcomp (A : Ω → Vec d → Mat d) (B : ℕ → Ω → Vec d → Vec d) :
      T ∘ (fun ω => restrictField Set.univ (A ω) (fun m => B m ω)) =
        (fun ω => restrictField Set.univ (fun x => k • A ω x) (fun m x => k • B m ω x)) := by
    funext ω E
    exact (restriction_smul E k (A ω) (fun m => B m ω)).symm
  rwa [hcomp, hcomp] at h

omit [MeasurableSpace Ω] in
private theorem fieldSigma_scale_le (k : ℝ) (m : ℕ) (U : Set (Vec d)) :
    fieldSigma (fun ω x => k • a ω x) (fun j ω x => k • bs j ω x) m U ≤ fieldSigma a bs m U := by
  let T (q : BoundedBorel U → Mat d × (Fin (m + 1) → Vec d)) :=
    fun E => (k • (q E).1, k • (q E).2)
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro E
    exact ((measurable_pi_apply E).fst.const_smul k).prodMk
      ((measurable_pi_apply E).snd.const_smul k)
  unfold fieldSigma
  simp only [restriction_smul]
  let F (ω : Ω) (E : BoundedBorel U) : Mat d × (Fin (m + 1) → Vec d) :=
    ((restrictField U (a ω) (fun j => bs j ω) E).1,
      fun j => (restrictField U (a ω) (fun j => bs j ω) E).2 j)
  change _ ≤ MeasurableSpace.comap F inferInstance
  change MeasurableSpace.comap (T ∘ F) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hT.comap_le

omit [MeasurableSpace Ω] in
private theorem increment_scale (k : ℝ) (m : ℕ) (ω : Ω) (x : Vec d) :
    increment (fun j ω x => k • bs j ω x) m ω x = k • increment bs m ω x := by
  cases m with
  | zero => rfl
  | succ m => exact (smul_sub k (bs (m + 1) ω x) (bs m ω x)).symm

private theorem scale_decomposition_normalized {lam η α : ℝ} (hlam : 0 < lam)
    (hs : ScaleDecomposition P lam η α a bs) :
    ScaleDecomposition P 1 η α (fun ω x => lam⁻¹ • a ω x) (fun m ω x => lam⁻¹ • bs m ω x) := by
  intro m
  refine ⟨fun U V hU hV huv => indep_of_indep_of_le ((hs m).1 U V hU hV huv)
    (fieldSigma_scale_le _ _ _) (fieldSigma_scale_le _ _ _), ?_⟩
  intro z t ht
  have hpos : 0 < lam⁻¹ := inv_pos.mpr hlam
  simp only [increment_scale, vecEuclideanNorm_smul, abs_of_pos hpos, avgLpNorm_const_mul]
  have he : ENNReal.ofReal (t * (η * 1 * (3 : ℝ) ^ (-(α * m)))) =
      ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (t * (η * lam * (3 : ℝ) ^ (-(α * m)))) := by
    rw [← ENNReal.ofReal_mul hpos.le]
    congr 1
    field_simp [hlam.ne']
  rw [he]
  apply le_trans _ ((hs m).2 z t ht)
  apply measure_mono
  intro ω hω
  let X := avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ m))
    (fun x => vecEuclideanNorm (increment bs m ω x))
  let A := ENNReal.ofReal (t * (η * lam * (3 : ℝ) ^ (-(α * m))))
  change ENNReal.ofReal lam⁻¹ * A < ENNReal.ofReal lam⁻¹ * X at hω
  change A < X
  exact lt_of_not_ge fun h => (not_le_of_gt hω) (mul_le_mul_right h _)

/-- Dividing the environment by λ gives the same assumptions with ellipticity
interval [1, Λ/λ], the same contrast and the same dependence scales
(Section 1 and Section 5). -/
theorem environment_normalized {lam Lam η α : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (henv : IsRandomEnvironment a bs) (hstat : Stationarity P a bs)
    (hell : Ellipticity P lam Lam a) (hscale : ScaleDecomposition P lam η α a bs)
    (hsymm : SignedPermutationSymmetry P a bs) {b : Ω → Vec d → Vec d}
    (hlim : IsDriftLimit P bs b) :
    let a' := fun ω x => lam⁻¹ • a ω x
    let bs' := fun m ω x => lam⁻¹ • bs m ω x
    IsRandomEnvironment a' bs' ∧ Stationarity P a' bs' ∧ Ellipticity P 1 (Lam / lam) a' ∧
      ScaleDecomposition P 1 η α a' bs' ∧ SignedPermutationSymmetry P a' bs' ∧
      IsDriftLimit P bs' (fun ω x => lam⁻¹ • b ω x) := by
  dsimp only
  refine ⟨⟨henv.1.const_smul lam⁻¹, fun m => (henv.2 m).const_smul lam⁻¹⟩,
    ?_, ?_, scale_decomposition_normalized hlam hscale, ?_, ?_⟩
  · intro z
    have htrans : Measurable fun y : Ω × Vec d => (y.1, y.2 + latticePoint z) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    have hshift : IsRandomEnvironment (fun ω x => a ω (x + latticePoint z))
        (fun m ω x => bs m ω (x + latticePoint z)) :=
      ⟨henv.1.comp htrans, fun m => (henv.2 m).comp htrans⟩
    exact restriction_map_scale henv hshift _ (hstat z)
  · filter_upwards [hell] with ω hω
    filter_upwards [hω] with x hx ξ
    have hA : IsEllipticMatrix lam Lam (a ω x) :=
      ⟨hlam, hLam, fun v => (hx v).1, fun v => (hx v).2⟩
    have hs := isEllipticMatrix_smul (inv_pos.mpr hlam) hA
    rw [inv_mul_cancel₀ hlam.ne', mul_comm lam⁻¹ Lam, ← div_eq_mul_inv] at hs
    exact ⟨hs.coercive ξ, hs.inverse_coercive ξ⟩
  · intro R hR
    have hmv (M : Mat d) : Continuous fun x : Vec d => matVecMul M x :=
      continuous_const.matrix_mulVec continuous_id
    have hp : Measurable fun z : Ω × Vec d => (z.1, matVecMul R z.2) :=
      measurable_fst.prodMk ((hmv R).measurable.comp measurable_snd)
    have hm : Continuous fun X : Mat d => R.transpose * X * R :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have hperm : IsRandomEnvironment (fun ω x => R.transpose * a ω (matVecMul R x) * R)
        (fun m ω x => matVecMul R.transpose (bs m ω (matVecMul R x))) :=
      ⟨hm.measurable.comp (henv.1.comp hp), fun m =>
        (hmv R.transpose).measurable.comp ((henv.2 m).comp hp)⟩
    have hh := restriction_map_scale henv hperm lam⁻¹ (hsymm R hR)
    have hmvscale (A : Mat d) (v : Vec d) :
        matVecMul A (lam⁻¹ • v) = lam⁻¹ • matVecMul A v := Matrix.mulVec_smul A _ _
    simpa only [Matrix.mul_smul, Matrix.smul_mul, hmvscale] using hh
  · filter_upwards [hlim] with ω hω
    refine ⟨hω.1.const_smul lam⁻¹, fun R => ?_⟩
    have h := ENNReal.Tendsto.const_mul (a := ‖lam⁻¹‖ₑ) (hω.2 R) (Or.inr enorm_ne_top)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    have he : ‖lam⁻¹‖ₑ = ‖|lam⁻¹|‖ₑ := by
      simp only [Real.enorm_eq_ofReal_abs, abs_abs]
    rw [he, ← eLpNorm_const_smul]
    congr 1
    funext x
    rw [← smul_sub, vecEuclideanNorm_smul]
    rfl

end IsotropicDrift.MainDeduction

end
