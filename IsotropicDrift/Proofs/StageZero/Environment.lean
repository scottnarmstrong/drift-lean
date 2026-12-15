/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Foundations.ProbIndep.FieldSigma

/-! # Environment laws used by stage-zero contraction and concentration -/

public section

open MeasureTheory ProbabilityTheory Set Matrix

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a c : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}

private theorem map_restrictField_zero {U : Set (PDE.Vec d)}
    {a₁ a₂ : Ω → PDE.Vec d → PDE.Mat d} {b₁ b₂ : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (h₁ : IsRandomEnvironment a₁ b₁) (h₂ : IsRandomEnvironment a₂ b₂)
    (h : P.map (fun ω => restrictField U (a₁ ω) (fun k => b₁ k ω)) =
      P.map (fun ω => restrictField U (a₂ ω) (fun k => b₂ k ω))) :
    P.map (fun ω => restrictField U (a₁ ω) (fun _ _ => 0)) =
      P.map (fun ω => restrictField U (a₂ ω) (fun _ _ => 0)) := by
  let f : (BoundedBorel U → PDE.Mat d × (ℕ → PDE.Vec d)) →
      (BoundedBorel U → PDE.Mat d × (ℕ → PDE.Vec d)) := fun g E => ((g E).1, 0)
  have hf : Measurable f :=
    Measurable.of_eval fun E => (measurable_fst.comp (measurable_pi_apply E)).prodMk measurable_const
  have he (a' : PDE.Vec d → PDE.Mat d) (bs' : ℕ → PDE.Vec d → PDE.Vec d) :
      f (restrictField U a' bs') = restrictField U a' (fun _ _ => 0) := by
    funext E
    simp [f, restrictField]
    rfl
  have hmap := congrArg (Measure.map f) h
  rw [Measure.map_map hf (measurable_restrictField h₁ U),
    Measure.map_map hf (measurable_restrictField h₂ U)] at hmap
  simpa only [Function.comp_def, he] using hmap

/-- Removing the drift coordinates preserves the coefficient's translation law. -/
theorem stage_zero_coefficient_stationary (henv : IsRandomEnvironment a bs)
    (hstat : Stationarity P a bs) :
    Stationarity P a (fun _ _ _ => 0) := by
  intro z
  have hshift (f : Ω × PDE.Vec d → PDE.Vec d) (hf : Measurable f) :
      Measurable fun q : Ω × PDE.Vec d => f (q.1, q.2 + latticePoint z) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  have hshiftA : Measurable (Function.uncurry fun ω x => a ω (x + latticePoint z)) :=
    henv.1.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  exact map_restrictField_zero ⟨hshiftA, fun k => hshift _ (henv.2 k)⟩ henv (hstat z)

/-- Removing the drift coordinates preserves the coefficient's signed-permutation law. -/
theorem stage_zero_coefficient_symmetric (henv : IsRandomEnvironment a bs)
    (hsym : SignedPermutationSymmetry P a bs) :
    SignedPermutationSymmetry P a (fun _ _ _ => 0) := by
  intro R hR
  have hmv (M : PDE.Mat d) : Continuous fun x : PDE.Vec d => PDE.matVecMul M x :=
    continuous_const.matrix_mulVec continuous_id
  have ht : Measurable fun q : Ω × PDE.Vec d => (q.1, PDE.matVecMul R q.2) :=
    measurable_fst.prodMk ((hmv R).measurable.comp measurable_snd)
  have hm : Continuous fun A : PDE.Mat d => Rᵀ * A * R :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hc : IsRandomEnvironment
      (fun ω x => Rᵀ * a ω (PDE.matVecMul R x) * R)
      (fun m ω x => PDE.matVecMul Rᵀ (bs m ω (PDE.matVecMul R x))) :=
    ⟨hm.measurable.comp (henv.1.comp ht),
      fun m => (hmv Rᵀ).measurable.comp ((henv.2 m).comp ht)⟩
  change P.map (fun ω => restrictField univ
    (fun x => Rᵀ * a ω (PDE.matVecMul R x) * R) (fun _ _ => Rᵀ *ᵥ 0)) = _
  rw [Matrix.mulVec_zero]
  exact map_restrictField_zero hc henv (hsym R hR)

omit [MeasurableSpace Ω] in
private theorem fieldSigma_zero_le (m : ℕ) (U : Set (PDE.Vec d)) :
    fieldSigma a (fun _ _ _ => 0) m U ≤ fieldSigma a bs m U := by
  let f : (BoundedBorel U → PDE.Mat d × (Fin (m + 1) → PDE.Vec d)) →
      (BoundedBorel U → PDE.Mat d × (Fin (m + 1) → PDE.Vec d)) := fun g E => ((g E).1, 0)
  have hf : Measurable f :=
    Measurable.of_eval fun E => (measurable_fst.comp (measurable_pi_apply E)).prodMk measurable_const
  let g := fun ω (E : BoundedBorel U) =>
    ((restrictField U (a ω) (fun k => bs k ω) E).1,
      fun k : Fin (m + 1) => (restrictField U (a ω) (fun j => bs j ω) E).2 k)
  have hg : fieldSigma a (fun _ _ _ => 0) m U = MeasurableSpace.comap (f ∘ g) inferInstance := by
    unfold fieldSigma
    apply congrArg (fun F => MeasurableSpace.comap F inferInstance)
    funext ω E
    simp [f, g, restrictField]
    rfl
  rw [hg, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

/-- The coefficient alone inherits the unit range from (A3) at level zero. -/
theorem stage_zero_coefficient_indep {η α : ℝ} (hscale : ScaleDecomposition P 1 η α a bs)
    (U V : Set (PDE.Vec d)) (hU : IsOpen U) (hV : IsOpen V)
    (hsep : ∃ r : ℝ, 1 < r ∧ ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y) :
    Indep (fieldSigma a (fun _ _ _ => 0) 0 U) (fieldSigma a (fun _ _ _ => 0) 0 V) P :=
  indep_of_indep_of_le_left
    (indep_of_indep_of_le_right ((hscale 0).1 U V hU hV (by simpa only [pow_zero] using hsep))
      (fieldSigma_zero_le 0 V)) (fieldSigma_zero_le 0 U)

/-- An almost surely equal coefficient representative preserves the joint stationarity law. -/
theorem stage_zero_stationary_congr (hstat : Stationarity P a bs) (hc : c =ᵐ[P] a) :
    Stationarity P c bs := by
  intro z
  exact (Measure.map_congr (hc.mono fun ω hω => by simp only [hω])).trans
    ((hstat z).trans (Measure.map_congr (hc.symm.mono fun ω hω => by simp only [hω])))

/-- An almost surely equal coefficient representative preserves the joint symmetry law. -/
theorem stage_zero_symmetric_congr (hsym : SignedPermutationSymmetry P a bs) (hc : c =ᵐ[P] a) :
    SignedPermutationSymmetry P c bs := by
  intro R hR
  exact (Measure.map_congr (hc.mono fun ω hω => by simp only [hω])).trans
    ((hsym R hR).trans (Measure.map_congr (hc.symm.mono fun ω hω => by simp only [hω])))

/-- An almost surely equal coefficient representative preserves (A3). -/
theorem stage_zero_scale_congr {η α : ℝ} (hscale : ScaleDecomposition P 1 η α a bs)
    (hc : c =ᵐ[P] a) : ScaleDecomposition P 1 η α c bs := by
  intro m
  refine ⟨fun U V hU hV hsep => ?_, (hscale m).2⟩
  let f (W : Set (PDE.Vec d)) (A : Ω → PDE.Vec d → PDE.Mat d) (ω : Ω)
      (E : BoundedBorel W) :=
    ((restrictField W (A ω) (fun k => bs k ω) E).1,
      fun k : Fin (m + 1) => (restrictField W (A ω) (fun j => bs j ω) E).2 k)
  have hf (W : Set (PDE.Vec d)) : f W a =ᵐ[P] f W c :=
    hc.symm.mono fun ω hω => by simp only [f, hω]
  have hi : IndepFun (f U a) (f V a) P := (hscale m).1 U V hU hV hsep
  exact hi.congr (hf U) (hf V)

/-- Increasing the upper ellipticity parameter preserves (A2). -/
theorem stage_zero_ellipticity_mono {Lam Lam' : ℝ} (hLam : 0 < Lam) (hLe : Lam ≤ Lam')
    (h : Ellipticity P 1 Lam a) : Ellipticity P 1 Lam' a :=
  h.mono fun _ hw => hw.mono fun _ hx ξ =>
    ⟨(hx ξ).1, (mul_le_mul_of_nonneg_right (inv_anti₀ hLam hLe) (PDE.vecNormSq_nonneg ξ)).trans
      (hx ξ).2⟩

end IsotropicDrift.Construction

end
