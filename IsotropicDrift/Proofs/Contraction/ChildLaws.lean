/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.ChildLaw
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.FieldSigma
public import PDEFoundation.Ambient.CoefficientField
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import PDEFoundation.Measure.AffineVolume

/-! # Centered coefficient laws on the child cubes

Integer translations preserve the centered law. The full centered datum,
including the zero drift coordinates, is measurable for the local
stage-zero sigma-algebra on its physical child cube.
-/

public section

open PDE MeasureTheory ProbabilityTheory Set Matrix

namespace IsotropicDrift.Proofs.Contraction

open Foundations

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a c : Ω → CoeffField d}

/-- A change on a probability-null family of realizations preserves stationarity. -/
theorem stationarity_congr (h : Stationarity P a (fun _ _ _ => 0)) (he : c =ᵐ[P] a) :
    Stationarity P c (fun _ _ _ => 0) := by
  intro z
  let htr (b : Ω → CoeffField d) := fun ω => restrictField Set.univ
    (fun x => b ω (x + latticePoint z)) (fun _ _ => 0)
  let hglobal (b : Ω → CoeffField d) := fun ω => restrictField Set.univ (b ω) (fun _ _ => 0)
  change P.map (htr c) = P.map (hglobal c)
  exact (Measure.map_congr (he.mono fun ω hw =>
    show htr c ω = htr a ω by simp only [htr, hw])).trans <|
      (show P.map (htr a) = P.map (hglobal a) from h z).trans <| Measure.map_congr (he.symm.mono fun ω hw =>
        show hglobal a ω = hglobal c ω by simp only [hglobal, hw])

/-- The same null modification preserves signed-permutation symmetry. -/
theorem signedPermutationSymmetry_congr (h : SignedPermutationSymmetry P a (fun _ _ _ => 0))
    (he : c =ᵐ[P] a) : SignedPermutationSymmetry P c (fun _ _ _ => 0) := by
  intro R hR
  let f (b : Ω → CoeffField d) := fun ω => restrictField Set.univ
    (fun x => Rᵀ * b ω (matVecMul R x) * R) (fun _ _ => matVecMul Rᵀ 0)
  let g (b : Ω → CoeffField d) := fun ω => restrictField Set.univ (b ω) (fun _ _ => 0)
  exact (Measure.map_congr (he.mono fun ω hw =>
    show f c ω = f a ω by simp only [f, hw])).trans <|
      (h R hR).trans <| Measure.map_congr (he.symm.mono fun ω hw =>
        show g a ω = g c ω by simp only [g, hw])

/-- The translate of a centered cube is the cube with the translated center. -/
theorem translateSet_centered_cube (z : Vec d) (R : ℝ) :
    translateSet z (cube 0 R) = cube z R := by
  ext y
  rw [mem_translateSet_iff_sub_mem]
  change (∀ i ∈ (univ : Set (Fin d)), (y - z) i ∈ Ioo ((0 : Vec d) i - R / 2) ((0 : Vec d) i + R / 2)) ↔
    (∀ i ∈ (univ : Set (Fin d)), y i ∈ Ioo (z i - R / 2) (z i + R / 2))
  simp only [Pi.sub_apply, Pi.zero_apply, mem_Ioo, mem_univ, true_implies, zero_sub, zero_add]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
    fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩

private def translatedBorel (z : Vec d) {R : ℝ} (E : BoundedBorel (cube (0 : Vec d) R)) :
    BoundedBorel (cube z R) :=
  ⟨translateSet z E.1,
    (Homeomorph.addRight z).measurableEmbedding.measurableSet_image.mpr E.2.1 |>.congr
      (image_addRight_eq_translateSet z E.1),
    by
      rw [← image_addRight_eq_translateSet]
      exact (isometry_add_right z).lipschitzWith.isBounded_image E.2.2.1,
    fun x hx => by
      rw [← translateSet_centered_cube]
      exact mem_translateSet_iff_sub_mem.2
        (E.2.2.2 (mem_translateSet_iff_sub_mem.1 hx))⟩

omit [MeasurableSpace Ω] in
private theorem measurable_centeredCoefficientDatum_fieldSigma (z : Vec d) (R : ℝ) :
    Measurable[fieldSigma a (fun _ _ _ => 0) 0 (cube z R)]
      (fun ω => centeredCoefficientDatum z R (a ω)) := by
  let _ : MeasurableSpace Ω := fieldSigma a (fun _ _ _ => 0) 0 (cube z R)
  let ξ := fun ω (E : BoundedBorel (cube z R)) =>
    ((restrictField (cube z R) (a ω) (fun _ _ => 0) E).1, fun k : Fin (0 + 1) =>
      (restrictField (cube z R) (a ω) (fun _ _ => 0) E).2 k)
  have hξ : Measurable[fieldSigma a (fun _ _ _ => 0) 0 (cube z R)] ξ := comap_measurable _
  refine Measurable.of_eval fun E => (Measurable.prodMk ?_ ?_)
  · have he : (fun ω => (centeredCoefficientDatum z R (a ω) E).1) =
        fun ω => (ξ ω (translatedBorel z E)).1 := by
      funext ω
      ext i j
      simp only [centeredCoefficientDatum, restrictField, of_apply, ξ, translatedBorel]
      simpa only [add_comm z] using setIntegral_comp_addRight_translateSet z E.1
        (fun x => a ω x i j)
    change Measurable (fun ω => (centeredCoefficientDatum z R (a ω) E).1)
    rw [he]
    exact measurable_fst.comp ((measurable_pi_apply _).comp hξ)
  · have he : (fun ω => (centeredCoefficientDatum z R (a ω) E).2) = fun _ => 0 := by
      funext ω m i
      exact integral_zero _ _
    change Measurable (fun ω => (centeredCoefficientDatum z R (a ω) E).2)
    rw [he]
    exact measurable_const

/-- The unit range of the original environment gives independent centered
data on separated open child cubes, including after a null modification. -/
theorem indepFun_centeredCoefficientDatum (he : c =ᵐ[P] a) {z z' : Vec d} {R : ℝ}
    (h : Indep (fieldSigma a (fun _ _ _ => 0) 0 (cube z R))
      (fieldSigma a (fun _ _ _ => 0) 0 (cube z' R)) P) :
    IndepFun (fun ω => centeredCoefficientDatum z R (c ω))
      (fun ω => centeredCoefficientDatum z' R (c ω)) P := by
  have ha : IndepFun (fun ω => centeredCoefficientDatum z R (a ω))
      (fun ω => centeredCoefficientDatum z' R (a ω)) P :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left h
      (measurable_centeredCoefficientDatum_fieldSigma z R).comap_le)
      (measurable_centeredCoefficientDatum_fieldSigma z' R).comap_le
  exact ha.congr (he.symm.mono fun _ hx => congrArg _ hx)
    (he.symm.mono fun _ hx => congrArg _ hx)

/-- Centered data at lattice centers have the same law as at the origin. -/
theorem identDistrib_centeredCoefficientDatum (hm : Measurable (Function.uncurry a))
    (hstat : Stationarity P a (fun _ _ _ => 0)) (z : Fin d → ℤ) (R : ℝ) :
    IdentDistrib (fun ω => centeredCoefficientDatum (latticePoint z) R (a ω))
      (fun ω => centeredCoefficientDatum 0 R (a ω)) P P := by
  let v := latticePoint z
  let a' : Ω → CoeffField d := fun ω x => a ω (x + v)
  have ha' : Measurable (Function.uncurry a') :=
    hm.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  let f (E : BoundedBorel (cube (0 : Vec d) R)) : BoundedBorel (univ : Set (Vec d)) :=
    ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩
  have hId : IdentDistrib (fun ω => restrictField univ (a' ω) (fun _ _ => 0))
      (fun ω => restrictField univ (a ω) (fun _ _ => 0)) P P :=
    ⟨(measurable_restrictField ⟨ha', fun _ => measurable_const⟩ univ).aemeasurable,
      (measurable_restrictField ⟨hm, fun _ => measurable_const⟩ univ).aemeasurable, hstat z⟩
  have hcomp := hId.comp (show Measurable (fun s E => s (f E)) from
    Measurable.of_eval fun E => measurable_pi_apply (f E))
  convert hcomp using 1
  · funext ω E
    simp only [centeredCoefficientDatum, Function.comp_def, restrictField, a', v,
      add_comm (latticePoint z)]
    rfl
  · funext ω E
    simp only [centeredCoefficientDatum, Function.comp_def, zero_add]
    rfl

end IsotropicDrift.Proofs.Contraction

end
