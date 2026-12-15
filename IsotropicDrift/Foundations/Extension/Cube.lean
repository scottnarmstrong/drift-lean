/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Homogenization.Sobolev.CubeEmbedding.Extension
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Ambient.EuclideanNorm
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Even reflection on boxes and cubes

Section 16 of an earlier version (in particular the folding map in the paper).
CoarseGraining's fold extension supplies the weak derivative on the tripled box.
We transfer it to the library Sobolev carrier and restrict to the doubled cube.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

private theorem basisVec_eq (i : Fin d) : PDE.basisVec i = Homogenization.basisVec i := rfl

private def toCG {U : Set (Vec d)} (u : H1Function U) : Homogenization.H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient i := by
    intro φ hφ hcomp hs
    simpa only [← basisVec_eq] using u.hasWeakGradient i φ hφ hcomp hs

private theorem fold_quasiMeasurePreserving (lo hi : Vec d) (hlt : ∀ i, lo i < hi i) :
    Measure.QuasiMeasurePreserving (Homogenization.Fold lo hi)
      (volumeOn (Homogenization.Box3 lo hi)) (volumeOn (Homogenization.Box lo hi)) where
  measurable := (Homogenization.continuous_Fold lo hi fun i => (hlt i).le).measurable
  absolutelyContinuous := by
    change (volume.restrict _).map _ ≪ volume.restrict _
    rw [Homogenization.map_Fold_restrict lo hi hlt]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _

private theorem eLpNorm_fold {lo hi : Vec d} (hlt : ∀ i, lo i < hi i)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volumeOn (Homogenization.Box lo hi))) :
    eLpNorm (f ∘ Homogenization.Fold lo hi) 2 (volumeOn (Homogenization.Box3 lo hi)) =
      ((3 : ℝ≥0∞) ^ d) ^ ((1 : ℝ) / 2) *
        eLpNorm f 2 (volumeOn (Homogenization.Box lo hi)) := by
  have heq := (fold_quasiMeasurePreserving lo hi hlt).ae_eq_comp hf.ae_eq_mk
  rw [eLpNorm_congr_ae heq, eLpNorm_congr_ae hf.ae_eq_mk]
  exact Homogenization.eLpNorm_foldComp hf.stronglyMeasurable_mk.measurable lo hi hlt

/-- The even reflection on the tripled box, with the sign of each normal derivative
reversed on the corresponding reflected slabs. -/
noncomputable def reflectBox {n : ℕ} (lo hi : Vec (n + 1)) (hlt : ∀ i, lo i < hi i)
    (u : H1Function (Homogenization.Box lo hi)) : H1Function (Homogenization.Box3 lo hi) := by
  let v := (Homogenization.foldExtension lo hi hlt (toCG u)).Eu
  let F := Homogenization.Fold lo hi
  let G : Vec (n + 1) → Vec (n + 1) :=
    fun x i => u.grad (F x) i * Homogenization.foldSign (lo i) (hi i) (x i)
  have hF := fold_quasiMeasurePreserving lo hi hlt
  have hv : u.toFun ∘ F =ᵐ[volumeOn (Homogenization.Box3 lo hi)] v.toFun :=
    hF.ae_eq_comp u.memL2.aestronglyMeasurable.ae_eq_mk
  have hg (i : Fin (n + 1)) :
      (fun x => G x i) =ᵐ[volumeOn (Homogenization.Box3 lo hi)] fun x => v.grad x i :=
    (hF.ae_eq_comp (u.gradMemL2 i).aestronglyMeasurable.ae_eq_mk).mono fun x hx =>
      congrArg (fun y : ℝ => y * Homogenization.foldSign (lo i) (hi i) (x i)) hx
  refine ⟨u.toFun ∘ F, G, v.memL2.ae_eq hv.symm,
    fun i => (v.gradMemL2 i).ae_eq (hg i).symm, ?_⟩
  intro i φ hφ hcomp hs
  change (∫ x, (u.toFun ∘ F) x * fderiv ℝ φ x (PDE.basisVec i)
    ∂volumeOn (Homogenization.Box3 lo hi)) =
    -∫ x, G x i * φ x ∂volumeOn (Homogenization.Box3 lo hi)
  rw [integral_congr_ae (hv.mono fun x hx => congrArg (· * _) hx),
    integral_congr_ae ((hg i).mono fun x hx => congrArg (· * _) hx), basisVec_eq]
  exact v.hasWeakGradient i φ hφ hcomp hs

/-- The open cube of half-side length r centered at c. -/
@[expose] def openCube (c : Vec d) (r : ℝ) : Set (Vec d) :=
  Homogenization.Box (fun i => c i - r) (fun i => c i + r)

private theorem openCube_subset_box3 (c : Vec d) {r : ℝ} (hr : 0 < r) :
    openCube c (2 * r) ⊆ Homogenization.Box3 (fun i => c i - r) (fun i => c i + r) := by
  intro x hx
  rw [Homogenization.Box3_eq_Box]
  apply mem_univ_pi.2
  intro i
  have h := mem_univ_pi.1 hx i
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Even reflection in every face from a cube of half-side r to its concentric
double. -/
noncomputable def reflectCube {n : ℕ} (c : Vec (n + 1)) {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube c r)) : H1Function (openCube c (2 * r)) :=
  (reflectBox (fun i => c i - r) (fun i => c i + r) (fun _ => by linarith) u).restrict
    (Homogenization.isOpen_Box _ _) (openCube_subset_box3 c hr)

/-- The doubled-cube extension is the coordinatewise even fold. -/
theorem reflectCube_toFun {n : ℕ} (c : Vec (n + 1)) {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube c r)) :
    (reflectCube c hr u).toFun =
      u.toFun ∘ Homogenization.Fold (fun i => c i - r) (fun i => c i + r) := by
  unfold reflectCube reflectBox
  rfl

/-- Each gradient component is folded with the sign of the corresponding axis reflection. -/
theorem reflectCube_grad {n : ℕ} (c : Vec (n + 1)) {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube c r)) (x : Vec (n + 1)) (i : Fin (n + 1)) :
    (reflectCube c hr u).grad x i =
      u.grad (Homogenization.Fold (fun j => c j - r) (fun j => c j + r) x) i *
        Homogenization.foldSign (c i - r) (c i + r) (x i) := by
  unfold reflectCube reflectBox
  rfl

/-- The reflected representatives of the value and weak gradient agree on the base cube. -/
theorem reflectCube_eq_on {n : ℕ} (c : Vec (n + 1)) {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube c r)) :
    EqOn (reflectCube c hr u).toFun u.toFun (openCube c r) ∧
      EqOn (reflectCube c hr u).grad u.grad (openCube c r) := by
  have hfold {x} (hx : x ∈ openCube c r) :
      Homogenization.Fold (fun i => c i - r) (fun i => c i + r) x = x :=
    Homogenization.Fold_of_mem fun i =>
      ⟨(mem_univ_pi.1 hx i).1.le, (mem_univ_pi.1 hx i).2.le⟩
  constructor
  · intro x hx
    rw [reflectCube_toFun, Function.comp_apply, hfold hx]
  · intro x hx
    funext i
    have hi := mem_univ_pi.1 hx i
    rw [reflectCube_grad, hfold hx, Homogenization.foldSign,
      ite_eq_right hi.1.not_gt, ite_eq_right hi.2.not_gt, mul_one]

/-- The reflected scalar has an L² bound with dimensional factor √(3^d). -/
theorem eLpNorm_reflectCube_le {n : ℕ} (c : Vec (n + 1)) {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube c r)) :
    eLpNorm (reflectCube c hr u).toFun 2 (volumeOn (openCube c (2 * r))) ≤
      ((3 : ℝ≥0∞) ^ (n + 1)) ^ ((1 : ℝ) / 2) * eLpNorm u.toFun 2 (volumeOn (openCube c r)) := by
  rw [reflectCube_toFun]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono (openCube_subset_box3 c hr) le_rfl)).trans_eq
    (eLpNorm_fold (fun _ => by linarith) u.memL2.aestronglyMeasurable)

/-- The reflected Euclidean gradient has an L² bound with dimensional factor √(3^d). -/
theorem eLpNorm_vecEuclideanNorm_reflectCube_grad_le {n : ℕ} (c : Vec (n + 1))
    {r : ℝ} (hr : 0 < r) (u : H1Function (openCube c r)) :
    eLpNorm (fun x => vecEuclideanNorm ((reflectCube c hr u).grad x)) 2
        (volumeOn (openCube c (2 * r))) ≤
      ((3 : ℝ≥0∞) ^ (n + 1)) ^ ((1 : ℝ) / 2) *
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn (openCube c r)) := by
  let F := Homogenization.Fold (fun i => c i - r) (fun i => c i + r)
  have hnorm (x : Vec (n + 1)) :
      vecEuclideanNorm ((reflectCube c hr u).grad x) = vecEuclideanNorm (u.grad (F x)) := by
    unfold vecEuclideanNorm
    congr 1
    simp only [vecNormSq_eq_sum_sq]
    apply Finset.sum_congr rfl
    intro i _
    rw [reflectCube_grad]
    change (u.grad (F x) i * Homogenization.foldSign (c i - r) (c i + r) (x i)) ^ 2 =
      (u.grad (F x) i) ^ 2
    unfold Homogenization.foldSign
    split_ifs <;> ring
  have hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (u.grad x))
      (volumeOn (openCube c r)) :=
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      ((aemeasurable_pi_iff.2 fun i =>
        (u.gradMemL2 i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
  rw [show (fun x => vecEuclideanNorm ((reflectCube c hr u).grad x)) =
    (fun x => vecEuclideanNorm (u.grad x)) ∘ F from funext hnorm]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono (openCube_subset_box3 c hr) le_rfl)).trans_eq
    (eLpNorm_fold (fun _ => by linarith) hm)

end IsotropicDrift.Foundations.Extension
