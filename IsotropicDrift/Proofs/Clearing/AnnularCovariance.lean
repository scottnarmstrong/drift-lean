/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.FormulaIsometry
public import IsotropicDrift.Proofs.Clearing.AnnularOperator
public import Homogenization.Geometry.SignedPermutation
import IsotropicDrift.Proofs.Clearing.CanonicalCutoff
import IsotropicDrift.Proofs.Clearing.FormulaAlgebra
import IsotropicDrift.Proofs.Clearing.RemovalRelabel
import PDEFoundation.Geometry.EuclideanBall.Topology

/-! # Covariance of the finite annular construction

Translations by `ℤ^d` and signed permutations act on the balls, the annulus
centre and the datum; the equations of the local construction are carried
along (Section 8). -/

public section

open PDE Set MeasureTheory IsotropicDrift.Foundations
open IsotropicDrift.Foundations.Clearing IsotropicDrift.Foundations.Poincare

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The rigid motion `y ↦ O y + z` of a signed permutation and a lattice
vector. -/
theorem exists_clearing_lattice_motion {O : Mat d}
    (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ) :
    ∃ T : ClearingMotion d, (∀ y, T.point y = actPoint O z y) ∧
      (∀ F : Vec d → Vec d, T.vector F = actVec O z F) ∧
      (∀ g : Vec d → ℝ, T.scalar g = actScalar O z g) := by
  have hOt : O.transpose * O = 1 := hO.transpose_mul_self
  have hOO : O * O.transpose = 1 := hO.mul_transpose_self
  have hleft (a : Vec d) : matVecMul O.transpose (matVecMul O a) = a := by
    change O.transpose.mulVec (O.mulVec a) = a
    rw [Matrix.mulVec_mulVec, hOt, Matrix.one_mulVec]
  have hright (a : Vec d) : matVecMul O (matVecMul O.transpose a) = a := by
    change O.mulVec (O.transpose.mulVec a) = a
    rw [Matrix.mulVec_mulVec, hOO, Matrix.one_mulVec]
  let L : Vec d ≃ₗ[ℝ] Vec d :=
    { Matrix.mulVecLin O with
      invFun := fun a => matVecMul O.transpose a
      left_inv := hleft
      right_inv := hright }
  let e : Vec d ≃L[ℝ] Vec d := L.toContinuousLinearEquiv
  let P : Vec d ≃ₜ Vec d := e.toHomeomorph.trans (Homeomorph.addRight (latticePoint z))
  have hdot (a b : Vec d) : vecDot (matVecMul O a) (matVecMul O b) = vecDot a b := by
    change (O.mulVec a) ⬝ᵥ (O.mulVec b) = a ⬝ᵥ b
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hOt,
      Matrix.one_mulVec]
  have hvol : MeasurePreserving P volume volume := by
    have h₁ := Homogenization.measurePreserving_matVecMul_signedPermutation hO
    have h₂ := measurePreserving_add_right (volume : Measure (Vec d)) (latticePoint z)
    exact h₂.comp h₁
  let T : ClearingMotion d :=
    { point := P
      lin := e
      shift := latticePoint z
      point_apply := fun _ => rfl
      dot_lin := hdot
      volume_point := hvol }
  have hsymm (y : Vec d) : T.point.symm y = matVecMul O.transpose (y - latticePoint z) := by
    rw [T.symm_apply]
    rfl
  refine ⟨T, fun _ => rfl, fun F => ?_, fun g => ?_⟩
  · funext y
    change T.lin (F (T.point.symm y)) = _
    rw [hsymm]
    rfl
  · funext y
    change g (T.point.symm y) = _
    rw [hsymm]
    rfl

namespace ClearingMotion

variable (T : ClearingMotion d)

theorem sqDist_point (a b : Vec d) :
    euclideanSqDist (T.point a) (T.point b) = euclideanSqDist a b := by
  unfold euclideanSqDist vecNormSq
  rw [T.point_apply, T.point_apply, add_sub_add_right_eq_sub, ← map_sub, T.dot_lin]

theorem sqDist_point_right (y b : Vec d) :
    euclideanSqDist y (T.point b) = euclideanSqDist (T.point.symm y) b := by
  conv_lhs => rw [← T.point.apply_symm_apply y]
  exact T.sqDist_point _ _

theorem mem_ball_point (y p : Vec d) (r : ℝ) :
    y ∈ euclideanBall (T.point p) r ↔ T.point.symm y ∈ euclideanBall p r := by
  change euclideanSqDist y (T.point p) < r ^ 2 ↔ euclideanSqDist (T.point.symm y) p < r ^ 2
  rw [T.sqDist_point_right]

theorem mem_closedBall_point (y p : Vec d) (r : ℝ) :
    y ∈ euclideanClosedBall (T.point p) r ↔ T.point.symm y ∈ euclideanClosedBall p r := by
  change euclideanSqDist y (T.point p) ≤ r ^ 2 ↔ euclideanSqDist (T.point.symm y) p ≤ r ^ 2
  rw [T.sqDist_point_right]

theorem mem_image_iff (U : Set (Vec d)) (y : Vec d) :
    y ∈ T.point '' U ↔ T.point.symm y ∈ U := by
  rw [T.point.image_eq_preimage_symm]
  rfl

theorem image_closedBall (p : Vec d) (r : ℝ) :
    T.point '' euclideanClosedBall p r = euclideanClosedBall (T.point p) r := by
  ext y
  rw [T.mem_image_iff, T.mem_closedBall_point]

theorem cutoff_point (p : Vec d) (r R : ℝ) :
    canonicalBallCutoff (T.point p) r R = T.scalar (canonicalBallCutoff p r R) := by
  funext y
  unfold scalar canonicalBallCutoff
  simp only [Function.comp_apply, ballCutoffArgument, T.sqDist_point_right]

theorem eAnnulus_point (x : Vec d) (a b : ℝ) :
    eAnnulus (T.point x) a b = T.point '' eAnnulus x a b := by
  ext y
  rw [T.mem_image_iff]
  have h : vecEuclideanNorm (y - T.point x) = vecEuclideanNorm (T.point.symm y - x) := by
    conv_lhs => rw [← T.point.apply_symm_apply y]
    exact T.norm_point_sub _ _
  change (a < vecEuclideanNorm (y - T.point x) ∧ vecEuclideanNorm (y - T.point x) < b) ↔
    (a < vecEuclideanNorm (T.point.symm y - x) ∧ vecEuclideanNorm (T.point.symm y - x) < b)
  rw [h]

end ClearingMotion

variable {O : Mat d} {z : Fin d → ℤ} {T : ClearingMotion d}

private theorem act_injective (hT : ∀ y, T.point y = actPoint O z y) :
    Function.Injective (Label.act (d := d) O z) := by
  intro a b h
  have hc : T.point a.center = T.point b.center := by
    rw [hT, hT]
    exact congrArg Label.center h
  have hr := congrArg Label.radius h
  have hg := congrArg Label.generation h
  cases a
  cases b
  exact Label.mk.injEq .. ▸ ⟨T.point.injective hc, hr, hg⟩

private theorem act_ball (hT : ∀ y, T.point y = actPoint O z y) (β : Label d) :
    eBall (Label.act O z β).center (Label.act O z β).radius =
      T.point '' eBall β.center β.radius := by
  have h := T.eAnnulus_point β.center
  ext y
  rw [T.mem_image_iff]
  change vecEuclideanNorm (y - actPoint O z β.center) < β.radius ↔
    vecEuclideanNorm (T.point.symm y - β.center) < β.radius
  rw [← hT]
  conv_lhs => rw [← T.point.apply_symm_apply y]
  rw [T.norm_point_sub]

/-- The moved obstacle is the image of the obstacle. -/
theorem obstacleSet_act (hT : ∀ y, T.point y = actPoint O z y) (Bs : Set (Label d)) :
    obstacleSet (Label.act O z '' Bs) = T.point '' obstacleSet Bs := by
  unfold obstacleSet ballsSet
  rw [T.point.image_closure, biUnion_image, image_iUnion₂]
  exact congrArg closure (iUnion₂_congr fun β _ => act_ball hT β)

private theorem labelsMeeting_act (hT : ∀ y, T.point y = actPoint O z y)
    (Bs : Set (Label d)) (x : Vec d) (R : ℝ) :
    labelsMeeting (clearAplus (actPoint O z x) R) (Label.act O z '' Bs) =
      Label.act O z '' labelsMeeting (clearAplus x R) Bs := by
  have hmeet (β : Label d) :
      (eBall (Label.act O z β).center (Label.act O z β).radius ∩
        clearAplus (actPoint O z x) R).Nonempty ↔
      (eBall β.center β.radius ∩ clearAplus x R).Nonempty := by
    rw [act_ball hT, ← hT]
    unfold clearAplus
    rw [T.eAnnulus_point, ← image_inter T.point.injective, image_nonempty]
  ext γ
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, h⟩
    exact ⟨β, ⟨hβ, (hmeet β).mp h⟩, rfl⟩
  · rintro ⟨β, ⟨hβ, h⟩, rfl⟩
    exact ⟨⟨β, hβ, rfl⟩, (hmeet β).mpr h⟩

/-- The finite encounter list moves with the balls. -/
theorem annularEncounterList_act [DecidableEq (Label d)]
    (hT : ∀ y, T.point y = actPoint O z y) {Bs : Set (Label d)} {x : Vec d} {R : ℝ}
    (F : Finset (Label d)) (hF : (↑F : Set (Label d)) = labelsMeeting (clearAplus x R) Bs) :
    annularEncounterList (Label.act O z '' Bs) (actPoint O z x) R =
      F.image (Label.act O z) :=
  annularEncounterList_eq _ (by rw [Finset.coe_image, hF, labelsMeeting_act hT])

/-- The datum on the source region moves with the obstacle. -/
theorem clearing_source_act (hT : ∀ y, T.point y = actPoint O z y) (Bs : Set (Label d))
    (x : Vec d) (R : ℝ) (g : Vec d → ℝ) :
    (clearA (actPoint O z x) R \ obstacleSet (Label.act O z '' Bs)).indicator
        (T.scalar g) =
      T.scalar ((clearA x R \ obstacleSet Bs).indicator g) := by
  have hset : clearA (actPoint O z x) R \ obstacleSet (Label.act O z '' Bs) =
      T.point '' (clearA x R \ obstacleSet Bs) := by
    rw [image_sdiff T.point.injective, obstacleSet_act hT, ← hT]
    unfold clearA
    rw [T.eAnnulus_point]
  funext y
  rw [hset]
  by_cases hy : T.point.symm y ∈ clearA x R \ obstacleSet Bs
  · rw [indicator_of_mem ((T.mem_image_iff _ _).mpr hy)]
    unfold ClearingMotion.scalar
    rw [indicator_of_mem hy]
  · rw [indicator_of_notMem (mt (T.mem_image_iff _ _).mp hy)]
    unfold ClearingMotion.scalar
    rw [indicator_of_notMem hy]

/-- The solutions of the finite annular formula are covariant. -/
theorem HasAnnularCurrentFormula.act [DecidableEq (Label d)]
    (hT : ∀ y, T.point y = actPoint O z y) {F : Finset (Label d)} {x : Vec d} {R : ℝ}
    {k : ℕ} {f : Vec d → ℝ} {G : Vec d → Vec d}
    (hG : HasAnnularCurrentFormula F x R k f G) :
    HasAnnularCurrentFormula (F.image (Label.act O z)) (actPoint O z x) R k
      (T.scalar f) (T.vector G) := by
  classical
  let F' := F.image (Label.act O z)
  let x' := actPoint O z x
  have hmap (a : F) : Label.act O z a.val ∈ F' := Finset.mem_image_of_mem _ a.property
  let a (b : F) : F' := ⟨Label.act O z b.val, hmap b⟩
  have ha : Function.Bijective a := by
    refine ⟨fun b c h => Subtype.ext (act_injective hT (congrArg Subtype.val h)), ?_⟩
    rintro ⟨γ, hγ⟩
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
    exact ⟨⟨β, hβ⟩, rfl⟩
  let E : F' ≃ F := (Equiv.ofBijective a ha).symm
  have hE (i : F') : i.val = Label.act O z (E i).val := by
    have h : a (E i) = i := (Equiv.ofBijective a ha).apply_symm_apply i
    exact (congrArg Subtype.val h).symm
  have hc (i : F') : i.val.center = T.point (E i).val.center := by
    rw [hT, hE i]
    rfl
  have hr (i : F') : i.val.radius = (E i).val.radius := by
    rw [hE i]
    rfl
  have hg (i : F') : i.val.generation = (E i).val.generation := by
    rw [hE i]
    rfl
  have hA : clearA x' R = T.point '' clearA x R := by
    change eAnnulus (actPoint O z x) _ _ = T.point '' eAnnulus x _ _
    rw [← hT, T.eAnnulus_point]
  have hS : closure (clearA x' R) = T.point '' closure (clearA x R) := by
    rw [hA, T.point.image_closure]
  have hP (i : F') : i ∈ annularProcessed F' x' R k ↔ E i ∈ annularProcessed F x R k := by
    unfold annularProcessed
    rw [hS]
    exact mem_removalProcessed_relabel T.point.injective T.image_closedBall E _ _ _ _ _ _
      hc hr hg k _ i
  let P := annularProcessed F x R k
  let P' := annularProcessed F' x' R k
  let : Fintype P := Fintype.ofFinite P
  let : Fintype P' := Fintype.ofFinite P'
  let EP : P' ≃ P := E.subtypeEquiv hP
  have hcP (i : P') : i.val.val.center = T.point (EP i).val.val.center := hc i.val
  have hrP (i : P') : i.val.val.radius = (EP i).val.val.radius := hr i.val
  have hdate (i : P') : annularDate (EP i) = annularDate i :=
    Fin.ext (hg i.val).symm
  have hζ (i : P') : annularCutoff i.val.val = T.scalar (annularCutoff (EP i).val.val) := by
    unfold annularCutoff
    rw [hcP, hrP, T.cutoff_point]
  have hW (i : P') : annularCrescent i = T.point '' annularCrescent (EP i) := by
    ext y
    rw [T.mem_image_iff]
    have hD (l : F') : y ∈ euclideanClosedBall l.val.center l.val.radius ↔
        T.point.symm y ∈ euclideanClosedBall (E l).val.center (E l).val.radius := by
      rw [hc, hr, T.mem_closedBall_point]
    have hB : y ∈ euclideanBall i.val.val.center (2 * i.val.val.radius) ↔
        T.point.symm y ∈ euclideanBall (EP i).val.val.center (2 * (EP i).val.val.radius) := by
      rw [hcP, hrP, T.mem_ball_point]
    have hO : (y ∈ ⋃ l : {l : F' // l ∉ P'}, euclideanClosedBall l.val.val.center
          l.val.val.radius) ↔
        T.point.symm y ∈ ⋃ l : {l : F // l ∉ P}, euclideanClosedBall l.val.val.center
          l.val.val.radius := by
      simp only [mem_iUnion]
      exact (E.subtypeEquiv (fun l => not_congr (hP l))).exists_congr fun l => hD l.val
    have hOld : (y ∈ ⋃ l : {l : P' // (annularDate i).val < (annularDate l).val},
          euclideanClosedBall l.val.val.val.center l.val.val.val.radius) ↔
        T.point.symm y ∈ ⋃ l : {l : P // (annularDate (EP i)).val < (annularDate l).val},
          euclideanClosedBall l.val.val.val.center l.val.val.val.radius := by
      simp only [mem_iUnion]
      have hlt (l : P') : (annularDate i).val < (annularDate l).val ↔
          (annularDate (EP i)).val < (annularDate (EP l)).val := by
        rw [hdate, hdate]
      exact (EP.subtypeEquiv hlt).exists_congr fun l => hD l.val.val
    exact and_congr hB (not_congr (or_congr (hD i.val) (or_congr hO hOld)))
  have hζd (i : P) : Differentiable ℝ (annularCutoff i.val.val) := by
    have h : ContDiff ℝ (⊤ : ℕ∞) (annularCutoff i.val.val) := by
      unfold annularCutoff canonicalBallCutoff
      exact smoothTransitionProfile.smooth.comp (by
        unfold ballCutoffArgument euclideanSqDist vecNormSq vecDot
        fun_prop)
    exact h.differentiable (by simp)
  obtain ⟨u, h, hu, hTup, rfl⟩ := hG
  obtain ⟨w, _, hwg⟩ := T.exists_pushforward hA u
  have hJ : (clearA x' R).indicator w.grad =
      T.vector ((clearA x R).indicator u.grad) := by
    rw [show w.grad = T.vector u.grad from funext hwg, T.indicator_push hA]
  have hTup' := removalTuple_reindex EP (T.isRemovalTuple_push
    (date := fun i : P => annularDate i) (W := annularCrescent)
    (W' := fun i => T.point '' annularCrescent i) (fun _ => rfl) hζd hTup)
  have hd' : (fun i : P' => annularDate (EP i)) = annularDate := funext hdate
  have hW' : (fun i : P' => T.point '' annularCrescent (EP i)) = annularCrescent :=
    funext fun i => (hW i).symm
  have hζ' : (fun i : P' => T.scalar (annularCutoff (EP i).val.val)) =
      fun i : P' => annularCutoff i.val.val := funext fun i => (hζ i).symm
  rw [hd', hW', hζ'] at hTup'
  refine ⟨w, fun i => T.vector (h (EP i)), T.isWeakSolution_pushforward hA hu hwg, ?_⟩
  rw [hJ]
  refine ⟨hTup', ?_⟩
  have hinc := incomingCurrent_reindex EP (fun i : P => (annularDate i).val)
    (fun i : P => T.scalar (annularCutoff i.val.val))
    (T.vector ((clearA x R).indicator u.grad)) (fun i => T.vector (h i)) 8 k
  have hdn : (fun i : P' => (annularDate (EP i)).val) = fun i : P' => (annularDate i).val :=
    funext fun i => congrArg Fin.val (hdate i)
  rw [hdn, hζ'] at hinc
  rw [hinc, T.incomingCurrent_push]

end IsotropicDrift.Construction
