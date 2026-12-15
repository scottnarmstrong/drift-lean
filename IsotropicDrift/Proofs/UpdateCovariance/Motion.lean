/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Foundations.SweepCore.Motion
public import IsotropicDrift.Foundations.SweepCore.MotionFields
import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv

/-!
# The motions of Definition `d.local` used by the covariance of the update (Section 11)

A motion is `x ↦ O x + z` with `O` a signed permutation matrix and `z ∈ ℤ^d`. Integer
translations of the realization are the case `O = Id`, the action of a signed permutation `R`
is the case `O = Rᵗ`, `z = 0`. This file records how a motion acts on points, balls, lattice
sites, labels, holes, fields and integrals.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction IsotropicDrift.Foundations.SweepCore PDE

variable {d : ℕ}

/-- A motion `x ↦ O x + z` with `O` a signed permutation matrix and `z` an integer vector. -/
structure UpdCovMotion (d : ℕ) where
  O : PDE.Mat d
  z : Fin d → ℤ
  signed : Homogenization.IsSignedPermutationMatrix O

namespace UpdCovMotion

variable (g : UpdCovMotion d)

/-- The point action. -/
noncomputable def T : PDE.Vec d ≃ₜ PDE.Vec d := sweepMotion g.signed g.z

theorem T_apply (x : Vec d) : g.T x = actPoint g.O g.z x := sweepMotion_apply g.signed g.z x

theorem T_eq_add (x : Vec d) : g.T x = matVecMul g.O x + latticePoint g.z := g.T_apply x

theorem T_symm_apply (x : Vec d) : g.T.symm x = matVecMul g.O.transpose (x - latticePoint g.z) :=
  sweepMotion_symm_apply g.signed g.z x

theorem measurePreserving : MeasurePreserving g.T volume volume :=
  measurePreserving_sweepMotion g.signed g.z

theorem transpose_mul : g.O.transpose * g.O = 1 := g.signed.transpose_mul_self

theorem mul_transpose : g.O * g.O.transpose = 1 := g.signed.mul_transpose_self

theorem T_sub (x y : Vec d) : g.T x - g.T y = matVecMul g.O (x - y) :=
  sweepMotion_sub g.signed g.z x y

theorem norm_O (x : Vec d) : vecEuclideanNorm (matVecMul g.O x) = vecEuclideanNorm x :=
  norm_sweepMotion_linear g.signed x

theorem norm_T_sub (x y : Vec d) :
    vecEuclideanNorm (g.T x - g.T y) = vecEuclideanNorm (x - y) := by
  rw [g.T_sub, g.norm_O]

theorem dot_O (x y : Vec d) : vecDot (matVecMul g.O x) (matVecMul g.O y) = vecDot x y :=
  vecDot_sweepMotion_linear g.signed x y

/-! ### Scalar, vector and matrix fields at moved points -/

@[simp] theorem actScalar_T (f : Vec d → ℝ) (x : Vec d) : actScalar g.O g.z f (g.T x) = f x :=
  actScalar_sweepMotion g.signed g.z f x

theorem actVec_T (F : Vec d → Vec d) (x : Vec d) :
    actVec g.O g.z F (g.T x) = matVecMul g.O (F x) :=
  actVec_sweepMotion g.signed g.z F x

theorem actMat_T (M : Vec d → Mat d) (x : Vec d) :
    actMat g.O g.z M (g.T x) = g.O * M x * g.O.transpose :=
  actMat_sweepMotion g.signed g.z M x

/-- Equality of scalar fields may be checked at moved points. -/
theorem funext_T {β : Type*} {f f' : Vec d → β} (h : ∀ x, f (g.T x) = f' (g.T x)) : f = f' := by
  funext y
  obtain ⟨x, rfl⟩ := g.T.surjective y
  exact h x

theorem matVecMul_O_add (x y : Vec d) :
    matVecMul g.O (x + y) = matVecMul g.O x + matVecMul g.O y := Matrix.mulVec_add _ _ _

theorem matVecMul_O_sub (x y : Vec d) :
    matVecMul g.O (x - y) = matVecMul g.O x - matVecMul g.O y := Matrix.mulVec_sub _ _ _

theorem matVecMul_O_smul (c : ℝ) (x : Vec d) :
    matVecMul g.O (c • x) = c • matVecMul g.O x := Matrix.mulVec_smul _ _ _

@[simp] theorem matVecMul_O_zero : matVecMul g.O (0 : Vec d) = 0 := Matrix.mulVec_zero _

theorem matVecMul_O_sum {ι : Type*} (I : Finset ι) (f : ι → Vec d) :
    matVecMul g.O (∑ i ∈ I, f i) = ∑ i ∈ I, matVecMul g.O (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, matVecMul_O_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, g.matVecMul_O_add, ih]

/-- The linear part is injective. -/
theorem matVecMul_O_injective : Function.Injective (matVecMul g.O : Vec d → Vec d) := by
  intro x y h
  have h' := congrArg (fun v => g.O.transpose.mulVec v) h
  change g.O.transpose.mulVec (g.O.mulVec x) = g.O.transpose.mulVec (g.O.mulVec y) at h'
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, g.transpose_mul, Matrix.one_mulVec,
    Matrix.one_mulVec] at h'

/-- A `finsum` of vectors commutes with the linear part. -/
theorem matVecMul_O_finsum {ι : Sort*} (f : ι → Vec d) :
    matVecMul g.O (∑ᶠ i, f i) = ∑ᶠ i, matVecMul g.O (f i) := by
  let L : Vec d →+ Vec d :=
    { toFun := matVecMul g.O
      map_zero' := g.matVecMul_O_zero
      map_add' := g.matVecMul_O_add }
  exact L.map_finsum_of_injective g.matVecMul_O_injective f

/-- `(O A Oᵗ)(O v) = O (A v)`. -/
theorem matVecMul_conj (A : Mat d) (v : Vec d) :
    matVecMul (g.O * A * g.O.transpose) (matVecMul g.O v) = matVecMul g.O (matVecMul A v) := by
  change (g.O * A * g.O.transpose).mulVec (g.O.mulVec v) = g.O.mulVec (A.mulVec v)
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (g.O * A), g.transpose_mul, Matrix.mul_one,
    Matrix.mulVec_mulVec]

theorem transpose_conj (A : Mat d) :
    (g.O * A * g.O.transpose).transpose = g.O * A.transpose * g.O.transpose := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem conj_one : g.O * (1 : Mat d) * g.O.transpose = 1 := by
  rw [Matrix.mul_one, g.mul_transpose]

theorem conj_add (A B : Mat d) :
    g.O * (A + B) * g.O.transpose = g.O * A * g.O.transpose + g.O * B * g.O.transpose := by
  rw [Matrix.mul_add, Matrix.add_mul]

theorem conj_sub (A B : Mat d) :
    g.O * (A - B) * g.O.transpose = g.O * A * g.O.transpose - g.O * B * g.O.transpose := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem conj_smul (c : ℝ) (A : Mat d) :
    g.O * (c • A) * g.O.transpose = c • (g.O * A * g.O.transpose) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem conj_zero : g.O * (0 : Mat d) * g.O.transpose = 0 := by
  rw [Matrix.mul_zero, Matrix.zero_mul]

theorem conj_sum {ι : Type*} (I : Finset ι) (f : ι → Mat d) :
    g.O * (∑ i ∈ I, f i) * g.O.transpose = ∑ i ∈ I, g.O * f i * g.O.transpose := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

theorem conj_injective : Function.Injective (fun A : Mat d => g.O * A * g.O.transpose) := by
  intro A B h
  have h' := congrArg (fun M => g.O.transpose * M * g.O) h
  have e (C : Mat d) : g.O.transpose * (g.O * C * g.O.transpose) * g.O = C := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, g.transpose_mul, Matrix.one_mul, Matrix.mul_assoc,
      g.transpose_mul, Matrix.mul_one]
  rwa [e, e] at h'

theorem conj_finsum {ι : Sort*} (f : ι → Mat d) :
    g.O * (∑ᶠ i, f i) * g.O.transpose = ∑ᶠ i, g.O * f i * g.O.transpose := by
  let L : Mat d →+ Mat d :=
    { toFun := fun A => g.O * A * g.O.transpose
      map_zero' := g.conj_zero
      map_add' := g.conj_add }
  exact L.map_finsum_of_injective g.conj_injective f

/-! ### Coordinates: the permutation and the signs -/

/-- The permutation of the coordinates. -/
noncomputable def perm : Equiv.Perm (Fin d) := g.signed.choose

/-- The signs. -/
noncomputable def sgn : Fin d → ℝ := g.signed.choose_spec.choose

theorem sgn_cases (i : Fin d) : g.sgn i = 1 ∨ g.sgn i = -1 :=
  g.signed.choose_spec.choose_spec.1 i

theorem entry (i j : Fin d) : g.O i j = if i = g.perm j then g.sgn j else 0 :=
  g.signed.choose_spec.choose_spec.2 i j

theorem sgn_mul_self (i : Fin d) : g.sgn i * g.sgn i = 1 := by
  rcases g.sgn_cases i with h | h <;> rw [h] <;> norm_num

theorem abs_sgn (i : Fin d) : |g.sgn i| = 1 := by
  rcases g.sgn_cases i with h | h <;> rw [h] <;> norm_num

theorem coord_O (v : Vec d) (i : Fin d) : matVecMul g.O v (g.perm i) = g.sgn i * v i :=
  matVecMul_signed_apply g.entry v i

theorem coord_conj (M : Mat d) (i j : Fin d) :
    (g.O * M * g.O.transpose) (g.perm i) (g.perm j) = (g.sgn i * g.sgn j) * M i j :=
  conjugate_signed_apply g.entry M i j

theorem O_basisVec (i : Fin d) : matVecMul g.O (basisVec i) = g.sgn i • basisVec (g.perm i) := by
  funext k
  obtain ⟨j, rfl⟩ := g.perm.surjective k
  rw [g.coord_O]
  by_cases h : j = i
  · subst h
    simp only [basisVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
  · have h' : g.perm j ≠ g.perm i := fun e => h (g.perm.injective e)
    simp only [basisVec, Pi.smul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h', mul_zero,
      smul_zero]

/-! ### Lattice sites -/

theorem lattice_exists (w : Fin d → ℤ) : ∃ w' : Fin d → ℤ,
    latticePoint w' = g.T (latticePoint w) := by
  classical
  refine ⟨fun i => (if g.sgn (g.perm.symm i) = 1 then w (g.perm.symm i)
    else -w (g.perm.symm i)) + g.z i, ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := g.perm.surjective i
  have h : g.T (latticePoint w) (g.perm j) =
      g.sgn j * latticePoint w j + latticePoint g.z (g.perm j) := by
    rw [g.T_eq_add, Pi.add_apply, g.coord_O]
  rw [h]
  change (((if g.sgn (g.perm.symm (g.perm j)) = 1 then w (g.perm.symm (g.perm j))
    else -w (g.perm.symm (g.perm j))) + g.z (g.perm j) : ℤ) : ℝ) =
      g.sgn j * (w j : ℝ) + (g.z (g.perm j) : ℝ)
  rw [g.perm.symm_apply_apply, Int.cast_add]
  rcases g.sgn_cases j with h | h
  · simp only [h, ite_true, one_mul]
  · have h' : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp only [h, h', ite_false, Int.cast_neg, neg_one_mul]

theorem latticePoint_injective : Function.Injective (latticePoint (d := d)) := by
  intro a b h
  funext i
  exact Int.cast_injective (α := ℝ) (congrFun h i)

/-- The inverse motion `x ↦ Oᵗ x - Oᵗ z`. -/
noncomputable def inv : UpdCovMotion d where
  O := g.O.transpose
  z := fun i => if g.sgn i = 1 then -g.z (g.perm i) else g.z (g.perm i)
  signed := g.signed.transpose

private theorem latticePoint_inv_z :
    latticePoint g.inv.z = -matVecMul g.O.transpose (latticePoint g.z) := by
  classical
  apply g.matVecMul_O_injective
  have h : matVecMul g.O (-matVecMul g.O.transpose (latticePoint g.z)) =
      -latticePoint g.z := by
    change g.O.mulVec (-(g.O.transpose.mulVec (latticePoint g.z))) = _
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, g.mul_transpose, Matrix.one_mulVec]
  rw [h]
  funext k
  obtain ⟨j, rfl⟩ := g.perm.surjective k
  rw [g.coord_O]
  change g.sgn j * ((if g.sgn j = 1 then -g.z (g.perm j) else g.z (g.perm j) : ℤ) : ℝ) =
    -((g.z (g.perm j) : ℤ) : ℝ)
  rcases g.sgn_cases j with h | h
  · simp only [h, ite_true, one_mul, Int.cast_neg]
  · have h' : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp only [h, h', ite_false, neg_one_mul]

theorem inv_T (x : Vec d) : g.inv.T x = g.T.symm x := by
  rw [g.inv.T_eq_add, g.T_symm_apply, latticePoint_inv_z]
  change matVecMul g.O.transpose x + _ = matVecMul g.O.transpose (x - latticePoint g.z)
  change g.O.transpose.mulVec x + -(g.O.transpose.mulVec (latticePoint g.z)) =
    g.O.transpose.mulVec (x - latticePoint g.z)
  rw [Matrix.mulVec_sub, sub_eq_add_neg]

theorem inv_T_T (x : Vec d) : g.inv.T (g.T x) = x := by
  rw [g.inv_T, Homeomorph.symm_apply_apply]

theorem T_inv_T (x : Vec d) : g.T (g.inv.T x) = x := by
  rw [g.inv_T, Homeomorph.apply_symm_apply]

theorem inv_image_image (U : Set (Vec d)) : g.inv.T '' (g.T '' U) = U := by
  rw [image_image]
  simp only [g.inv_T_T, image_id']

theorem lattice_bijective :
    Function.Bijective (fun w : Fin d → ℤ => (g.lattice_exists w).choose) := by
  constructor
  · intro a b h
    have ha := (g.lattice_exists a).choose_spec
    have hb := (g.lattice_exists b).choose_spec
    have h' : g.T (latticePoint a) = g.T (latticePoint b) := by
      rw [← ha, ← hb]
      exact congrArg latticePoint h
    exact latticePoint_injective (g.T.injective h')
  · intro w
    obtain ⟨u, hu⟩ := g.inv.lattice_exists w
    refine ⟨u, latticePoint_injective ?_⟩
    rw [(g.lattice_exists u).choose_spec, hu, g.T_inv_T]

/-- The action on lattice sites. -/
noncomputable def lat : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
  Equiv.ofBijective _ g.lattice_bijective

theorem latticePoint_lat (w : Fin d → ℤ) : latticePoint (g.lat w) = g.T (latticePoint w) :=
  (g.lattice_exists w).choose_spec

/-! ### Balls, annuli, labels, holes -/

theorem image_eBall (x : Vec d) (r : ℝ) : g.T '' eBall x r = eBall (g.T x) r := by
  rw [g.T_apply]
  exact sweepMotion_image_eBall g.signed g.z x r

theorem mem_image_T {U : Set (Vec d)} {x : Vec d} : g.T x ∈ g.T '' U ↔ x ∈ U :=
  g.T.injective.mem_set_image

theorem mem_eBall_T {x c : Vec d} {r : ℝ} : g.T x ∈ eBall (g.T c) r ↔ x ∈ eBall c r := by
  rw [← g.image_eBall, g.mem_image_T]

theorem image_compl (U : Set (Vec d)) : g.T '' Uᶜ = (g.T '' U)ᶜ :=
  image_compl_eq g.T.bijective

theorem image_closure (U : Set (Vec d)) : g.T '' closure U = closure (g.T '' U) :=
  g.T.image_closure U

theorem image_eAnnulus (x : Vec d) (a b : ℝ) :
    g.T '' eAnnulus x a b = eAnnulus (g.T x) a b := by
  ext y
  obtain ⟨y, rfl⟩ := g.T.surjective y
  rw [g.mem_image_T]
  change _ ↔ a < vecEuclideanNorm (g.T y - g.T x) ∧ vecEuclideanNorm (g.T y - g.T x) < b
  rw [g.norm_T_sub]
  rfl

/-- The action on labels. -/
noncomputable def lab : Label d ≃ Label d where
  toFun β := ⟨g.T β.center, β.radius, β.generation⟩
  invFun β := ⟨g.T.symm β.center, β.radius, β.generation⟩
  left_inv β := by
    cases β
    simp only [Homeomorph.symm_apply_apply]
  right_inv β := by
    cases β
    simp only [Homeomorph.apply_symm_apply]

@[simp] theorem lab_center (β : Label d) : (g.lab β).center = g.T β.center := rfl

@[simp] theorem lab_radius (β : Label d) : (g.lab β).radius = β.radius := rfl

@[simp] theorem lab_generation (β : Label d) : (g.lab β).generation = β.generation := rfl

theorem lab_eq_act : (g.lab : Label d → Label d) = Label.act g.O g.z := by
  funext β
  change (⟨g.T β.center, β.radius, β.generation⟩ : Label d) =
    ⟨actPoint g.O g.z β.center, β.radius, β.generation⟩
  rw [g.T_apply]

theorem lab_eq_mapLabel : (g.lab : Label d → Label d) = mapLabel g.T := rfl

/-- The action on holes. -/
noncomputable def hole : Hole d ≃ Hole d where
  toFun D := ⟨g.T '' D.carrier, g.T D.rootCenter, D.rootRadius⟩
  invFun D := ⟨g.T.symm '' D.carrier, g.T.symm D.rootCenter, D.rootRadius⟩
  left_inv D := by
    cases D
    simp only [Homeomorph.symm_apply_apply, Hole.mk.injEq, and_self, and_true]
    exact g.T.toEquiv.symm_image_image _
  right_inv D := by
    cases D
    simp only [Homeomorph.apply_symm_apply, Hole.mk.injEq, and_self, and_true]
    exact g.T.toEquiv.image_symm_image _

@[simp] theorem hole_carrier (D : Hole d) : (g.hole D).carrier = g.T '' D.carrier := rfl

@[simp] theorem hole_rootCenter (D : Hole d) : (g.hole D).rootCenter = g.T D.rootCenter := rfl

@[simp] theorem hole_rootRadius (D : Hole d) : (g.hole D).rootRadius = D.rootRadius := rfl

/-! ### Measure-theoretic transport -/

theorem measurePreserving_restrict (U : Set (Vec d)) :
    MeasurePreserving g.T (volume.restrict U) (volume.restrict (g.T '' U)) :=
  g.measurePreserving.restrict_image_emb g.T.measurableEmbedding U

theorem volume_image (U : Set (Vec d)) : volume (g.T '' U) = volume U :=
  measure_sweepMotion_image g.signed g.z U

theorem setIntegral_image (U : Set (Vec d)) (f : Vec d → ℝ) :
    (∫ x in g.T '' U, f x) = ∫ y in U, f (g.T y) :=
  integral_sweepMotion_image g.signed g.z U f

theorem integral_comp (f : Vec d → ℝ) : (∫ x, f x) = ∫ y, f (g.T y) :=
  (g.measurePreserving.integral_comp g.T.measurableEmbedding f).symm

theorem image_univ : g.T '' (univ : Set (Vec d)) = univ := by
  rw [Set.image_univ, range_eq_univ.mpr g.T.surjective]

theorem ae_restrict_iff (U : Set (Vec d)) (P : Vec d → Prop) :
    (∀ᵐ x ∂volume.restrict (g.T '' U), P x) ↔ ∀ᵐ y ∂volume.restrict U, P (g.T y) :=
  ae_sweepMotion_iff g.signed g.z U P

theorem ae_iff (P : Vec d → Prop) :
    (∀ᵐ x ∂(volume : Measure (Vec d)), P x) ↔ ∀ᵐ y ∂(volume : Measure (Vec d)), P (g.T y) := by
  have h := g.ae_restrict_iff univ P
  rwa [g.image_univ, Measure.restrict_univ] at h

/-- A.e. equality may be checked at moved points. -/
theorem ae_eq_of_T {β : Type*} {f f' : Vec d → β}
    (h : ∀ᵐ x ∂(volume : Measure (Vec d)), f (g.T x) = f' (g.T x)) : f =ᵐ[volume] f' :=
  (g.ae_iff fun x => f x = f' x).mpr h

theorem setAverage_image (U : Set (Vec d)) (f : Vec d → ℝ) :
    (⨍ x in g.T '' U, f x) = ⨍ y in U, f (g.T y) := by
  rw [setAverage_eq, setAverage_eq, g.setIntegral_image, measureReal_def, measureReal_def,
    g.volume_image]

theorem memLp_image {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (U : Set (Vec d))
    (f : Vec d → E) :
    MemLp f p (volume.restrict (g.T '' U)) ↔ MemLp (fun y => f (g.T y)) p (volume.restrict U) := by
  constructor
  · intro h
    exact h.comp_measurePreserving (g.measurePreserving_restrict U)
  · intro h
    have hm := g.measurePreserving_restrict U
    rw [← hm.map_eq]
    exact (g.T.measurableEmbedding.memLp_map_measure_iff).mpr h

theorem eLpNorm_image {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (U : Set (Vec d))
    (f : Vec d → E) :
    eLpNorm f p (volume.restrict (g.T '' U)) =
      eLpNorm (fun y => f (g.T y)) p (volume.restrict U) := by
  rw [← (g.measurePreserving_restrict U).map_eq]
  exact g.T.measurableEmbedding.eLpNorm_map_measure

theorem avgLpNorm_image (p : ℝ≥0∞) (U : Set (Vec d)) (f : Vec d → ℝ) :
    avgLpNorm p (g.T '' U) f = avgLpNorm p U (fun y => f (g.T y)) := by
  unfold avgLpNorm
  rw [g.volume_image]
  have h : Measure.map g.T ((volume U)⁻¹ • volume.restrict U) =
      (volume U)⁻¹ • volume.restrict (g.T '' U) := by
    rw [Measure.map_smul _ g.T.measurable.aemeasurable, (g.measurePreserving_restrict U).map_eq]
  rw [← h]
  exact g.T.measurableEmbedding.eLpNorm_map_measure

/-- The volume-normalized norm of a moved vector field. -/
theorem vecAvgLpNorm_image (p : ℝ≥0∞) (U : Set (Vec d)) (F : Vec d → Vec d) :
    vecAvgLpNorm p (g.T '' U) (actVec g.O g.z F) = vecAvgLpNorm p U F := by
  unfold vecAvgLpNorm
  rw [g.avgLpNorm_image]
  simp only [g.actVec_T, g.norm_O]

/-- The coordinates of a moved vector field. -/
theorem actVec_T_coord (F : Vec d → Vec d) (x : Vec d) (i : Fin d) :
    actVec g.O g.z F (g.T x) (g.perm i) = g.sgn i * F x i := by
  rw [g.actVec_T, g.coord_O]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
