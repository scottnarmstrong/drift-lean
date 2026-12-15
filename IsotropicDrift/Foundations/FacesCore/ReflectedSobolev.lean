/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.Tiles
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.Gluing.BoxFold
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Ambient.MatrixLinearEquiv
public import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.W1p.LinearChangeAffine

/-!
# Sobolev reflection with alternating traces

The `H¹(3Q)` assertion in Section 8. Start from an even
fold and add the reflected zero-trace correction on each odd tile.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped BigOperators ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

private theorem isUnit_faceTileMatrix (ε : Fin d → SignType) : IsUnit (faceTileMatrix ε) :=
  ⟨⟨faceTileMatrix ε, faceTileMatrix ε, faceTileMatrix_mul_self ε, faceTileMatrix_mul_self ε⟩, rfl⟩

private noncomputable def reflectLinear (ε : Fin d → SignType) : Vec d ≃L[ℝ] Vec d :=
  matrixContinuousLinearEquiv (faceTileMatrix ε) (isUnit_faceTileMatrix ε)

private theorem reflectLinear_apply (ε : Fin d → SignType) (x : Vec d) :
    reflectLinear ε x = faceTileMatrix ε *ᵥ x := rfl

private theorem reflectLinear_symm_apply (ε : Fin d → SignType) (x : Vec d) :
    (reflectLinear ε).symm x = faceTileMatrix ε *ᵥ x := by
  apply (reflectLinear ε).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, reflectLinear_apply, mulVec_mulVec,
    faceTileMatrix_mul_self, one_mulVec]

private theorem reflectLinear_symm_sub (y : Vec d) (h : ℝ) (ε : Fin d → SignType) (x : Vec d) :
    (reflectLinear ε).symm (x - reflectPoint y h ε 0) = reflectPoint y h ε x := by
  apply (reflectLinear ε).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, reflectLinear_apply]
  have hx := reflectPoint_eq_mulVec_add y h ε (reflectPoint y h ε x)
  rw [reflectPoint_involutive] at hx
  exact sub_eq_of_eq_add hx

private theorem reflectLinear_transposeAction (ε : Fin d → SignType) (x : Vec d) :
    transposeAction (reflectLinear ε).symm x = faceTileMatrix ε *ᵥ x := by
  ext i
  rw [transposeAction_apply, reflectLinear_symm_apply, faceTileMatrix_mulVec]
  have he : faceTileMatrix ε *ᵥ basisVec i = faceTileSign ε i • basisVec i := by
    ext j
    rw [faceTileMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j; rfl
    · simp only [basisVec, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
  rw [he]
  change x ⬝ᵥ (faceTileSign ε i • basisVec i) = _
  rw [dotProduct_smul]
  simp only [smul_eq_mul, dotProduct, basisVec, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, mul_one]
  · intro j _ hj
    rw [ite_eq_right hj, mul_zero]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

private theorem reflectPoint_eq_linear_add (y : Vec d) (h : ℝ) (ε : Fin d → SignType) :
    reflectPoint y h ε = fun z => reflectLinear ε z + reflectPoint y h ε 0 :=
  funext fun z => (reflectPoint_eq_mulVec_add y h ε z).trans
    (congrArg (· + reflectPoint y h ε 0) (reflectLinear_apply ε z).symm)

/-- Each tile change of variables is an affine smooth map. -/
theorem reflectPoint_contDiff (y : Vec d) (h : ℝ) (ε : Fin d → SignType) :
    ContDiff ℝ (⊤ : ℕ∞) (reflectPoint y h ε) := by
  rw [reflectPoint_eq_linear_add]
  exact (reflectLinear ε).contDiff.add (contDiff_const (c := reflectPoint y h ε 0))

/-- The gradient of a smooth test restricted from a reflected tile. -/
theorem classicalGradient_reflectPoint_comp (y : Vec d) (h : ℝ) (ε : Fin d → SignType)
    {f : Vec d → ℝ} (x : Vec d) (hf : DifferentiableAt ℝ f (reflectPoint y h ε x)) :
    classicalGradient (fun z => f (reflectPoint y h ε z)) x =
      faceTileMatrix ε *ᵥ classicalGradient f (reflectPoint y h ε x) := by
  have hd : HasFDerivAt (reflectPoint y h ε) (reflectLinear ε : Vec d →L[ℝ] Vec d) x := by
    rw [reflectPoint_eq_linear_add]
    exact (reflectLinear ε : Vec d →L[ℝ] Vec d).hasFDerivAt.add_const _
  have hfd := hf.hasFDerivAt.comp x hd
  have hb (i : Fin d) : reflectLinear ε (basisVec i) = faceTileSign ε i • basisVec i := by
    rw [reflectLinear_apply]
    ext j
    rw [faceTileMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j; rfl
    · simp only [basisVec, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
  have hfd' : fderiv ℝ (fun z => f (reflectPoint y h ε z)) x = _ := hfd.fderiv
  ext i
  rw [classicalGradient_apply, hfd', ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (reflectPoint y h ε x) (reflectLinear ε (basisVec i)) = _
  rw [hb, map_smul, smul_eq_mul, faceTileMatrix_mulVec, classicalGradient_apply]

private theorem exists_reflected_zeroCorrection (y : Vec d) {h : ℝ}
    (η : H10Function (cube y h)) (ε : Fin d → SignType) :
    ∃ z : H1Function (cube y (3 * h)),
      z.toFun = (faceTile y h ε).indicator (fun x => η (reflectPoint y h ε x)) ∧
      z.grad = (faceTile y h ε).indicator (fun x => faceTileMatrix ε *ᵥ η.grad (reflectPoint y h ε x)) := by
  let Q := cube y h
  let hQ := PoincareForms.isOpen_cube y h
  let h3Q := PoincareForms.isOpen_cube y (3 * h)
  let W := η.zeroExtend isOpen_univ hQ (subset_univ Q)
  let E := reflectLinear ε
  let b := reflectPoint y h ε 0
  let f := W.toH1Function.toW1pFunction.affinePush one_le_two E b
  have he : (fun x => E x + b) = reflectPoint y h ε :=
    (funext (reflectPoint_eq_mulVec_add y h ε)).symm
  have hImg : (fun x => E x + b) '' (univ : Set (Vec d)) = univ := by
    rw [he]
    exact Set.image_univ_of_surjective (reflectPoint_involutive y h ε).surjective
  let w := (f.congrSet hImg).toH1Function
  let z := w.restrict h3Q (subset_univ _)
  have hz (x : Vec d) : x ∈ faceTile y h ε ↔ reflectPoint y h ε x ∈ Q := by
    rw [← reflectPoint_image_cube_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [reflectPoint_involutive]
    · intro hx
      exact ⟨_, hx, reflectPoint_involutive y h ε x⟩
  refine ⟨z, ?_, ?_⟩
  · funext x
    change (f.congrSet hImg).toFun x = _
    rw [W1pFunction.congrSet_toFun, W1pFunction.affinePush_toFun]
    change W.toH1Function.toFun (E.symm (x - b)) = _
    rw [reflectLinear_symm_sub, H10Function.zeroExtend_toFun]
    by_cases hx : x ∈ faceTile y h ε
    · rw [indicator_of_mem hx, indicator_of_mem ((hz x).mp hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hz x).mpr hx)]
  · funext x
    change (f.congrSet hImg).grad x = _
    rw [W1pFunction.congrSet_grad, W1pFunction.affinePush_grad]
    change transposeAction E.symm (W.toH1Function.grad (E.symm (x - b))) = _
    rw [reflectLinear_transposeAction, reflectLinear_symm_sub, H10Function.zeroExtend_grad]
    by_cases hx : x ∈ faceTile y h ε
    · rw [indicator_of_mem hx, indicator_of_mem ((hz x).mp hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hz x).mpr hx), mulVec_zero]

private theorem exists_evenFold (hd : 0 < d) (y : Vec d) {h : ℝ} (hh : 0 < h)
    (u : H1Function (cube y h)) : ∃ w : H1Function (cube y (3 * h)),
    ∀ ε : Fin d → SignType, ∀ x ∈ faceTile y h ε,
      w x = u (reflectPoint y h ε x) ∧ w.grad x = faceTileMatrix ε *ᵥ u.grad (reflectPoint y h ε x) := by
  cases d with
  | zero => omega
  | succ m =>
    let lo (i : Fin (m + 1)) := y i - h / 2
    let hi (i : Fin (m + 1)) := y i + h / 2
    have hQ : Homogenization.Box lo hi = cube y h := rfl
    have h3Q : Homogenization.Box3 lo hi = cube y (3 * h) := by
      ext x
      change (∀ i ∈ (univ : Set (Fin (m + 1))), 2 * lo i - hi i < x i ∧
        x i < 2 * hi i - lo i) ↔ _
      have hlo (i : Fin (m + 1)) : 2 * lo i - hi i = y i - 3 * h / 2 := by
        dsimp [lo, hi]; ring
      have hhi (i : Fin (m + 1)) : 2 * hi i - lo i = y i + 3 * h / 2 := by
        dsimp [lo, hi]; ring
      simp only [hlo, hhi]
      rfl
    have hlt (i : Fin (m + 1)) : lo i < hi i := by dsimp [lo, hi]; linarith only [hh]
    let u' : H1Function (Homogenization.Box lo hi) := hQ ▸ u
    obtain ⟨w, hw, hg⟩ := Gluing.exists_h1_even_fold lo hi hlt u'
    let w' : H1Function (cube y (3 * h)) := (w.toW1pFunction.congrSet h3Q).toH1Function
    have hv' : w'.toFun = w.toFun := W1pFunction.congrSet_toFun h3Q w.toW1pFunction
    have hg' : w'.grad = w.grad := W1pFunction.congrSet_grad h3Q w.toW1pFunction
    refine ⟨w', ?_⟩
    intro ε x hx
    have hf := faceTile_fold y hh ε hx
    have hu : u'.toFun = u.toFun := rfl
    have hgu : u'.grad = u.grad := rfl
    constructor
    · rw [hv', hw, hu]
      exact congrArg u.toFun hf.1
    · ext i
      rw [hg', hg, hgu, faceTileMatrix_mulVec]
      change u.grad (Homogenization.Fold lo hi x) i * Homogenization.foldSign (lo i) (hi i) (x i) = _
      rw [hf.1, hf.2 i, mul_comm]

private theorem h1_sum_eval {ι : Type*} {V : Set (Vec d)} (s : Finset ι)
    (f : ι → H1Function V) (x : Vec d) :
    (∑ i ∈ s, f i).toFun x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp only [Finset.sum_insert hi, H1Function.add_toFun, ih]

private theorem h1_sum_grad {ι : Type*} {V : Set (Vec d)} (s : Finset ι)
    (f : ι → H1Function V) (x : Vec d) : (∑ i ∈ s, f i).grad x = ∑ i ∈ s, (f i).grad x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp only [Finset.sum_insert hi, H1Function.add_grad, ih]

/-- An even branch plus a zero-trace change on the odd tiles lies in `H¹(3Q)`.
The derivatives are the corresponding signed coordinate reflections. -/
theorem exists_h1_faceReflection (hd : 0 < d) (y : Vec d) {h : ℝ} (hh : 0 < h)
    (w : H1Function (cube y h)) (η : H10Function (cube y h)) :
    ∃ U : H1Function (cube y (3 * h)), ∀ ε : Fin d → SignType, ∀ x ∈ faceTile y h ε,
      let W := if faceTileParity ε = 1 then w else w - η.toH1Function
      U x = W (reflectPoint y h ε x) ∧
      U.grad x = faceTileMatrix ε *ᵥ W.grad (reflectPoint y h ε x) := by
  classical
  obtain ⟨v, hv⟩ := exists_evenFold hd y hh w
  choose z hval hgrad using fun ε => exists_reflected_zeroCorrection y η ε
  let s : Finset (Fin d → SignType) := Finset.univ.filter fun ε => faceTileParity ε ≠ 1
  let U : H1Function (cube y (3 * h)) := v - ∑ ε ∈ s, z ε
  refine ⟨U, ?_⟩
  intro ε x hx
  have hOff (δ : Fin d → SignType) (hδε : δ ≠ ε) : x ∉ faceTile y h δ :=
    fun hx' => Set.disjoint_left.mp (faceTile_disjoint y hh hδε) hx' hx
  have hvalSum : (∑ δ ∈ s, z δ).toFun x =
      if faceTileParity ε = 1 then 0 else η (reflectPoint y h ε x) := by
    rw [h1_sum_eval]
    by_cases hp : faceTileParity ε = 1
    · rw [ite_eq_left hp]
      apply Finset.sum_eq_zero
      intro δ hδ
      have hδε : δ ≠ ε := fun he => (Finset.mem_filter.mp hδ).2 (he ▸ hp)
      rw [hval, indicator_of_notMem (hOff δ hδε)]
    · rw [ite_eq_right hp, Finset.sum_eq_single_of_mem ε (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)]
      · rw [hval, indicator_of_mem hx]
      · intro δ _ hδε
        rw [hval, indicator_of_notMem (hOff δ hδε)]
  have hgradSum : (∑ δ ∈ s, z δ).grad x =
      if faceTileParity ε = 1 then 0 else faceTileMatrix ε *ᵥ η.grad (reflectPoint y h ε x) := by
    rw [h1_sum_grad]
    by_cases hp : faceTileParity ε = 1
    · rw [ite_eq_left hp]
      apply Finset.sum_eq_zero
      intro δ hδ
      have hδε : δ ≠ ε := fun he => (Finset.mem_filter.mp hδ).2 (he ▸ hp)
      rw [hgrad, indicator_of_notMem (hOff δ hδε)]
    · rw [ite_eq_right hp, Finset.sum_eq_single_of_mem ε (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)]
      · rw [hgrad, indicator_of_mem hx]
      · intro δ _ hδε
        rw [hgrad, indicator_of_notMem (hOff δ hδε)]
  have h := hv ε x hx
  dsimp only
  change (v - ∑ δ ∈ s, z δ).toFun x = _ ∧ (v - ∑ δ ∈ s, z δ).grad x = _
  rw [H1Function.sub_toFun, H1Function.sub_grad]
  dsimp only
  rw [hvalSum, hgradSum, h.1, h.2]
  by_cases hp : faceTileParity ε = 1
  · simp only [hp, ite_true, sub_zero, and_self]
  · simp only [hp, ite_false, H1Function.sub_toFun, H1Function.sub_grad, mulVec_sub, and_self]

end IsotropicDrift.Foundations.FacesCore
