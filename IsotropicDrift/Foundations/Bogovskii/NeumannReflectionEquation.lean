/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.NeumannReflectionPairing
import PDEFoundation.Sobolev.H1.CoefficientGradientAction
import PDEFoundation.Sobolev.H1.Smooth

/-!
# The interior PDE for the reflected Neumann solution

The unrestricted test identity on the unit ball gives
the ordinary weak equation on a strictly larger ball.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem vecNormSq_lt_one_of_mem_unitBall {d : ℕ} {x : Vec d}
    (hx : x ∈ euclideanBall (0 : Vec d) 1) : vecNormSq x < 1 := by
  simpa only [euclideanBall, Set.mem_ofPred_eq, euclideanSqDist, sub_zero, one_pow] using hx

private theorem memVectorL2On_of_norm {d : ℕ} {U : Set (Vec d)} {F : Vec d → Vec d}
    (hm : AEMeasurable F (volumeOn U))
    (hF : MemLp (fun x => vecEuclideanNorm (F x)) 2 (volumeOn U)) :
    MemVectorL2On U F := by
  intro i
  exact hF.mono (hm.eval i).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact abs_apply_le_vecEuclideanNorm _ _)

private theorem memLp_euclideanNorm_of_memVectorL2On {d : ℕ} {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : MemVectorL2On U F) : MemLp (fun x => vecEuclideanNorm (F x)) 2 (volumeOn U) := by
  have h := gradMemLpOn_iff_memLp_toHilbertVecField.mp (show GradMemLpOn U 2 F from hF)
  have he : (fun x => vecEuclideanNorm (F x)) = fun x => ‖toHilbertVecField F x‖ := by
    funext x
    rw [HilbertVec.norm_eq_vecEuclideanNorm]
    rfl
  rw [he]
  exact h.norm

/-- The reflected current paired with an enlarged-ball test equals
the sum of two unrestricted unit-ball pairings. -/
theorem setIntegral_reflectedNeumannFlux {d : ℕ} {b : ℝ} (hb : 1 < b)
    (φ : WeakTestFunction (euclideanBall (0 : Vec d) (Real.sqrt b)))
    {F : Vec d → Vec d} (hF : MemVectorL2On (euclideanBall (0 : Vec d) 1) F) :
    (∫ x in euclideanBall (0 : Vec d) (Real.sqrt b), vecDot (reflectedNeumannFlux F x) (φ.grad x)) =
      (∫ x in euclideanBall (0 : Vec d) 1, vecDot (F x) (φ.grad x)) +
        ∫ x in euclideanBall (0 : Vec d) 1, vecDot (F x)
          (classicalGradient (reflectedNeumannTest φ) x) := by
  let I := euclideanBall (0 : Vec d) 1
  let O := outerSphereCollar (d := d) b
  let V := euclideanBall (0 : Vec d) (Real.sqrt b)
  have hm : AEMeasurable F (volumeOn I) :=
    AEMeasurable.of_eval fun i => (hF i).aestronglyMeasurable.aemeasurable
  obtain ⟨hm', hLp, _⟩ := reflectedNeumannFlux_lp hb (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hm (memLp_euclideanNorm_of_memVectorL2On hF)
  have hI := measurableSet_euclideanBall (0 : Vec d) 1
  have hO := (isOpen_outerSphereCollar (d := d) b).measurableSet
  have hsubI : I ⊆ V := by
    dsimp only [I, V]
    rw [← levelSide_reflection_true hb]
    exact Gluing.levelSide_subset _ _ _
  have hsubO : O ⊆ V := by
    dsimp only [O, V]
    rw [← levelSide_reflection_false hb]
    exact Gluing.levelSide_subset _ _ _
  have hi := integrableOn_vecDot_weakTestFunction_grad (memVectorL2On_of_norm hm' hLp) φ
  change (∫ x in V, vecDot (reflectedNeumannFlux F x) (φ.grad x)) = _
  rw [Measure.restrict_congr_set (ae_eq_unitBall_union_outerSphereCollar hb),
    setIntegral_union (disjoint_unitBall_outerSphereCollar b) hO (hi.mono_set hsubI) (hi.mono_set hsubO),
    setIntegral_reflectedNeumannFlux_outer hb φ F, setIntegral_reflectedNeumannTest_inner hb φ F]
  congr 1
  apply setIntegral_congr_fun hI
  intro x hx
  have hq := (vecNormSq_lt_one_of_mem_unitBall hx).le
  change vecDot (reflectedNeumannFlux F x) (φ.grad x) = _
  rw [reflectedNeumannFlux, ite_eq_left hq]

/-- The even reflection of a Neumann solution satisfies the divergence
form equation on the enlarged open ball. -/
theorem exists_reflectedNeumann_solution {d : ℕ} {b : ℝ} (hb : 1 < b)
    (u : H1Function (euclideanBall (0 : Vec d) 1)) {F : Vec d → Vec d}
    (hF : MemVectorL2On (euclideanBall (0 : Vec d) 1) F)
    (hN : ∀ ψ : H1Function (euclideanBall (0 : Vec d) 1),
      (∫ x in euclideanBall (0 : Vec d) 1, vecDot (u.grad x) (ψ.grad x)) =
        ∫ x in euclideanBall (0 : Vec d) 1, vecDot (F x) (ψ.grad x)) :
    ∃ v : H1Function (euclideanBall (0 : Vec d) (Real.sqrt b)),
      EqOn v.grad u.grad (euclideanBall (0 : Vec d) 1) ∧
      EqOn v.grad (inversionGradient u.grad) (outerSphereCollar b) ∧
      IsWeakDivergenceFormSolutionOn reflectedNeumannCoefficient
        (euclideanBall (0 : Vec d) (Real.sqrt b)) v 0 (fun x => -reflectedNeumannFlux F x) := by
  let I := euclideanBall (0 : Vec d) 1
  let O := outerSphereCollar (d := d) b
  let V := euclideanBall (0 : Vec d) (Real.sqrt b)
  obtain ⟨w, _, hwi, _, hwo⟩ := exists_w1p_reflected_unitBall hb ENNReal.ofNat_ne_top u.toW1pFunction
  let v := w.toH1Function
  refine ⟨v, hwi, hwo, ?_⟩
  let a := reflectedNeumannCoefficient (d := d)
  have hFlux : (fun x => matVecMul (a x) (v.grad x)) =ᵐ[volumeOn V] reflectedNeumannFlux u.grad := by
    rw [volumeOn, Measure.restrict_congr_set (ae_eq_unitBall_union_outerSphereCollar hb)]
    filter_upwards [ae_restrict_mem ((measurableSet_euclideanBall (0 : Vec d) 1).union
      (isOpen_outerSphereCollar b).measurableSet)] with x hx
    change x ∈ I ∪ O at hx
    rcases hx with hx | hx
    · have hq := (vecNormSq_lt_one_of_mem_unitBall hx).le
      change matVecMul (a x) (w.grad x) = _
      dsimp only [a]
      rw [hwi hx, reflectedNeumannCoefficient, reflectedNeumannFlux, ite_eq_left hq, ite_eq_left hq]
      change ((1 : ℝ) • (1 : Mat d)).mulVec (u.grad x) = u.grad x
      rw [one_smul, Matrix.one_mulVec]
    · have hq : ¬vecNormSq x ≤ 1 := not_le.mpr hx.1
      change matVecMul (a x) (w.grad x) = _
      dsimp only [a]
      rw [hwo hx, reflectedNeumannCoefficient, reflectedNeumannFlux, ite_eq_right hq, ite_eq_right hq]
      change (exteriorNeumannWeight x • (1 : Mat d)).mulVec (inversionGradient u.grad x) = _
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hf (G : Vec d → Vec d) (hG : MemVectorL2On I G) :
      MemVectorL2On V (reflectedNeumannFlux G) := by
    have hm : AEMeasurable G (volumeOn I) :=
      AEMeasurable.of_eval (fun i => (hG i).aestronglyMeasurable.aemeasurable)
    obtain ⟨hm', hLp, _⟩ := reflectedNeumannFlux_lp hb (by norm_num : (1 : ℝ≥0∞) ≤ 2) hm
      (memLp_euclideanNorm_of_memVectorL2On hG)
    exact memVectorL2On_of_norm hm' hLp
  have hMemFlux : MemVectorL2On V (fun x => matVecMul (a x) (v.grad x)) := by
    intro i
    exact (memLp_congr_ae (hFlux.mono fun _ hx => congrFun hx i)).mpr (hf _ u.gradMemL2 i)
  have hMemForcing : MemVectorL2On V (fun x => -reflectedNeumannFlux F x) := fun i => (hf F hF i).neg
  refine (IsWeakDivergenceFormL2SolutionOn.mk ⟨hMemFlux, MemLp.zero, hMemForcing⟩
    ?_).toIsWeakDivergenceFormSolutionOn
  intro φ
  have hE₁ : (∫ x in V, vecDot (matVecMul (a x) (v.grad x)) (φ.grad x)) =
      ∫ x in V, vecDot (reflectedNeumannFlux u.grad x) (φ.grad x) := by
    apply integral_congr_ae
    filter_upwards [hFlux] with x hx
    rw [hx]
  have hE₂ : (∫ x in V, vecDot (-reflectedNeumannFlux F x) (φ.grad x)) =
      -(∫ x in V, vecDot (reflectedNeumannFlux F x) (φ.grad x)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  let hI := isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos
  let ψ := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hI (φ.contDiff.of_le (by simp))
  let ψ' := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hI
    ((contDiff_reflectedNeumannTest hb φ).of_le (by simp))
  have hP := hN ψ
  have hQ := hN ψ'
  have hGP : ψ.grad = φ.grad := rfl
  have hGQ : ψ'.grad = classicalGradient (reflectedNeumannTest φ) := rfl
  rw [hGP] at hP
  rw [hGQ] at hQ
  change (∫ x in V, vecDot (matVecMul (a x) (v.grad x)) (φ.grad x)) = _
  rw [hE₁, hE₂, setIntegral_reflectedNeumannFlux hb φ u.gradMemL2,
    setIntegral_reflectedNeumannFlux hb φ hF, hP, hQ]
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, neg_neg]

end IsotropicDrift.Foundations.Bogovskii
