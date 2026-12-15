/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.NeumannCover
public import IsotropicDrift.Foundations.Bogovskii.LocalScalarCZ
import PDEFoundation.PDE.CoefficientForcingScale

/-!
# Higher-exponent estimate for the Neumann equation on the unit ball

Apply the interior estimate on a fixed finite cover of the
unit ball inside its reflected neighbourhood.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem eLpNorm_reflectedGradient_two_le {d : ℕ} {b : ℝ} (hb : 1 < b)
    (u : H1Function (euclideanBall (0 : Vec d) 1))
    (v : H1Function (euclideanBall (0 : Vec d) (Real.sqrt b)))
    (hI : EqOn v.grad u.grad (euclideanBall (0 : Vec d) 1))
    (hO : EqOn v.grad (inversionGradient u.grad) (outerSphereCollar b)) :
    eLpNorm (fun x => vecEuclideanNorm (v.grad x)) 2 (volumeOn (euclideanBall (0 : Vec d) (Real.sqrt b))) ≤
      (1 + ENNReal.ofReal (b ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal) *
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn (euclideanBall (0 : Vec d) 1)) := by
  let I := euclideanBall (0 : Vec d) 1
  let O := outerSphereCollar (d := d) b
  let V := euclideanBall (0 : Vec d) (Real.sqrt b)
  let G := fun x => vecEuclideanNorm (v.grad x)
  let D := fun x => vecEuclideanNorm (u.grad x)
  have hVI : I ⊆ V := by
    dsimp only [I, V]
    rw [← levelSide_reflection_true hb]
    exact Gluing.levelSide_subset _ _ _
  have hVO : O ⊆ V := by
    dsimp only [O, V]
    rw [← levelSide_reflection_false hb]
    exact Gluing.levelSide_subset _ _ _
  have hDi : MemLp G 2 (volumeOn V) := by
    have h := gradMemLpOn_iff_memLp_toHilbertVecField.mp v.toW1pFunction.gradMemLp
    have he : G = fun x => ‖toHilbertVecField v.grad x‖ := by
      funext x
      rw [HilbertVec.norm_eq_vecEuclideanNorm]
      rfl
    rw [he]
    exact h.norm
  let E : Bool → Set (Vec d)
    | false => I
    | true => O
  have hE : I ∪ O ⊆ ⋃ i ∈ (Finset.univ : Finset Bool), E i := by
    intro x hx
    rcases hx with h | h
    · exact mem_iUnion₂.mpr ⟨false, Finset.mem_univ _, h⟩
    · exact mem_iUnion₂.mpr ⟨true, Finset.mem_univ _, h⟩
  have hIm := measurableSet_euclideanBall (0 : Vec d) 1
  have hOm := (isOpen_outerSphereCollar (d := d) b).measurableSet
  have hEm (i : Bool) (_ : i ∈ (Finset.univ : Finset Bool)) : MeasurableSet (E i) := by
    cases i
    · exact hIm
    · exact hOm
  have hEl (i : Bool) (_ : i ∈ (Finset.univ : Finset Bool)) : MemLp G 2 (volumeOn (E i)) := by
    cases i
    · exact hDi.mono_measure (Measure.restrict_mono_set volume hVI)
    · exact hDi.mono_measure (Measure.restrict_mono_set volume hVO)
  have H := (memLp_and_eLpNorm_le_sum_of_finset_cover (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    G E Finset.univ (I ∪ O) hEm (hIm.union hOm) hE hEl).2
  rw [Fintype.sum_bool, add_comm] at H
  have hGi : eLpNorm G 2 (volumeOn I) = eLpNorm D 2 (volumeOn I) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hIm] with x hx
    exact congrArg vecEuclideanNorm (hI hx)
  have hGo : eLpNorm G 2 (volumeOn O) ≤ ENNReal.ofReal (b ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal *
      eLpNorm D 2 (volumeOn I) := by
    have he : G =ᵐ[volumeOn O] fun x => vecEuclideanNorm (inversionGradient u.grad x) := by
      filter_upwards [ae_restrict_mem hOm] with x hx
      exact congrArg vecEuclideanNorm (hO hx)
    have hm : AEMeasurable u.grad (volumeOn (innerSphereCollar b)) :=
      AEMeasurable.of_eval fun i => (memLpOn_mono innerSphereCollar_subset_unitBall
        (u.gradMemL2 i)).aestronglyMeasurable.aemeasurable
    rw [eLpNorm_congr_ae he]
    refine (eLpNorm_inversionGradient_outer_le hb hm).trans (mul_le_mul_right ?_ _)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume innerSphereCollar_subset_unitBall)
  change eLpNorm G 2 (volume.restrict V) ≤ _
  rw [Measure.restrict_congr_set (ae_eq_unitBall_union_outerSphereCollar hb), add_mul, one_mul]
  exact H.trans (add_le_add hGi.le hGo)

/-- The (L^q) bound for an unrestricted Neumann gradient on the unit
ball, at every finite (qge2). -/
theorem exists_neumannGradient_unitBall_bound {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 2 ≤ q) :
    let I := euclideanBall (0 : Vec d) 1
    let p := ENNReal.ofReal q
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : H1Function I) {F : Vec d → Vec d},
      MemVectorL2On I F → MemLp (fun x => vecEuclideanNorm (F x)) p (volumeOn I) →
      (∀ ψ : H1Function I, (∫ x in I, vecDot (u.grad x) (ψ.grad x)) = ∫ x in I, vecDot (F x) (ψ.grad x)) →
      MemLp (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn I) ∧
      (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn I)).toReal ≤ C *
        ((eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn I)).toReal +
         (eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn I)).toReal) := by
  classical
  let I := euclideanBall (0 : Vec d) 1
  let p := ENNReal.ofReal q
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mpr (by linarith)
  obtain ⟨η, hη, hloc⟩ := exists_scalarCZ_local hd hq
  obtain ⟨b, M, hb, hM, hK⟩ := exists_neumannCollar_scalar_range d hη
  obtain ⟨r, s, hr, hs, hsb⟩ := exists_finset_ballCover_collared_unitBall (d := d) hb
  obtain ⟨K, hK₀, hCZ⟩ := hloc r hr
  let V := euclideanBall (0 : Vec d) (Real.sqrt b)
  let A₂ := 1 + ENNReal.ofReal (b ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal
  let A := 1 + ENNReal.ofReal (b ^ 2) * ENNReal.ofReal (b ^ d) ^ (1 / p).toReal
  let C := (s.card : ℝ) * K * (A₂.toReal + M * A.toReal)
  have hA₂ : A₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top⟩
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)⟩
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro u F hF₂ hF hN
  obtain ⟨v, hvi, hvo, hsol⟩ := exists_reflectedNeumann_solution hb u hF₂ hN
  let k := fun x : Vec d => M * (if vecNormSq x ≤ 1 then 1 else exteriorNeumannWeight x)
  let D := fun x => M • (-reflectedNeumannFlux F x)
  have hsol' : IsWeakDivergenceFormSolutionOn (fun x => k x • (1 : Mat d)) V v 0 D := by
    change IsWeakDivergenceFormSolutionOn (fun x => k x • (1 : Mat d)) V v (fun _ => 0) D
    simpa only [k, D, smul_smul, reflectedNeumannCoefficient, Pi.zero_apply, mul_zero] using
      hsol.smul_coefficient_source_forcing M
  have hqmeas : Measurable (vecNormSq (d := d)) := by unfold vecNormSq vecDot; fun_prop
  have hkm : Measurable k := measurable_const.mul (measurable_const.ite
    (measurableSet_le hqmeas measurable_const) ((hqmeas.pow_const _).mul (hqmeas.inv.pow_const _)))
  have hFm : AEMeasurable F (volumeOn I) :=
    AEMeasurable.of_eval fun i => (hF₂ i).aestronglyMeasurable.aemeasurable
  obtain ⟨hDm, hDL, hDb⟩ := reflectedNeumannFlux_lp hb hp hFm hF
  have hDnorm : (fun x => vecEuclideanNorm (D x)) =
      M • (fun x => vecEuclideanNorm (reflectedNeumannFlux F x)) := by
    funext x
    simp only [D, vecEuclideanNorm_smul, abs_of_pos hM, vecEuclideanNorm_neg, Pi.smul_apply, smul_eq_mul]
  have hDm' : AEMeasurable D (volumeOn V) := by
    change AEMeasurable ((fun _ : Vec d => M) • (-reflectedNeumannFlux F)) (volumeOn V)
    exact aemeasurable_const.smul hDm.neg
  have hDL' : MemLp (fun x => vecEuclideanNorm (D x)) p (volumeOn V) := by
    rw [hDnorm]
    exact hDL.const_smul M
  have hDb' :
      (eLpNorm (fun x => vecEuclideanNorm (D x)) p (volumeOn V)).toReal ≤ M * A.toReal *
        (eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn I)).toReal := by
    rw [hDnorm, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hM,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM.le
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hA hF.eLpNorm_ne_top) hDb
  have humeas := gradMemLpOn_iff_memLp_toHilbertVecField.mp u.toW1pFunction.gradMemLp
  have hu2 : MemLp (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn I) := by
    simpa only [HilbertVec.norm_eq_vecEuclideanNorm, toHilbertVecField, HilbertVec.toVec_toHilbertVec, H1Function.toW1pFunction_grad] using humeas.norm
  have hGb := ENNReal.toReal_mono (ENNReal.mul_ne_top hA₂ hu2.eLpNorm_ne_top)
    (eLpNorm_reflectedGradient_two_le hb u v hvi hvo)
  rw [ENNReal.toReal_mul] at hGb
  let W := fun c : Vec d => euclideanBall c (r / 2)
  let g := fun x => vecEuclideanNorm (v.grad x)
  have hCz (c : Vec d) (hc : c ∈ s) := hCZ (isOpen_euclideanBall _ _) k hkm.aemeasurable hK
    v D hDm' hDL' hsol' c (hsb c hc)
  obtain ⟨hg, hgs⟩ := memLp_and_eLpNorm_le_sum_of_finset_cover hp g W s I
    (fun c _ => measurableSet_euclideanBall c (r / 2)) (measurableSet_euclideanBall _ _) hs
    (fun c hc => (hCz c hc).1)
  have hEq : g =ᵐ[volumeOn I] fun x => vecEuclideanNorm (u.grad x) := by
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall (0 : Vec d) 1)] with x hx
    exact congrArg vecEuclideanNorm (hvi hx)
  refine ⟨(memLp_congr_ae hEq).mp hg, ?_⟩
  have hfin : ∑ c ∈ s, eLpNorm g p (volumeOn (W c)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun c hc => (hCz c hc).1.eLpNorm_ne_top)
  rw [← eLpNorm_congr_ae hEq]
  refine (ENNReal.toReal_mono hfin hgs).trans ?_
  rw [ENNReal.toReal_sum (fun c hc => (hCz c hc).1.eLpNorm_ne_top)]
  let X := (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn I)).toReal
  let Y := (eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn I)).toReal
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  calc
    _ ≤ ∑ c ∈ s, K * ((A₂.toReal + M * A.toReal) * (X + Y)) := by
      apply Finset.sum_le_sum
      intro c hc
      refine (hCz c hc).2.trans (mul_le_mul_of_nonneg_left ?_ hK₀)
      refine (add_le_add hGb hDb').trans ?_
      nlinarith [mul_nonneg (show 0 ≤ A₂.toReal from ENNReal.toReal_nonneg) hY,
        mul_nonneg (mul_nonneg hM.le (show 0 ≤ A.toReal from ENNReal.toReal_nonneg)) hX]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, C]; ring

end IsotropicDrift.Foundations.Bogovskii
