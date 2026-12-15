/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.CrescentReflection
public import IsotropicDrift.Foundations.Poincare.Pullback
public import IsotropicDrift.Foundations.Neumann.Energy
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Reflection of the Neumann flux equation

Section 4 of an earlier version, proof step `e.annular.8`.
The all-test flux equation is preserved under reflection across each
coordinate face of the straightened crescent.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann Gluing

variable {d : ℕ}

/-- Extend a flux across one coordinate face, with odd normal and even
tangential components on the reflected side. -/
@[expose] noncomputable def reflectedFlux (i : Fin d) (F : Vec d → Vec d) (x : Vec d) : Vec d :=
  if 0 ≤ x i then F x else coordinateReflection {i} (F (coordinateReflection {i} x))

private theorem measurePreserving_levelSide_reflection (I : Finset (Fin d))
    (i : Fin d) (hi : i ∉ I) :
    MeasurePreserving (coordinateReflection {i})
      (volumeOn (levelSide (orthantShell I 2) (fun x => -x i) 0 false))
      (volumeOn (orthantShell (insert i I) 2)) := by
  rw [orthantShell_insert_eq_levelSide]
  rw [← preimage_levelSide_coordinateReflection I i hi]
  exact (measurePreserving_coordinateReflection {i}).restrict_preimage
    (isOpen_levelSide (isOpen_orthantShell I 2) (continuous_apply i).neg 0 true).measurableSet

private theorem volumeOn_orthantShell_eq_add (I : Finset (Fin d)) (i : Fin d) :
    volumeOn (orthantShell I 2) = volumeOn (orthantShell (insert i I) 2) +
      volumeOn (levelSide (orthantShell I 2) (fun x => -x i) 0 false) := by
  rw [orthantShell_insert_eq_levelSide]
  let U := orthantShell I 2
  let f : Vec d → ℝ := fun x => -x i
  let V := levelSide U f 0 true
  let W := levelSide U f 0 false
  have hm : MeasurableSet W :=
    (isOpen_levelSide (isOpen_orthantShell I 2) (continuous_apply i).neg 0 false).measurableSet
  have he : V ∪ W = ⋃ b : Bool, levelSide U f 0 b := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨true, hx⟩
      · exact mem_iUnion.mpr ⟨false, hx⟩
    · intro hx
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
  have hnull : volume (U \ (V ∪ W)) = 0 := by
    rw [he]
    exact volume_sdiff_iUnion_levelSide (by simpa only [f, neg_eq_zero] using volume_flat_level i 0)
  have hsub : V ∪ W ⊆ U := union_subset (levelSide_subset f 0 true) (levelSide_subset f 0 false)
  have hae : U =ᵐ[volume] V ∪ W := by
    have h : ∀ᵐ x ∂volume, x ∉ U \ (V ∪ W) :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hnull)
    filter_upwards [h] with x hx
    exact propext ⟨fun h => not_not.mp fun hn => hx ⟨h, hn⟩, fun h => hsub h⟩
  change volume.restrict U = volume.restrict V + volume.restrict W
  rw [Measure.restrict_congr_set hae,
    Measure.restrict_union (pairwise_disjoint_levelSide f 0 (by decide : true ≠ false)) hm]

private theorem eqOn_reflectedFlux_pos (I : Finset (Fin d)) (i : Fin d) (F : Vec d → Vec d) :
    EqOn (reflectedFlux i F) F (orthantShell (insert i I) 2) := by
  intro x hx
  exact ite_eq_left (show 0 ≤ x i from (hx.2 i (Finset.mem_insert_self i I)).le)

private theorem eqOn_reflectedFlux_neg (I : Finset (Fin d)) (i : Fin d) (F : Vec d → Vec d) :
    EqOn (reflectedFlux i F) (fun x => coordinateReflection {i} (F (coordinateReflection {i} x)))
      (levelSide (orthantShell I 2) (fun x => -x i) 0 false) := by
  intro x hx
  exact ite_eq_right (not_le.mpr (neg_pos.mp hx.2))

private theorem memLp_glue_two {U V W : Set (Vec d)} (hV : MeasurableSet V)
    (hW : MeasurableSet W) (hVW : Disjoint V W)
    (hU : volumeOn U = volumeOn V + volumeOn W) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Vec d → ℝ} (hfV : MemLp f p (volumeOn V)) (hfW : MemLp f p (volumeOn W)) :
    MemLp f p (volumeOn U) ∧
      eLpNorm f p (volumeOn U) ≤ eLpNorm f p (volumeOn V) + eLpNorm f p (volumeOn W) := by
  have hv := (memLp_indicator_iff_restrict hV).mpr hfV
  have hw := (memLp_indicator_iff_restrict hW).mpr hfW
  have he : f =ᵐ[volumeOn U] V.indicator f + W.indicator f := by
    have hUnion : volumeOn U = volumeOn (V ∪ W) := by
      rw [hU]
      exact (Measure.restrict_union hVW hW).symm
    rw [hUnion]
    refine (ae_restrict_mem (hV.union hW)).mono ?_
    intro x hx
    rcases hx with hx | hx
    · rw [Pi.add_apply, indicator_of_mem hx, indicator_of_notMem
        (fun hw => Set.disjoint_left.mp hVW hx hw), add_zero]
    · rw [Pi.add_apply, indicator_of_mem hx, indicator_of_notMem
        (fun hv => Set.disjoint_left.mp hVW hv hx), zero_add]
  refine ⟨((hv.add hw).restrict U).ae_eq he.symm, ?_⟩
  rw [eLpNorm_congr_ae he]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  calc
    _ ≤ eLpNorm (V.indicator f) p volume + eLpNorm (W.indicator f) p volume := eLpNorm_add_le hp
    _ = _ := by rw [eLpNorm_indicator_eq_eLpNorm_restrict hV,
      eLpNorm_indicator_eq_eLpNorm_restrict hW]

/-- Reflected fluxes remain in the same Lebesgue space. Each reflected
half has exactly the original field norm. -/
theorem reflectedFlux_memLp_and_bound (I : Finset (Fin d)) (i : Fin d) (hi : i ∉ I)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : Vec d → Vec d}
    (hF : GradMemLpOn (orthantShell (insert i I) 2) p F) :
    GradMemLpOn (orthantShell I 2) p (reflectedFlux i F) ∧
      eLpNorm (fun x => vecEuclideanNorm (reflectedFlux i F x)) p (volumeOn (orthantShell I 2)) ≤
        2 * eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn (orthantShell (insert i I) 2)) := by
  let V := orthantShell (insert i I) 2
  let W := levelSide (orthantShell I 2) (fun x => -x i) 0 false
  let S := coordinateReflection ({i} : Finset (Fin d))
  have hVo := isOpen_orthantShell (insert i I) 2
  have hWo : IsOpen W :=
    isOpen_levelSide (isOpen_orthantShell I 2) (continuous_apply i).neg 0 false
  have hd : Disjoint V W := by
    dsimp only [V, W]
    rw [orthantShell_insert_eq_levelSide]
    exact pairwise_disjoint_levelSide _ _ (by decide : true ≠ false)
  have hP := measurePreserving_levelSide_reflection I i hi
  have hpos := eqOn_reflectedFlux_pos I i F
  have hneg := eqOn_reflectedFlux_neg I i F
  have ha (j : Fin d) : MemLp (fun x => reflectedFlux i F x j) p (volumeOn V) :=
    (hF j).ae_eq ((ae_restrict_mem hVo.measurableSet).mono
      fun x hx => congrFun (hpos hx).symm j)
  have hb (j : Fin d) : MemLp (fun x => reflectedFlux i F x j) p (volumeOn W) := by
    have hc := (hF j).comp_measurePreserving hP
    by_cases hj : j = i
    · refine hc.neg.ae_eq ((ae_restrict_mem hWo.measurableSet).mono fun x hx => ?_)
      change -F (S x) j = reflectedFlux i F x j
      rw [hneg hx]
      exact (ite_eq_left (Finset.mem_singleton.mpr hj)).symm.trans
        (coordinateReflection_apply {i} (F (S x)) j).symm
    · refine hc.ae_eq ((ae_restrict_mem hWo.measurableSet).mono fun x hx => ?_)
      change F (S x) j = reflectedFlux i F x j
      rw [hneg hx]
      exact (ite_eq_right (fun h => hj (Finset.mem_singleton.mp h))).symm.trans
        (coordinateReflection_apply {i} (F (S x)) j).symm
  have hmem : GradMemLpOn (orthantShell I 2) p (reflectedFlux i F) := fun j =>
    (memLp_glue_two hVo.measurableSet hWo.measurableSet hd
      (volumeOn_orthantShell_eq_add I i) hp (ha j) (hb j)).1
  refine ⟨hmem, ?_⟩
  have hpos' : (fun x => vecEuclideanNorm (reflectedFlux i F x)) =ᵐ[volumeOn V]
      (fun x => vecEuclideanNorm (F x)) :=
    (ae_restrict_mem hVo.measurableSet).mono fun x hx => congrArg vecEuclideanNorm (hpos hx)
  have hneg' : (fun x => vecEuclideanNorm (reflectedFlux i F x)) =ᵐ[volumeOn W]
      (fun x => vecEuclideanNorm (F (S x))) := (ae_restrict_mem hWo.measurableSet).mono
    fun x hx => (congrArg vecEuclideanNorm (hneg hx)).trans (vecEuclideanNorm_coordinateReflection _ _)
  have hn := hF.memLp_vecEuclideanNorm
  refine (memLp_glue_two hVo.measurableSet hWo.measurableSet hd
    (volumeOn_orthantShell_eq_add I i) hp (hn.ae_eq hpos'.symm)
    ((hn.comp_measurePreserving hP).ae_eq hneg'.symm)).2.trans_eq ?_
  rw [eLpNorm_congr_ae hpos', eLpNorm_congr_ae hneg']
  change _ + eLpNorm ((fun x => vecEuclideanNorm (F x)) ∘ S) p (volumeOn W) = _
  rw [eLpNorm_comp_measurePreserving hn.aestronglyMeasurable hP, two_mul]


private theorem exists_reflected_test (I : Finset (Fin d)) (i : Fin d) (hi : i ∉ I)
    (v : H1Function (orthantShell I 2)) :
    ∃ w : H1Function (orthantShell (insert i I) 2), ∀ {G : Vec d → Vec d},
      GradMemLpOn (orthantShell (insert i I) 2) 2 G →
      (∫ x in orthantShell I 2, vecDot (reflectedFlux i G x) (v.grad x)) =
        ∫ x in orthantShell (insert i I) 2, vecDot (G x) (w.grad x) := by
  let U := orthantShell I 2
  let V := orthantShell (insert i I) 2
  let W := levelSide U (fun x => -x i) 0 false
  let S := coordinateReflection ({i} : Finset (Fin d))
  let g : Vec d → ℝ := fun x => -x i
  have hVo := isOpen_orthantShell (insert i I) 2
  have hWo : IsOpen W := isOpen_levelSide (isOpen_orthantShell I 2) (continuous_apply i).neg 0 false
  have hVU : V ⊆ U := by
    dsimp only [V, U]
    rw [orthantShell_insert_eq_levelSide]
    exact levelSide_subset g 0 true
  have hWU : W ⊆ U := levelSide_subset g 0 false
  have hSpre : S ⁻¹' V = W := by
    dsimp only [S, V, W, U]
    rw [orthantShell_insert_eq_levelSide, preimage_levelSide_coordinateReflection I i hi]
  have hSInv : Function.Involutive S := coordinateReflection_involutive {i}
  have hMaps : MapsTo S V W := by
    intro x hx
    rw [← hSpre]
    change S (S x) ∈ V
    rwa [hSInv x]
  have hder : ∀ x ∈ V, ∀ k j, |fderiv ℝ S x (basisVec k) j| ≤ (1 : ℝ) := by
    intro x _ k j
    change |fderiv ℝ S.toContinuousLinearMap x (basisVec k) j| ≤ _
    rw [ContinuousLinearMap.fderiv, ContinuousLinearEquiv.coe_coe]
    exact (abs_apply_le_vecEuclideanNorm _ j).trans_eq (by
      change vecEuclideanNorm (coordinateReflection {i} (basisVec k)) = _
      rw [vecEuclideanNorm_coordinateReflection, vecEuclideanNorm_basisVec])
  let v' := pullbackH1 hVo hWo (S.toContinuousLinearMap.contDiff.contDiffOn (s := V))
    S.continuous.measurable hMaps (fun x _ => hSInv x)
    S.toContinuousLinearMap.lipschitzWith.lipschitzOnWith zero_le_one hder (v.restrict hWo hWU)
  have hv' : v'.grad = fun x => S (v.grad (S x)) := by
    change Poincare.pullbackGradient S (v.restrict hWo hWU).grad = _
    rw [H1Function.restrict_grad]
    exact pullbackGradient_coordinateReflection _ _
  let w := v.restrict hVo hVU + v'
  have he : w.grad = v.grad + v'.grad := by
    rw [H1Function.add_grad, H1Function.restrict_grad]
    rfl
  refine ⟨w, ?_⟩
  intro G hG
  have hP := measurePreserving_levelSide_reflection I i hi
  have hEmb : MeasurableEmbedding S := S.toHomeomorph.measurableEmbedding
  have hFlux := (reflectedFlux_memLp_and_bound I i hi (by norm_num : (1 : ℝ≥0∞) ≤ 2) hG).1
  have hpairV : IntegrableOn (fun x => vecDot (reflectedFlux i G x) (v.grad x)) V :=
    integrableOn_vecDot_of_memVectorL2On (fun j => (hFlux j).mono_measure (Measure.restrict_mono hVU le_rfl))
      (fun j => (v.gradMemL2 j).mono_measure (Measure.restrict_mono hVU le_rfl))
  have hpairW : IntegrableOn (fun x => vecDot (reflectedFlux i G x) (v.grad x)) W :=
    integrableOn_vecDot_of_memVectorL2On (fun j => (hFlux j).mono_measure (Measure.restrict_mono hWU le_rfl))
      (fun j => (v.gradMemL2 j).mono_measure (Measure.restrict_mono hWU le_rfl))
  have hsplit : (∫ x in U, vecDot (reflectedFlux i G x) (v.grad x)) =
      (∫ x in V, vecDot (reflectedFlux i G x) (v.grad x)) +
        ∫ x in W, vecDot (reflectedFlux i G x) (v.grad x) := by
    change (∫ x, vecDot (reflectedFlux i G x) (v.grad x) ∂volumeOn U) = _
    rw [volumeOn_orthantShell_eq_add I i, integral_add_measure hpairV hpairW]
  have hL : (∫ x in V, vecDot (reflectedFlux i G x) (v.grad x)) =
      ∫ x in V, vecDot (G x) (v.grad x) :=
    setIntegral_congr_fun hVo.measurableSet fun x hx => by rw [eqOn_reflectedFlux_pos I i G hx]
  have hR : (∫ x in W, vecDot (reflectedFlux i G x) (v.grad x)) =
      ∫ x in V, vecDot (G x) (v'.grad x) := by
    rw [← hP.integral_comp hEmb (fun x => vecDot (G x) (v'.grad x))]
    refine setIntegral_congr_fun hWo.measurableSet fun x hx => ?_
    rw [eqOn_reflectedFlux_neg I i G hx, hv']
    change vecDot (S (G (S x))) (v.grad x) = vecDot (G (S x)) (S (v.grad (S (S x))))
    rw [hSInv x]
    calc
      _ = vecDot (S (G (S x))) (S (S (v.grad x))) := by rw [hSInv]
      _ = _ := vecDot_coordinateReflection {i} _ _
  have hInt : IntegrableOn (fun x => vecDot (G x) (v.grad x)) V :=
    integrableOn_vecDot_of_memVectorL2On hG
      (fun j => (v.gradMemL2 j).mono_measure (Measure.restrict_mono hVU le_rfl))
  have hInt' : IntegrableOn (fun x => vecDot (G x) (v'.grad x)) V :=
    integrableOn_vecDot_of_memVectorL2On hG v'.gradMemL2
  rw [hsplit, hL, hR, he, ← integral_add hInt hInt']
  congr 1
  funext x
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem grad_cast {U : Set (Vec d)} {p q : ℝ≥0∞}
    (h : p = q) (u : W1pFunction U p) : (h ▸ u : W1pFunction U q).grad = u.grad := by
  subst q
  rfl

/-- The even Sobolev reflection solves the reflected all-test Neumann
equation, with the scalar forcing set to zero. -/
theorem exists_reflected_weakSolution (I : Finset (Fin d)) (i : Fin d) (hi : i ∉ I)
    {u : H1Function (orthantShell (insert i I) 2)} {F : Vec d → Vec d}
    (hu : IsWeakSolution u 0 F) :
    ∃ w : H1Function (orthantShell I 2), IsWeakSolution w 0 (reflectedFlux i F) ∧
      EqOn w.grad u.grad (orthantShell (insert i I) 2) := by
  let V := orthantShell (insert i I) 2
  let U := orthantShell I 2
  let W := levelSide U (fun x => -x i) 0 false
  have hnum : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := ENNReal.ofReal_ofNat 2
  let a : W1pFunction V (ENNReal.ofReal 2) := hnum.symm ▸ u.toW1pFunction
  have ha : a.grad = u.grad := grad_cast hnum.symm u.toW1pFunction
  obtain ⟨b, _, hd, _, hd'⟩ := exists_w1p_reflected_orthantShell_insert I i hi
    (by norm_num : (1 : ℝ) ≤ 2) a
  let b' : W1pFunction U 2 := hnum ▸ b
  let w : H1Function U := b'.toH1Function
  have hw : w.grad = b.grad := grad_cast hnum b
  rw [ha] at hd hd'
  have hwd : EqOn w.grad u.grad V := hw.symm ▸ hd
  have hv : w.grad =ᵐ[volumeOn U] reflectedFlux i u.grad := by
    rw [hw, volumeOn_orthantShell_eq_add I i]
    change (∀ᵐ x ∂(volumeOn V + volumeOn W), b.grad x = reflectedFlux i u.grad x)
    rw [ae_add_measure_iff]
    exact ⟨(ae_restrict_mem (isOpen_orthantShell (insert i I) 2).measurableSet).mono
        (fun x hx => (hd hx).trans (eqOn_reflectedFlux_pos I i u.grad hx).symm),
      (ae_restrict_mem (isOpen_levelSide (isOpen_orthantShell I 2)
        (continuous_apply i).neg 0 false).measurableSet).mono
        (fun x hx => (hd' hx).trans (eqOn_reflectedFlux_neg I i u.grad hx).symm)⟩
  refine ⟨w, ⟨MemLp.zero, (reflectedFlux_memLp_and_bound I i hi
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu.2.1).1, ?_⟩, hwd⟩
  intro v
  obtain ⟨z, hz⟩ := exists_reflected_test I i hi v
  rw [integral_congr_ae (hv.mono (fun x hx => congrArg (fun G => vecDot G (v.grad x)) hx)),
    hz u.gradMemL2, hz hu.2.1]
  simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using hu.2.2 z

end IsotropicDrift.Foundations.Clearing
