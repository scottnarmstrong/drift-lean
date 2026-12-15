/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.ReflectedSobolev
public import IsotropicDrift.Foundations.Bogovskii.NeumannReflectionTest
public import PDEFoundation.PDE.WeakDivergenceForm

/-!
# The scalar coefficient and the flux of the reflected Neumann problem

The change of variables is conformal. The exterior
coefficient is the Jacobian times the squared inverse of the
length dilation.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Exterior scalar coefficient obtained from the change of variables. -/
@[expose] noncomputable def exteriorNeumannWeight {d : ℕ} (x : Vec d) : ℝ :=
  (vecNormSq x) ^ 2 * ((vecNormSq x)⁻¹) ^ d

/-- Coefficient for the interior equation after the Neumann reflection. -/
@[expose] noncomputable def reflectedNeumannCoefficient {d : ℕ} (x : Vec d) : Mat d :=
  (if vecNormSq x ≤ 1 then 1 else exteriorNeumannWeight x) • (1 : Mat d)

/-- The datum for the interior equation after the Neumann reflection. -/
@[expose] noncomputable def reflectedNeumannFlux {d : ℕ} (F : Vec d → Vec d) (x : Vec d) : Vec d :=
  if vecNormSq x ≤ 1 then F x else exteriorNeumannWeight x • inversionGradient F x

/-- The enlarged ball is the ball and the outer collar up to a null sphere. -/
theorem ae_eq_unitBall_union_outerSphereCollar {d : ℕ} {b : ℝ} (hb : 1 < b) :
    euclideanBall (0 : Vec d) (Real.sqrt b) =ᵐ[(volume : Measure (Vec d))]
      euclideanBall (0 : Vec d) 1 ∪ outerSphereCollar b := by
  let V := euclideanBall (0 : Vec d) (Real.sqrt b)
  have hNull : volume {x : Vec d | vecNormSq x = 1} = 0 := by
    simpa only [euclideanSphere, euclideanSqDist, sub_zero, one_pow] using
      Gluing.volume_euclideanSphere (0 : Vec d) zero_lt_one
  have h := Gluing.volume_sdiff_iUnion_levelSide (U := V) hNull
  have he : (⋃ s, Gluing.levelSide V vecNormSq 1 s) =
      euclideanBall (0 : Vec d) 1 ∪ outerSphereCollar b := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      cases s
      · exact Or.inr (levelSide_reflection_false hb ▸ hs)
      · exact Or.inl (levelSide_reflection_true hb ▸ hs)
    · rintro (hs | hs)
      · exact ⟨true, (levelSide_reflection_true hb).symm ▸ hs⟩
      · exact ⟨false, (levelSide_reflection_false hb).symm ▸ hs⟩
  rw [he] at h
  have hs : euclideanBall (0 : Vec d) 1 ∪ outerSphereCollar b ⊆ V := by
    rw [← levelSide_reflection_true hb, ← levelSide_reflection_false hb]
    exact union_subset (Gluing.levelSide_subset _ _ _) (Gluing.levelSide_subset _ _ _)
  rw [ae_eq_set, sdiff_eq_empty.mpr hs, measure_empty]
  exact ⟨h, rfl⟩

/-- The two strict sides of the unit sphere in the enlarged ball are disjoint. -/
theorem disjoint_unitBall_outerSphereCollar {d : ℕ} (b : ℝ) :
    Disjoint (euclideanBall (0 : Vec d) 1) (outerSphereCollar b) := by
  apply Set.disjoint_left.mpr
  intro x hx ho
  have hx' : vecNormSq x < 1 := by
    simpa only [euclideanBall, Set.mem_ofPred_eq, euclideanSqDist, sub_zero, one_pow] using hx
  exact (not_lt_of_ge hx'.le) ho.1

/-- The weight on the exterior side has a finite uniform bound. -/
theorem exteriorNeumannWeight_bounds {d : ℕ} {b : ℝ} {x : Vec d} (hx : x ∈ outerSphereCollar b) :
    0 ≤ exteriorNeumannWeight x ∧ exteriorNeumannWeight x ≤ b ^ 2 := by
  have ha : 1 < vecNormSq x := hx.1
  have hxb : vecNormSq x < b := hx.2
  have hinv := inv_nonneg.mpr (vecNormSq_nonneg x)
  refine ⟨mul_nonneg (sq_nonneg _) (pow_nonneg hinv _), ?_⟩
  unfold exteriorNeumannWeight
  exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hinv (inv_le_one_of_one_le₀ ha.le)))
    |>.trans (pow_le_pow_left₀ (vecNormSq_nonneg x) hxb.le _)

/-- Reflection preserves the Lebesgue membership of a native input field
in the enlarged ball and bounds its Euclidean (L^p) norm. -/
theorem reflectedNeumannFlux_lp {d : ℕ} {b : ℝ} (hb : 1 < b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : Vec d → Vec d}
    (hm : AEMeasurable F (volumeOn (euclideanBall (0 : Vec d) 1)))
    (hF : MemLp (fun x => vecEuclideanNorm (F x)) p (volumeOn (euclideanBall (0 : Vec d) 1))) :
    let V := euclideanBall (0 : Vec d) (Real.sqrt b)
    let C := 1 + ENNReal.ofReal (b ^ 2) * ENNReal.ofReal (b ^ d) ^ (1 / p).toReal
    AEMeasurable (reflectedNeumannFlux F) (volumeOn V) ∧
      MemLp (fun x => vecEuclideanNorm (reflectedNeumannFlux F x)) p (volumeOn V) ∧
      eLpNorm (fun x => vecEuclideanNorm (reflectedNeumannFlux F x)) p (volumeOn V) ≤
        C * eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn (euclideanBall (0 : Vec d) 1)) := by
  let I := euclideanBall (0 : Vec d) 1
  let O := outerSphereCollar (d := d) b
  let V := euclideanBall (0 : Vec d) (Real.sqrt b)
  let F' := reflectedNeumannFlux F
  let G := fun x => vecEuclideanNorm (F' x)
  let D := ENNReal.ofReal (b ^ 2)
  let C := ENNReal.ofReal (b ^ d) ^ (1 / p).toReal
  have hDt : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCt : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hμ : volumeOn V = (volumeOn I) + (volumeOn O) := by
    rw [volumeOn, Measure.restrict_congr_set (ae_eq_unitBall_union_outerSphereCollar hb),
      Measure.restrict_union (disjoint_unitBall_outerSphereCollar b) (isOpen_outerSphereCollar b).measurableSet]
  have heI : F' =ᵐ[volumeOn I] F := by
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall (0 : Vec d) 1)] with x hx
    have hq : vecNormSq x < 1 := by
      simpa only [I, euclideanBall, Set.mem_ofPred_eq, euclideanSqDist, sub_zero, one_pow] using hx
    exact ite_eq_left hq.le
  have heO : F' =ᵐ[volumeOn O] (fun x => exteriorNeumannWeight x • inversionGradient F x) := by
    filter_upwards [ae_restrict_mem (isOpen_outerSphereCollar b).measurableSet] with x hx
    exact ite_eq_right (not_le.mpr hx.1)
  have hq : Measurable (vecNormSq (d := d)) := by unfold vecNormSq vecDot; fun_prop
  have hw : Measurable (exteriorNeumannWeight (d := d)) := (hq.pow_const _).mul (hq.inv.pow_const _)
  have hm' := hm.mono_ac (Measure.restrict_mono_set volume
    (innerSphereCollar_subset_unitBall (d := d) (b := b))).absolutelyContinuous
  have hi := aemeasurable_inversionGradient_outer hb hm'
  have hF'I : AEMeasurable F' (volumeOn I) := hm.congr heI.symm
  have hF'O : AEMeasurable F' (volumeOn O) := (hw.aemeasurable.smul hi).congr heO.symm
  have hG0 : AEMeasurable F' (volumeOn V) := by
    rw [hμ]
    exact hF'I.add_measure hF'O
  have hGi : eLpNorm G p (volumeOn I) = eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn I) :=
    eLpNorm_congr_ae (heI.mono fun x hx => congrArg vecEuclideanNorm hx)
  have hGo : eLpNorm G p (volumeOn O) ≤ D * C * eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn I) := by
    have hbnd : ∀ᵐ x ∂volumeOn O, ‖G x‖ ≤ ‖b ^ 2 • vecEuclideanNorm (inversionGradient F x)‖ := by
      filter_upwards [heO, ae_restrict_mem (isOpen_outerSphereCollar b).measurableSet] with x hx hxo
      change ‖vecEuclideanNorm (F' x)‖ ≤ ‖b ^ 2 * vecEuclideanNorm (inversionGradient F x)‖
      rw [hx, vecEuclideanNorm_smul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _)),
        abs_of_nonneg (exteriorNeumannWeight_bounds hxo).1, Real.norm_of_nonneg (mul_nonneg (sq_nonneg b) (vecEuclideanNorm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (exteriorNeumannWeight_bounds hxo).2 (vecEuclideanNorm_nonneg _)
    have hmG := continuous_vecEuclideanNorm.comp_aestronglyMeasurable hF'O.aestronglyMeasurable
    have hh := eLpNorm_mono_ae (p := p) hmG hbnd
    change _ ≤ eLpNorm (b ^ 2 • (fun x => vecEuclideanNorm (inversionGradient F x))) p (volumeOn O) at hh
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)] at hh
    refine hh.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_right
    refine (eLpNorm_inversionGradient_outer_le hb hm').trans ?_
    apply mul_le_mul_right
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume innerSphereCollar_subset_unitBall)
  have hG : eLpNorm G p (volumeOn V) ≤ (1 + D * C) * eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn I) := by
    have hI := measurableSet_euclideanBall (0 : Vec d) 1
    have hO := (isOpen_outerSphereCollar (d := d) b).measurableSet
    have he : (I ∪ O).indicator G = I.indicator G + O.indicator G := by
      funext x
      by_cases hx : x ∈ I
      · have ho : x ∉ O := fun ho => Set.disjoint_left.mp (disjoint_unitBall_outerSphereCollar b) hx ho
        rw [indicator_of_mem (show x ∈ I ∪ O from Or.inl hx), Pi.add_apply, indicator_of_mem hx, indicator_of_notMem ho, add_zero]
      · by_cases ho : x ∈ O
        · rw [indicator_of_mem (show x ∈ I ∪ O from Or.inr ho), Pi.add_apply, indicator_of_notMem hx, indicator_of_mem ho, zero_add]
        · rw [indicator_of_notMem (fun h => h.elim hx ho), Pi.add_apply, indicator_of_notMem hx,
            indicator_of_notMem ho, zero_add]
    change eLpNorm G p (volume.restrict V) ≤ _
    rw [Measure.restrict_congr_set (ae_eq_unitBall_union_outerSphereCollar hb),
      ← eLpNorm_indicator_eq_eLpNorm_restrict (hI.union hO), he, add_mul, one_mul]
    refine (eLpNorm_add_le hp).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hI, eLpNorm_indicator_eq_eLpNorm_restrict hO]
    exact add_le_add hGi.le hGo
  refine ⟨hG0, ?_, hG⟩
  exact hG.trans_lt (ENNReal.mul_lt_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hDt hCt⟩).lt_top hF.eLpNorm_lt_top)

end IsotropicDrift.Foundations.Bogovskii
