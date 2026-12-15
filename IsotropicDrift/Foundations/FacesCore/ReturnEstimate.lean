/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.ReflectionData
public import PDEFoundation.Measure.NormalizedLp
public import PDEFoundation.Sobolev.H1.Basic
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Returning from the doubled cube to the original potentials

The last step of Section 8. One image of each parity
suffices. For the odd image use the reflection in the nearer of two
opposite faces, excluding their common bisecting hyperplane.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped BigOperators ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

private theorem reflectPoint_zero (y : Vec d) (h : ℝ) (x : Vec d) :
    reflectPoint y h (fun _ => 0) x = x := by
  funext i
  simp only [reflectPoint, ite_true]

private theorem faceTileParity_zero : faceTileParity (fun _ : Fin d => 0) = 1 := by
  simp only [faceTileParity, faceTileSign, ite_true, Finset.prod_const_one]

private theorem faceTileParity_update {s : SignType} (hs : s ≠ 0) (i : Fin d) :
    faceTileParity (Function.update (fun _ : Fin d => 0) i s) = -1 := by
  rw [faceTileParity, Finset.prod_eq_single i]
  · simp only [faceTileSign, Function.update_self, ite_eq_right hs]
  · intro j _ hj
    simp only [faceTileSign, Function.update_of_ne hj, ite_true]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem reflect_nearer_face_mem_twoCube {y x : Vec d} {h : ℝ} 
    (hx : x ∈ cube y h) (i : Fin d) (s : SignType)
    (hs : s = 1 ∧ y i < x i ∨ s = -1 ∧ x i < y i) :
    reflectPoint y h (Function.update (fun _ => 0) i s) x ∈ cube y (2 * h) := by
  intro j hj
  have hJ := hx j hj
  change y j - (2 * h) / 2 < reflectPoint y h (Function.update (fun _ => 0) i s) x j ∧
    reflectPoint y h (Function.update (fun _ => 0) i s) x j < y j + (2 * h) / 2
  by_cases he : j = i
  · subst j
    simp only [reflectPoint, Function.update_self]
    rcases hs with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · norm_num
      constructor <;> linarith only [hJ.1, hJ.2, hs]
    · norm_num
      constructor <;> linarith only [hJ.1, hJ.2, hs]
  · simp only [reflectPoint, Function.update_of_ne he, ite_true]
    constructor <;> linarith only [hJ.1, hJ.2]

private theorem volume_face_bisector (i : Fin d) (t : ℝ) :
    volume {x : Vec d | x i = t} = 0 := by
  classical
  let X := Function.update (fun _ : Fin d => (univ : Set ℝ)) i ({t} : Set ℝ)
  have he : {x : Vec d | x i = t} = univ.pi X := by
    ext x
    constructor
    · intro hx j _
      by_cases h : j = i
      · subst j
        change x i = t at hx
        simpa only [X, Function.update_self, mem_singleton_iff] using hx
      · simp only [X, Function.update_of_ne h, mem_univ]
    · intro hx
      have ht := hx i (mem_univ i)
      change x i = t
      simpa only [X, Function.update_self, mem_singleton_iff] using ht
  rw [he, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [show X i = {t} from Function.update_self i {t} _, measure_singleton]

private theorem reflected_part_norm_le {y : Vec d} {h : ℝ} (hh : 0 < h)
    (ε : Fin d → SignType) {S : Set (Vec d)} (hS : MeasurableSet S) (hSQ : S ⊆ cube y h)
    (hS2 : reflectPoint y h ε '' S ⊆ cube y (2 * h)) (p : ℝ≥0∞) (f : Vec d → ℝ) :
    eLpMeanNormOn (cube y h) p (S.indicator (fun x => f (reflectPoint y h ε x))) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ d)) ^ (1 / p).toReal * eLpMeanNormOn (cube y (2 * h)) p f := by
  let Q := cube y h
  let Q2 := cube y (2 * h)
  let R := reflectPoint y h ε
  let W := R '' S
  have hMP := (measurePreserving_reflectPoint y h ε).restrict_image_emb (reflectPoint_measurableEmbedding y h ε) S
  have hVol : volume Q2 = ENNReal.ofReal ((2 : ℝ) ^ d) * volume Q := by
    rw [PoincareForms.volume_cube y (show 0 < 2 * h by positivity), PoincareForms.volume_cube y hh,
      mul_pow, ENNReal.ofReal_mul (by positivity)]
  have hQ20 : volume Q2 ≠ 0 := (PoincareForms.volume_cube_pos y (by positivity)).ne'
  have hQ2t : volume Q2 ≠ ∞ := (PoincareForms.volume_cube_lt_top y (by positivity)).ne
  have hc : (volume Q)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ d) * (volume Q2)⁻¹ := by
    rw [← ENNReal.mul_left_inj hQ20 hQ2t, mul_assoc, ENNReal.inv_mul_cancel hQ20 hQ2t, mul_one,
      hVol, mul_left_comm, ENNReal.inv_mul_cancel (PoincareForms.volume_cube_pos y hh).ne'
        (PoincareForms.volume_cube_lt_top y hh).ne, mul_one]
  have hm : Measure.map R ((normalizedVolumeOn Q).restrict S) = (volume Q)⁻¹ • volumeOn W := by
    rw [normalizedVolumeOn, Measure.restrict_smul, volumeOn, Measure.restrict_restrict_of_subset hSQ, Measure.map_smul]
    · rw [hMP.map_eq]
    · exact hMP.measurable.aemeasurable
  have hmle : Measure.map R ((normalizedVolumeOn Q).restrict S) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d) • normalizedVolumeOn Q2 := by
    rw [hm, normalizedVolumeOn, smul_smul, ← hc]
    exact _root_.smul_le_smul_left (volume Q)⁻¹ (Measure.restrict_mono_set volume hS2)
  unfold eLpMeanNormOn
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS]
  have he : eLpNorm (fun x => f (R x)) p ((normalizedVolumeOn Q).restrict S) =
      eLpNorm f p (Measure.map R ((normalizedVolumeOn Q).restrict S)) :=
    ((reflectPoint_measurableEmbedding y h ε).eLpNorm_map_measure (g := f)).symm
  rw [he]
  exact eLpNorm_le_of_measure_le_smul hmle

private theorem face_pair_pointwise {y x : Vec d} {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    {K : Set (Vec d)} (hKQ : K ⊆ cube y h) (i : Fin d) (hx : x ∈ cube y h) (hneq : x i ≠ y i)
    (u v w : H1Function (cube y h)) (U : H1Function (cube y (3 * h)))
    (hU : ∀ ε, ∀ x ∈ faceTile y h ε, let z := reflectPoint y h ε x
      U.grad x = faceTileMatrix ε *ᵥ (if faceTileParity ε = 1 then
        u.grad z - (1 / 2 : ℝ) • w.grad z else -v.grad z + (1 / 2 : ℝ) • w.grad z))
    (hbw : vecEuclideanNorm (w.grad x) ≤ B) :
    let Q := cube y h
    let f := (faceReflectedSet y h K)ᶜ.indicator (fun x => vecEuclideanNorm (U.grad x))
    let g := Kᶜ.indicator (fun x => Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x)))
    let ε (s : SignType) := Function.update (fun _ : Fin d => (0 : SignType)) i s
    ‖g x‖ ≤ Q.indicator (fun x => f (reflectPoint y h (fun _ => 0) x)) x +
      (Q ∩ {z : Vec d | y i < z i}).indicator (fun x => f (reflectPoint y h (ε 1) x)) x +
      (Q ∩ {z : Vec d | z i < y i}).indicator (fun x => f (reflectPoint y h (ε (-1)) x)) x + B := by
  classical
  dsimp only
  let Q := cube y h
  let D := faceReflectedSet y h K
  let f := Dᶜ.indicator (fun x => vecEuclideanNorm (U.grad x))
  let g := Kᶜ.indicator (fun x => Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x)))
  let ε (s : SignType) := Function.update (fun _ : Fin d => (0 : SignType)) i s
  let Spos := Q ∩ {x : Vec d | y i < x i}
  let Sneg := Q ∩ {x : Vec d | x i < y i}
  let f₀ := Q.indicator (fun x => f (reflectPoint y h (fun _ => 0) x))
  let fpos := Spos.indicator (fun x => f (reflectPoint y h (ε 1) x))
  let fneg := Sneg.indicator (fun x => f (reflectPoint y h (ε (-1)) x))
  have hnorm (ε' : Fin d → SignType) (z : Vec d) :
      vecEuclideanNorm (faceTileMatrix ε' *ᵥ z) = vecEuclideanNorm z :=
    congrArg Real.sqrt (vecNormSq_faceTileMatrix ε' z)
  change ‖g x‖ ≤ f₀ x + fpos x + fneg x + B
  have hf (t : Vec d) : 0 ≤ f t := indicator_nonneg (fun _ _ => vecEuclideanNorm_nonneg _) _
  have hn₀ : 0 ≤ f₀ x := indicator_nonneg (fun _ _ => hf _) _
  have hnpos : 0 ≤ fpos x := indicator_nonneg (fun _ _ => hf _) _
  have hnneg : 0 ≤ fneg x := indicator_nonneg (fun _ _ => hf _) _
  by_cases hk : x ∈ K
  · rw [show g x = 0 from indicator_of_notMem (show x ∉ Kᶜ from fun hh => hh hk) _, norm_zero]
    linarith only [hn₀, hnpos, hnneg, hB]
  · have hfε (ε' : Fin d → SignType) : f (reflectPoint y h ε' x) =
        vecEuclideanNorm (U.grad (reflectPoint y h ε' x)) := by
      have ht := mem_faceReflectedSet_iff hh hKQ ε' (reflectPoint_image_cube y h ε' hx)
      rw [reflectPoint_involutive] at ht
      exact indicator_of_mem (mt ht.mp hk) _
    have hu : vecEuclideanNorm (u.grad x) ≤ f₀ x + B / 2 := by
      have hx₀ := reflectPoint_image_cube y h (fun _ => 0) hx
      have he := hU _ _ hx₀
      dsimp only at he
      simp only [reflectPoint_zero, faceTileParity_zero] at he
      have hF₀ : f₀ x = vecEuclideanNorm (U.grad x) := by
        rw [show f₀ x = _ from indicator_of_mem hx _, hfε, reflectPoint_zero]
      rw [hF₀, he, hnorm]
      calc
        _ = vecEuclideanNorm ((u.grad x - (1 / 2 : ℝ) • w.grad x) + (1 / 2 : ℝ) • w.grad x) := by
          rw [sub_add_cancel]
        _ ≤ _ := (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl (by
          rw [vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith only [hbw]))
    have hv (s : SignType) (hs : s ≠ 0) : vecEuclideanNorm (v.grad x) ≤ f (reflectPoint y h (ε s) x) + B / 2 := by
      have hz := reflectPoint_image_cube y h (ε s) hx
      have he := hU _ _ hz
      dsimp only at he
      rw [reflectPoint_involutive, faceTileParity_update hs, ite_eq_right (by norm_num : ¬ (-1 : ℝ) = 1)] at he
      rw [hfε, he, hnorm]
      have hb := vecEuclideanNorm_add_le (-v.grad x + (1 / 2 : ℝ) • w.grad x) (-((1 / 2 : ℝ) • w.grad x))
      rw [add_neg_cancel_right, vecEuclideanNorm_neg (v.grad x), vecEuclideanNorm_neg,
        vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hb
      linarith only [hb, hbw]
    have hv' : vecEuclideanNorm (v.grad x) ≤ fpos x + fneg x + B / 2 := by
      rcases lt_or_gt_of_ne hneq with hn | hp
      · have hval : fneg x = f (reflectPoint y h (ε (-1)) x) := indicator_of_mem (show x ∈ Sneg from ⟨hx, hn⟩) _
        linarith only [hv (-1) (by decide), hval, hnpos]
      · have hval : fpos x = f (reflectPoint y h (ε 1) x) := indicator_of_mem (show x ∈ Spos from ⟨hx, hp⟩) _
        linarith only [hv 1 (by decide), hval, hnneg]
    rw [show g x = _ from indicator_of_mem hk _, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hn : Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x)) ≤
        vecEuclideanNorm (u.grad x) + vecEuclideanNorm (v.grad x) := by
      rw [Real.sqrt_le_left (add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _))]
      have ha := vecEuclideanNorm_sq (u.grad x)
      have hb := vecEuclideanNorm_sq (v.grad x)
      have hab := mul_nonneg (vecEuclideanNorm_nonneg (u.grad x)) (vecEuclideanNorm_nonneg (v.grad x))
      nlinarith only [ha, hb, hab]
    linarith only [hn, hu, hv']

/-- Undo the reflection to estimate the normalized norm of the pair of
minimizing gradients on `Q \ K`, adding back the trial gradient. -/
theorem facePair_norm_le_of_reflection (hd : 0 < d) {y : Vec d} {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    {K : Set (Vec d)} (hK : MeasurableSet K) (hKQ : K ⊆ cube y h)
    (u v w : H1Function (cube y h)) (U : H1Function (cube y (3 * h)))
    (hU : ∀ ε, ∀ x ∈ faceTile y h ε, let z := reflectPoint y h ε x
      U.grad x = faceTileMatrix ε *ᵥ (if faceTileParity ε = 1 then
        u.grad z - (1 / 2 : ℝ) • w.grad z else -v.grad z + (1 / 2 : ℝ) • w.grad z))
    (hw : ∀ᵐ x ∂volumeOn (cube y h), vecEuclideanNorm (w.grad x) ≤ B)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpMeanNormOn (cube y h) p
      (Kᶜ.indicator (fun x => Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x)))) ≤
    (3 * (ENNReal.ofReal ((2 : ℝ) ^ d)) ^ (1 / p).toReal) *
      eLpMeanNormOn (cube y (2 * h)) p
        ((faceReflectedSet y h K)ᶜ.indicator (fun x => vecEuclideanNorm (U.grad x))) + ENNReal.ofReal B := by
  classical
  let Q := cube y h
  let Q2 := cube y (2 * h)
  let μ := normalizedVolumeOn Q
  let D := faceReflectedSet y h K
  let f := Dᶜ.indicator (fun x => vecEuclideanNorm (U.grad x))
  let g := Kᶜ.indicator (fun x => Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x)))
  let i : Fin d := ⟨0, hd⟩
  let ε (s : SignType) := Function.update (fun _ : Fin d => (0 : SignType)) i s
  let Spos := Q ∩ {x : Vec d | y i < x i}
  let Sneg := Q ∩ {x : Vec d | x i < y i}
  let f₀ := Q.indicator (fun x => f (reflectPoint y h (fun _ => 0) x))
  let fpos := Spos.indicator (fun x => f (reflectPoint y h (ε 1) x))
  let fneg := Sneg.indicator (fun x => f (reflectPoint y h (ε (-1)) x))
  have hQm := (PoincareForms.isOpen_cube y h).measurableSet
  have hSpos : MeasurableSet Spos := hQm.inter (measurableSet_lt measurable_const (measurable_pi_apply i))
  have hSneg : MeasurableSet Sneg := hQm.inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
  have hImgPos : reflectPoint y h (ε 1) '' Spos ⊆ Q2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact reflect_nearer_face_mem_twoCube hx.1 i 1 (Or.inl ⟨rfl, hx.2⟩)
  have hImgNeg : reflectPoint y h (ε (-1)) '' Sneg ⊆ Q2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact reflect_nearer_face_mem_twoCube hx.1 i (-1) (Or.inr ⟨rfl, hx.2⟩)
  have hImg₀ : reflectPoint y h (fun _ => 0) '' Q ⊆ Q2 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [reflectPoint_zero]
    intro j hj
    exact ⟨by linarith only [(hx j hj).1, hh], by linarith only [(hx j hj).2, hh]⟩
  have hfm : AEStronglyMeasurable g μ := by
    have hu := (memLp_pi_iff.mpr u.gradMemL2).aestronglyMeasurable
    have hv := (memLp_pi_iff.mpr v.gradMemL2).aestronglyMeasurable
    have hg := (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((continuous_vecNormSq.comp_aestronglyMeasurable hu).add
        (continuous_vecNormSq.comp_aestronglyMeasurable hv))).indicator hK.compl
    exact hg.smul_measure (volume Q)⁻¹
  have hpnt : ∀ᵐ x ∂μ, ‖g x‖ ≤ f₀ x + fpos x + fneg x + B := by
    have hb := measure_eq_zero_iff_ae_notMem.mp (volume_face_bisector i (y i))
    have hbμ : ∀ᵐ x ∂μ, x i ≠ y i :=
      Measure.ae_smul_measure_le (volume Q)⁻¹ (ae_mono Measure.restrict_le_self hb)
    have hqμ : ∀ᵐ x ∂μ, x ∈ Q :=
      Measure.ae_smul_measure_le (volume Q)⁻¹ (ae_restrict_mem (μ := volume) hQm)
    filter_upwards [hbμ, hqμ, Measure.ae_smul_measure_le (volume Q)⁻¹ hw] with x hneq hx hbw
    exact face_pair_pointwise hh hB hKQ i hx hneq u v w U hU hbw
  let : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
    (PoincareForms.volume_cube_pos y hh) (PoincareForms.volume_cube_lt_top y hh)
  let A := (ENNReal.ofReal ((2 : ℝ) ^ d)) ^ (1 / p).toReal * eLpMeanNormOn Q2 p f
  have h₀ : eLpNorm f₀ p μ ≤ A := reflected_part_norm_le hh _ hQm Subset.rfl hImg₀ p f
  have h₁ : eLpNorm fpos p μ ≤ A := reflected_part_norm_le hh _ hSpos inter_subset_left hImgPos p f
  have h₂ : eLpNorm fneg p μ ≤ A := reflected_part_norm_le hh _ hSneg inter_subset_left hImgNeg p f
  have hC : eLpNorm (fun _ : Vec d => B) p μ = ENNReal.ofReal B := by
    rw [eLpNorm_const B (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one,
      ← ofReal_norm, Real.norm_of_nonneg hB]
  change eLpNorm g p μ ≤ _
  calc
    _ ≤ eLpNorm (f₀ + fpos + fneg + fun _ => B) p μ := eLpNorm_mono_ae_real hfm hpnt
    _ ≤ eLpNorm f₀ p μ + eLpNorm fpos p μ + eLpNorm fneg p μ + eLpNorm (fun _ : Vec d => B) p μ := by
      have e₁ := eLpNorm_add_le (μ := μ) (f := f₀) (g := fpos) hp
      have e₂ := eLpNorm_add_le (μ := μ) (f := f₀ + fpos) (g := fneg) hp
      have e₃ := eLpNorm_add_le (μ := μ) (f := f₀ + fpos + fneg) (g := fun _ => B) hp
      exact e₃.trans (add_le_add (e₂.trans (add_le_add e₁ le_rfl)) le_rfl)
    _ ≤ A + A + A + ENNReal.ofReal B := by rw [hC]; exact add_le_add (add_le_add (add_le_add h₀ h₁) h₂) le_rfl
    _ = _ := by
      rw [← two_mul, ← add_one_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
      exact congrArg (· + ENNReal.ofReal B) (mul_assoc _ _ _).symm

end IsotropicDrift.Foundations.FacesCore
