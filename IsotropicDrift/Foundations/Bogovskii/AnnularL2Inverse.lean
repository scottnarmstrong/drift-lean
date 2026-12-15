/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AnnularConnected
public import IsotropicDrift.Foundations.Bogovskii.L2PatchInverse
public import IsotropicDrift.Foundations.Bogovskii.ZeroBoundaryScale
import IsotropicDrift.Foundations.Bogovskii.ConnectedCover

/-!
# (L^2) Bogovskiĭ inversion on round annuli

On the annulus of outer radius one, solve on the star-shaped sectors
and join the solutions across their overlaps. Affine transport then
gives every translate and dilation with the same constant.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The round annulus is open. -/
theorem isOpen_roundAnnulus {d : ℕ} (c : Vec d) (r R : ℝ) :
    IsOpen (roundAnnulus c r R) :=
  let h : Continuous (fun x => vecEuclideanNorm (x - c)) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- A fixed annulus of positive outer radius has a zero-trace
divergence inverse bounded at exponent two. -/
theorem hasL2DivergenceEstimate_roundAnnulus {d : ℕ} (hd : 1 < d) (c : Vec d)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    hasL2DivergenceEstimate (roundAnnulus c r R) := by
  have hR := hr.trans_lt hrR
  have hd₀ : 0 < d := by omega
  obtain ⟨m, δ, α, s, hδ, hcover, hpatch⟩ := exists_starShaped_annularSector_cover c hr hrR
  let V (n : {n : Vec d // vecEuclideanNorm n = 1}) := annularSector c r R n.1 α
  let B := euclideanBall c R
  have hB := isOpenBoundedConvexDomain_euclideanBall c hR
  have hBn : B.Nonempty := ⟨c, (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
    (by rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl])⟩
  have hVB (n : {n : Vec d // vecEuclideanNorm n = 1}) : V n ⊆ B :=
    fun _ hx => (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr hx.1.2
  have hopen (n : {n : Vec d // vecEuclideanNorm n = 1}) : IsOpen (V n) :=
    isOpen_annularSector c r R n.1 α
  have hC (n : {n : Vec d // vecEuclideanNorm n = 1}) :
      (euclideanBall (c + m • n.1) δ).Nonempty := by
    refine ⟨c + m • n.1, (mem_euclideanBall_iff_vecEuclideanNorm_lt hδ).mpr ?_⟩
    rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  have hcover' : roundAnnulus c r R = ⋃ n ∈ s, V n := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn, hxn⟩ := hcover x hx
      exact mem_iUnion₂.mpr ⟨n, hn, hxn⟩
    · intro hx
      obtain ⟨n, _, hx'⟩ := mem_iUnion₂.mp hx
      exact hx'.1
  have hP := of_finset_openCover_of_isConnected (isPathConnected_roundAnnulus hd c hr hrR).isConnected
    s V (fun n _ => hopen n) (fun n hn => (hC n).mono (hpatch n hn).1) hcover'
    (fun U => U ⊆ B ∧ hasL2DivergenceEstimate U) ?_ ?_
  exact hP.2
  · intro n hn
    obtain ⟨hnB, hseg⟩ := hpatch n hn
    have hCopen := (isOpenBoundedConvexDomain_euclideanBall (c + m • n.1) hδ).isOpen
    refine ⟨hVB n, hasL2DivergenceEstimate_starShaped hd₀ (hopen n) hB (hVB n) hBn
      (hasEuclideanDiameterLE_euclideanBall c hR) (by positivity) hCopen (hC n) hnB ?_⟩
    intro y hy z hz
    rw [segment_symm]
    exact hseg z hz y hy
  · intro U₁ U₂ hU₁ hU₂ hInt h₁ h₂
    have hBfin := hB.isSobolevRegularDomain.volume_lt_top.ne
    exact ⟨union_subset h₁.1 h₂.1, hasL2DivergenceEstimate_union hU₁ hU₂ hInt
      (ne_top_of_le_ne_top hBfin (measure_mono h₁.1))
      (ne_top_of_le_ne_top hBfin (measure_mono h₂.1)) h₁.2 h₂.2⟩

/-- The affine image of a normalized annulus has the expected physical radii. -/
theorem affineImage_roundAnnulus {d : ℕ} (c : Vec d)
    {R : ℝ} (hR : 0 < R) (a : ℝ) :
    translateSet c (R • roundAnnulus (0 : Vec d) a 1) = roundAnnulus c (R * a) R := by
  ext x
  rw [mem_translateSet_iff_sub_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne' _ _]
  change (a < vecEuclideanNorm (R⁻¹ • (x - c) - 0) ∧
      vecEuclideanNorm (R⁻¹ • (x - c) - 0) < 1) ↔ _
  rw [sub_zero, vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
  constructor
  · intro h
    exact ⟨by simpa only [mul_comm] using (lt_div_iff₀ hR).mp h.1,
      by simpa only [one_mul] using (div_lt_iff₀ hR).mp h.2⟩
  · intro h
    exact ⟨(lt_div_iff₀ hR).mpr (by simpa only [mul_comm] using h.1),
      (div_lt_iff₀ hR).mpr (by simpa only [one_mul] using h.2)⟩

/-- A fixed inner-to-outer radius ratio gives an (L^2) bound with a
constant independent of the physical centre and radius. -/
theorem exists_annular_bogovskii_L2 {d : ℕ} (hd : 1 < d) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      ∀ {f : Vec d → ℝ}, MemLp f 2 (volumeOn (roundAnnulus c (R * a) R)) →
        (∫ x in roundAnnulus c (R * a) R, f x) = 0 →
        ∃ w : Fin d → H10Function (roundAnnulus c (R * a) R),
          (∀ᵐ x ∂volumeOn (roundAnnulus c (R * a) R), ∑ i, (w i).grad x i = f x) ∧
          ∀ i j, eLpNorm (fun x => (w i).grad x j) 2 (volumeOn (roundAnnulus c (R * a) R)) ≤
            C * eLpNorm f 2 (volumeOn (roundAnnulus c (R * a) R)) := by
  let U := roundAnnulus (0 : Vec d) a 1
  obtain ⟨C, hC, hsolve⟩ :
      hasL2DivergenceEstimate U := hasL2DivergenceEstimate_roundAnnulus hd 0 ha₀ ha₁
  refine ⟨C, hC, ?_⟩
  intro c R hR f hf hmean
  let V := translateSet c (R • U)
  have hV : V = roundAnnulus c (R * a) R := affineImage_roundAnnulus c hR a
  let f₀ (y : Vec d) := f (R • y + c)
  have hfV : MemLp f 2 (volumeOn V) := by rwa [hV]
  have hmV : (∫ x in V, f x) = 0 := by rwa [hV]
  have hmap : MemLp f 2 (Measure.map (fun y => R • y + c) (volumeOn U)) := by
    rw [DGNM.map_affineScale_volumeOn c hR U]
    exact hfV.smul_measure ENNReal.ofReal_ne_top
  have hf₀ : MemLp f₀ 2 (volumeOn U) :=
    hmap.comp_of_map (DGNM.affineScale c hR.ne').measurable.aemeasurable
  have hm₀ : (∫ y in U, f₀ y) = 0 := by
    dsimp only [f₀]
    rw [DGNM.setIntegral_comp_affineScale c hR]
    change (R ^ d)⁻¹ * (∫ x in V, f x) = 0
    rw [hmV, mul_zero]
  obtain ⟨u, hu, hnorm⟩ := hsolve hf₀ hm₀
  let v (i : Fin d) := affineH10 (u i) c hR
  have hcancel (y : Vec d) : R⁻¹ • (R • y + c - c) = y := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hdiv : ∀ᵐ x ∂volumeOn V, ∑ i, (v i).grad x i = f x := by
    apply (DGNM.ae_comp_affineScale_iff c hR (V := U)).mp
    filter_upwards [hu] with y hy
    simpa only [v, affineH10_grad, hcancel, f₀] using hy
  let A := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hA₀ : A ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR d)))
    ENNReal.ofReal_ne_top).ne'
  have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hbound (i j : Fin d) : eLpNorm (fun x => (v i).grad x j) 2 (volumeOn V) ≤
      C * eLpNorm f 2 (volumeOn V) := by
    have he : (fun y => (v i).grad (R • y + c) j) = fun y => (u i).grad y j := by
      funext y
      simp only [v, affineH10_grad, hcancel]
    have he₁ := DGNM.eLpNorm_comp_affineScale c hR U (fun x => (v i).grad x j) 2
    rw [he] at he₁
    have he₂ : eLpNorm f₀ 2 (volumeOn U) = A * eLpNorm f 2 (volumeOn V) :=
      DGNM.eLpNorm_comp_affineScale c hR U f 2
    have h := hnorm i j
    rw [he₁, he₂] at h
    have h' := mul_le_mul_right h A⁻¹
    change A⁻¹ * (A * eLpNorm (fun x => (v i).grad x j) 2 (volumeOn V)) ≤
      A⁻¹ * (C * (A * eLpNorm f 2 (volumeOn V))) at h'
    rw [mul_left_comm C A] at h'
    simpa only [ENNReal.inv_mul_cancel_left hA₀ hAt] using h'
  have H : ∃ v : Fin d → H10Function V,
      (∀ᵐ x ∂volumeOn V, ∑ i, (v i).grad x i = f x) ∧
      ∀ i j, eLpNorm (fun x => (v i).grad x j) 2 (volumeOn V) ≤ C * eLpNorm f 2 (volumeOn V) :=
    ⟨v, hdiv, hbound⟩
  rwa [hV] at H

end IsotropicDrift.Foundations.Bogovskii
