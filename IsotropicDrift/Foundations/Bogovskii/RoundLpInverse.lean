/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AnnularL2Inverse
public import IsotropicDrift.Foundations.Bogovskii.LpPatchInverse
public import IsotropicDrift.Foundations.Bogovskii.LpInverseScale
import IsotropicDrift.Foundations.Bogovskii.ConnectedCover

/-!
# Scale-invariant divergence inversion at the higher exponents

In particular the exponents (2d) and (4d). Each patch is
star-shaped about a nonempty ball of averaging centres. A connected
finite cover and exact affine scaling give the uniform estimate
on the round annulus and on the round ball.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A fixed annulus has a zero-trace divergence inverse at finite
exponents away from two, with a separate value norm. -/
theorem hasLpDivergenceEstimate_roundAnnulus_finite {d : ℕ} (hd : 1 < d)
    {q : ℝ} (hq : 1 < q) (hq₂ : q ≠ 2) {v : ℝ≥0∞} [Fact (1 ≤ v)]
    (hvp : v ≤ ENNReal.ofReal q) (hv : v = 2 ∨ v = ENNReal.ofReal q) (c : Vec d)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    hasLpDivergenceEstimate (roundAnnulus c r R) (ENNReal.ofReal q) v := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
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
    (fun U => U ⊆ B ∧ hasLpDivergenceEstimate U p v) ?_ ?_
  exact hP.2
  · intro n hn
    obtain ⟨hnB, hseg⟩ := hpatch n hn
    have hCopen := (isOpenBoundedConvexDomain_euclideanBall (c + m • n.1) hδ).isOpen
    refine ⟨hVB n, hasLpDivergenceEstimate_starShaped_finite hd₀ hq hq₂ hvp hv (hopen n) hB (hVB n) hBn
      (hasEuclideanDiameterLE_euclideanBall c hR) (by positivity) hCopen (hC n) hnB ?_⟩
    intro y hy z hz
    rw [segment_symm]
    exact hseg z hz y hy
  · intro U₁ U₂ hU₁ hU₂ hInt h₁ h₂
    have hBfin := hB.isSobolevRegularDomain.volume_lt_top.ne
    exact ⟨union_subset h₁.1 h₂.1, hasLpDivergenceEstimate_union ENNReal.ofReal_ne_top Fact.out hvp hU₁ hU₂ hInt
      (ne_top_of_le_ne_top hBfin (measure_mono h₁.1))
      (ne_top_of_le_ne_top hBfin (measure_mono h₂.1)) h₁.2 h₂.2⟩

/-- A round annulus of fixed radius ratio has a dimension- and
exponent-dependent higher-exponent divergence bound, uniform in scale
and translation. -/
theorem exists_annular_bogovskii_high {d : ℕ} (hd : 1 < d) {q : ℝ} (hq : 2 < q)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    let p := ENNReal.ofReal q
    ∃ C B : ℝ≥0∞, C ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      ∀ {f : Vec d → ℝ}, MemLp f p (volumeOn (roundAnnulus c (R * a) R)) →
        (∫ x in roundAnnulus c (R * a) R, f x) = 0 →
        ∃ w : Fin d → W1pFunction (roundAnnulus c (R * a) R) p,
          (∀ i, (w i).HasSupportedSmoothApproximation) ∧
          (∀ᵐ x ∂volumeOn (roundAnnulus c (R * a) R), ∑ i, (w i).grad x i = f x) ∧
          (∀ i j, eLpNorm (fun x => (w i).grad x j) p (volumeOn (roundAnnulus c (R * a) R)) ≤
            C * eLpNorm f p (volumeOn (roundAnnulus c (R * a) R))) ∧
          ∀ i, eLpNorm (w i) 2 (volumeOn (roundAnnulus c (R * a) R)) ≤
            (ENNReal.ofReal R * B) * eLpNorm f 2 (volumeOn (roundAnnulus c (R * a) R)) := by
  obtain ⟨C, B, hC, hB, h⟩ := hasLpDivergenceEstimate_affine
    (hasLpDivergenceEstimate_roundAnnulus_finite hd (by linarith) (ne_of_gt hq)
      (v := 2) (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq.le)
      (Or.inl rfl) (0 : Vec d) ha₀ ha₁)
  refine ⟨C, B, hC, hB, ?_⟩
  intro c R hR
  have HS := @h c R hR
  rw [affineImage_roundAnnulus c hR a] at HS
  exact @HS

/-- A round ball has a higher-exponent divergence bound with a
constant depending only on dimension and exponent. -/
theorem exists_ball_bogovskii_high {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 2 < q) :
    let p := ENNReal.ofReal q
    ∃ C B : ℝ≥0∞, C ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      ∀ {f : Vec d → ℝ}, MemLp f p (volumeOn (euclideanBall c R)) →
        (∫ x in euclideanBall c R, f x) = 0 →
        ∃ w : Fin d → W1pFunction (euclideanBall c R) p,
          (∀ i, (w i).HasSupportedSmoothApproximation) ∧
          (∀ᵐ x ∂volumeOn (euclideanBall c R), ∑ i, (w i).grad x i = f x) ∧
          (∀ i j, eLpNorm (fun x => (w i).grad x j) p (volumeOn (euclideanBall c R)) ≤
            C * eLpNorm f p (volumeOn (euclideanBall c R))) ∧
          ∀ i, eLpNorm (w i) 2 (volumeOn (euclideanBall c R)) ≤
            (ENNReal.ofReal R * B) * eLpNorm f 2 (volumeOn (euclideanBall c R)) := by
  let U := euclideanBall (0 : Vec d) 1
  have hU := isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos
  have hUn : U.Nonempty := ⟨0, (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by norm_num : (0 : ℝ) < 1)).mpr (by rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; norm_num)⟩
  obtain ⟨C, B, hC, hB, h⟩ := hasLpDivergenceEstimate_affine
    (hasLpDivergenceEstimate_starShaped_finite hd (by linarith) (ne_of_gt hq) (r := 2)
      (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq.le) (Or.inl rfl) hU.isOpen hU Subset.rfl hUn
      (hasEuclideanDiameterLE_euclideanBall (0 : Vec d) one_pos) (by norm_num)
      hU.isOpen hUn Subset.rfl (fun _ hy _ hz => hU.convex.segment_subset hy hz))
  refine ⟨C, B, hC, hB, ?_⟩
  intro c R hR
  have HS := @h c R hR
  change (∀ {f : Vec d → ℝ}, MemLp f _ (volumeOn (translateSet c (R • U))) → _) at HS
  dsimp only [U] at HS
  rw [DGNM.translateSet_smul_euclideanBall c hR, mul_one] at HS
  exact @HS

end IsotropicDrift.Foundations.Bogovskii
