/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.ContrPremises.CoveredVolume
import IsotropicDrift.Proofs.ContractionStep2.FacePairs
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Geometry.EuclideanBall.Basic

/-!
# Geometry of the obstacle `K` of premise (b) (`p.cstep#step3-b-obstacle`, Section 10)

`K` is the closure of `K^{(2.05)}` on the labels `I` interior to the children (`nominalList I`,
a `1`-rescaled list of `ℋ`), with balls `Bs = retainedLabels 2.05 (nominalList I)`. For `ℓ ≥ Λ₀ R`,
`R ≥ r_n` and base scale large (depending on `Λ₀`):

* the retained balls have radius at most `η_ext ℓ/16` (they form a `C_rad C_attach`-rescaled list,
  and `C_rad r̃_β ≤ γ_* r_n`);
* the `1.5`-dilates of the retained balls lie in the balls `B_{6 C_attach r̂_β}(x_β)`, which cover
  at most the fraction `f_* = Σ_j r_j^{-dτ/8}` of `B_{ℓ/10}(w)` (`l.hierarchy`(c));
* the same for `K` itself on `B_{ℓ/16}(w) ⊆ B_{ℓ/10}(w)`, as `K ⊆ ⋃ B̄_{6 r̂_β}(x_β)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem retained_ball_dilate_subset {t : ℝ} {L : Set (LBall d)} {H : Set (Label d)}
    (hres : IsRescaledList H (cRad d * cAttach d) (obstacleBalls t L)) (hr : ∀ β ∈ H, 0 < β.radius)
    {B : LBall d} (hB : B ∈ obstacleBalls t L) :
    eBall B.center (1.5 * B.radius) ⊆
      eBall B.label.center (6 * cAttach d * (cRad d * B.label.radius)) := by
  obtain ⟨hl, hlo, hhi, hdist⟩ := hres.2 B hB
  have hr0 := (hr _ hl).le
  have hA : 0 ≤ cRad d * cAttach d := by
    have := cRad_pos d
    have := zero_lt_one.trans_le (one_le_cAttach d)
    positivity
  intro y hy
  have hy' : PDE.vecEuclideanNorm (y - B.center) < 1.5 * B.radius := hy
  have ht := PDE.vecEuclideanNorm_add_le (y - B.center) (B.center - B.label.center)
  rw [sub_add_sub_cancel] at ht
  change PDE.vecEuclideanNorm (y - B.label.center) < _
  have h1 : 1.5 * B.radius ≤ 1.5 * (cRad d * cAttach d * B.label.radius) :=
    mul_le_mul_of_nonneg_left hhi (by norm_num)
  have h2 : 0 ≤ cRad d * cAttach d * B.label.radius := mul_nonneg hA hr0
  have h3 : 0 ≤ cRad d * (cAttach d * B.label.radius) := by
    have := cRad_pos d
    have := zero_lt_one.trans_le (one_le_cAttach d)
    positivity
  have h4 := lt_of_le_of_lt ht (add_lt_add_of_lt_of_le hy' hdist)
  have h5 : 6 * cAttach d * (cRad d * B.label.radius) = 6 * (cRad d * cAttach d * B.label.radius) := by
    ring
  rw [h5]
  linarith only [h4, h1, h2]

/-- **Geometry of the obstacle of premise (b)** (Section 10). -/
theorem obstacle_geometry (hd : 3 ≤ d) {Λ₀ : ℝ} (hΛ₀ : 10 ≤ Λ₀) :
    ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ I ⊆ H, ∀ (w : PDE.Vec d) (R ℓ : ℝ), 0 < R → S.r n ≤ R →
      Λ₀ * R ≤ ℓ → (∀ β ∈ I, eBall β.center (K.rSep * β.radius) ⊆ cube w ℓ) →
      let Bs := retainedLabels 2.05 (nominalList I)
      let f := ∑' j, S.r j ^ (-((d : ℝ) * K.tau α / 8))
      obstacleSet Bs = closure (fixedObstacle 2.05 (nominalList I)) ∧
      (∀ β ∈ Bs, β.radius ≤ etaExt d * (ℓ / 16)) ∧
      volume.real (eBall w (ℓ / 10) ∩ ⋃ β ∈ Bs, eBall β.center (1.5 * β.radius)) ≤
        f * volume.real (eBall w (ℓ / 10)) ∧
      volume.real (eBall w (ℓ / 16) ∩ obstacleSet Bs) ≤ f * volume.real (eBall w (ℓ / 10)) := by
  have hΛ₀' : 0 < Λ₀ := by linarith only [hΛ₀]
  have hA : 0 < cAttach d := zero_lt_one.trans_le (one_le_cAttach d)
  have hη : 0 < etaExt d := by
    unfold etaExt cZero
    have := cRad_pos d
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hFixed := fixed_radii hd
  unfold ForFixedLists at hFixed
  have hSmall : ForHierarchyScales d fun K α S => cAttach d * gammaStar S ≤ etaExt d * Λ₀ / 16 := by
    apply forHierarchyScales_of_thresholds 0 (etaExt d * Λ₀ / (16 * cAttach d)) (by positivity)
    intro K α S _ _ _ _ hγ
    calc _ ≤ cAttach d * (etaExt d * Λ₀ / (16 * cAttach d)) := mul_le_mul_of_nonneg_left hγ hA.le
      _ = _ := by field_simp
  have hPair := nominal_face_pair hd
  have hCov := hierarchy_covered_fraction hd
  refine (hFixed.and ((hSmall.and hPair).and hCov)).mono ?_
  intro K α S ⟨hfix, ⟨hsmall, hpair⟩, hcov⟩ n H hH I hI w R ℓ hR hrn hℓ hdet Bs f
  have hr (β : Label d) (hβ : β ∈ H) : 0 < β.radius := (hH.1.1 β hβ).1
  have hIH : IsHierarchy n I :=
    ⟨fun β hb => hH.1.1 β (hI hb), fun U hU => (hH.1.2 U hU).subset fun β hb => ⟨hI hb.1, hb.2⟩⟩
  have hl : IsRescaledList H 1 (nominalList I) := by
    obtain ⟨hi, ha⟩ := nominalList_isRescaledList hIH
    exact ⟨hi, fun b hb => ⟨hI (ha b hb).1, (ha b hb).2⟩⟩
  have hres := (hfix n H hH 1 le_rfl (by linarith only [one_le_cAttach d]) (nominalList I) hl
    2.05 (by norm_num) (by norm_num)).1
  have hball : ballsSet Bs = fixedObstacle 2.05 (nominalList I) := by
    ext x
    simp only [Bs, ballsSet, retainedLabels, fixedObstacle, ballsUnion, LBall.toLabel, LBall.ball,
      mem_iUnion, exists_prop, mem_image]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
      exact ⟨B, hB, hx⟩
    · rintro ⟨B, hB, hx⟩
      exact ⟨_, ⟨B, hB, rfl⟩, hx⟩
  have hsK : 0 < ℓ / 10 := by
    have := mul_pos hΛ₀' hR
    linarith only [hℓ, this]
  have hs10 : S.r n ≤ ℓ / 10 := by
    have h1 : 10 * R ≤ Λ₀ * R := mul_le_mul_of_nonneg_right hΛ₀ hR.le
    linarith only [hrn, h1, hℓ]
  obtain ⟨kmax, hkmax, _⟩ := kMax_existsUnique_at_scales hd S _ hsK
  have hcover := fun k hk hsk => (hcov n H hH w _ hsK kmax hkmax).1 k hk (Or.inr hsk)
  have hvol : ∀ J ⊆ H, volume.real (eBall w (ℓ / 10) ∩
      ⋃ β ∈ J, eBall β.center (6 * cAttach d * (cRad d * β.radius))) ≤
        f * volume.real (eBall w (ℓ / 10)) := fun J hJ =>
    covered_volume_le hd hH hJ w hsK hs10 hcover
  have hfin := volume_eBall_ne_top w (ℓ / 10)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [obstacleSet, hball]
  · rintro β ⟨B, hB, rfl⟩
    obtain ⟨hlab, _, hhi, _⟩ := hres.2 B hB
    have hg := label_radius_le_stage_mul S hH hlab
    have hgen : S.r B.label.generation ≤ R :=
      ((holeScale_radius_mono S) (hH.1.1 _ hlab).2.2).trans hrn
    have hγ : 0 ≤ gammaStar S := (gammaStar_pos (S := S)).le
    have hsm := hsmall
    have h1 : B.radius ≤ cAttach d * (gammaStar S * R) := by
      calc B.radius ≤ cRad d * cAttach d * B.label.radius := hhi
        _ = cAttach d * (cRad d * B.label.radius) := by ring
        _ ≤ cAttach d * (gammaStar S * S.r B.label.generation) :=
          mul_le_mul_of_nonneg_left hg (zero_lt_one.trans_le (one_le_cAttach d)).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgen hγ)
          (zero_lt_one.trans_le (one_le_cAttach d)).le
    have h2 : cAttach d * (gammaStar S * R) ≤ etaExt d * Λ₀ / 16 * R := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsm hR.le
    have h3 : etaExt d * Λ₀ / 16 * R ≤ etaExt d * (ℓ / 16) := by
      have := mul_le_mul_of_nonneg_left hℓ hη.le
      linarith only [this]
    exact (h1.trans h2).trans h3
  · refine le_trans (measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_left hfin)) (hvol
      {γ ∈ H | ∃ B ∈ obstacleBalls 2.05 (nominalList I), B.label = γ} fun _ h => h.1)
    rintro x ⟨hxB, hx⟩
    obtain ⟨_, ⟨B, hB, rfl⟩, hxβ⟩ := mem_iUnion₂.mp hx
    exact ⟨hxB, mem_iUnion₂.mpr ⟨B.label, ⟨(hres.2 B hB).1, B, hB, rfl⟩,
      retained_ball_dilate_subset hres hr hB hxβ⟩⟩
  · obtain ⟨_, _, hK12, hK2, _⟩ := hpair n H hH w ℓ I hI hdet
    refine le_trans (measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_left hfin))
      (hvol I hI)
    rintro x ⟨hxB, hxK⟩
    have hxK2 := hK2 (hK12 (by rw [obstacleSet, hball] at hxK; exact hxK))
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hxK2
    have hrb := hr β (hI hβ)
    have hc8 := (cRad_lt_mAttach_pow_lt_cAttach hd)
    have hlt : 6 * (cRad d * β.radius) < 6 * cAttach d * (cRad d * β.radius) := by
      have hc : 0 < cRad d * β.radius := mul_pos (cRad_pos d) hrb
      nlinarith only [hc, hc8.1, hc8.2, show (8 : ℝ) ≤ cRad d by
        unfold cRad
        linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 12) (n := d)]]
    refine ⟨eBall_mono_radius _ (by linarith only [hsK]) hxB, mem_iUnion₂.mpr ⟨β, hβ, ?_⟩⟩
    exact lt_of_le_of_lt (show PDE.vecEuclideanNorm (x - β.center) ≤ 6 * (cRad d * β.radius) from hxβ) hlt

end IsotropicDrift.Construction

end
