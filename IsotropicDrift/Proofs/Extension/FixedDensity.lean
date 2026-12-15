/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import PDEFoundation.Geometry.EuclideanBall.Basic
import IsotropicDrift.Proofs.Extension.Coverage
import IsotropicDrift.Proofs.Extension.DensityConstants
import IsotropicDrift.Proofs.Extension.DensityPocket
import IsotropicDrift.Proofs.Extension.DensitySelection
import IsotropicDrift.Proofs.Extension.DensityVolume
import IsotropicDrift.Proofs.Extension.FixedDepth
import IsotropicDrift.Proofs.Extension.Incidence
import IsotropicDrift.Proofs.Extension.Topology
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Roots
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Uniform volume density of the exterior of a fixed obstacle

The two observation scales and the outward pocket give the dimensional
density lower bound in Section 8.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem radius_le_at_exterior_closure {Bs : Set (Label d)} {β : Label d} (hβ : β ∈ Bs)
    {z : Vec d} (hz : z ∈ closure (obstacleSet Bs)ᶜ) :
    β.radius ≤ vecEuclideanNorm (z - β.center) := by
  apply le_of_not_gt
  intro h
  have hd : Disjoint (obstacleSet Bs)ᶜ (eBall β.center β.radius) :=
    Set.disjoint_left.mpr fun x hx hxβ => hx (subset_closure (mem_iUnion₂.mpr ⟨β, hβ, hxβ⟩))
  exact Set.disjoint_left.mp (hd.closure_left (isOpen_eBall _ _)) hz h

private theorem density_transfer_scale {z : Vec d} {l r σ : ℝ} (hl : 0 < l)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hr : r = l ∨ r = σ * l)
    {K : Set (Vec d)} {δ : ℝ} (hδ : 0 < δ)
    (h : δ ^ d / 2 * (volume (eBall z r)).toReal ≤ (volume (eBall z r ∩ Kᶜ)).toReal) :
    δ ^ d / 2 * σ ^ d * (volume (eBall z l)).toReal ≤
      (volume (eBall z l ∩ Kᶜ)).toReal := by
  have hσl : σ * l ≤ l := mul_le_of_le_one_left hl.le hσ₁
  have hlr : r ≤ l := hr.elim (fun h => h ▸ le_rfl) (fun h => h ▸ hσl)
  have hrl : σ * l ≤ r := hr.elim (fun h => h ▸ hσl) (fun h => h ▸ le_rfl)
  have hsub {a b : ℝ} (hab : a ≤ b) : eBall z a ⊆ eBall z b :=
    fun x hx => (show vecEuclideanNorm (x - z) < a from hx).trans_le hab
  have hVr : σ ^ d * (volume (eBall z l)).toReal ≤ (volume (eBall z r)).toReal := by
    have he := ENNReal.toReal_mono (volume_eBall_ne_top z r)
      (measure_mono (μ := volume) (hsub hrl))
    rw [volume_eBall_scale z z hl (mul_pos hσ hl), mul_div_cancel_right₀ _ hl.ne',
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hσ.le _)] at he
    exact he
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hVr (by positivity)).trans (h.trans ?_)
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top (volume_eBall_ne_top z l) (measure_mono inter_subset_left))
    (measure_mono (inter_subset_inter_left _ (hsub hlr)))

/-- The density, geometric thresholds and volume budget are dimensional.
They serve every closed fixed obstacle and every exterior observation ball. -/
theorem exists_fixed_obstacle_density (hd : 3 ≤ d) :
    ∃ θ M R G v : ℝ, 0 < θ ∧ 100 ≤ M ∧ 2 ≤ R ∧ 0 < G ∧ 0 < v ∧
      ∀ {p : ConstructionParams d} {n : ℕ} {Bs : Set (Label d)}, IsFixedObstacleBalls p n Bs →
      100 * (cRad d * cAttach d) ≤ p.K.rSep →
      (R + 1) * (cRad d * cAttach d) ≤ p.K.rSep →
      M ≤ p.K.tau p.α * p.S.mBase →
      0 < gHole p.S → gHole p.S ≤ G → 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1 →
      Summable (fun i : ℕ => p.S.r i ^ (-((d : ℝ) * p.K.tau p.α / 8))) →
      (∑' i : ℕ, p.S.r i ^ (-((d : ℝ) * p.K.tau p.α / 8))) ≤ v →
      ∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ l > 0,
        θ * (volume (euclideanBall z l)).toReal ≤ (volume (euclideanBall z l ∩ (obstacleSet Bs)ᶜ)).toReal := by
  obtain ⟨M, hM, hvol⟩ := exists_uniform_lower_generation_volume hd
  obtain ⟨e, H, σ, R, G, v, he, he₁, heH, hH, hσ, hσ₁, hσH, hR, heR, hsepSmall,
    hG, hG₁, hgSmall, hAngle, hv, hbudget⟩ := exists_extension_density_constants hd
  let δ : ℝ := 1 / (8 * Real.sqrt (d : ℝ))
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ ^ d / 2 * σ ^ d, M, R, G, v, by positivity, hM, hR, hG, hv, ?_⟩
  intro p n Bs hBs hSep hSepR hScale hg hgG hgs hsum hV z hz l hl
  have hm := hM.trans hScale
  obtain ⟨hloc, _⟩ := fixed_obstacle_locallyFinite hd hBs hSep hm hg hgs
  obtain ⟨I, hI, A, t, L, hA, _, hL, ht, ht', hBeq⟩ := hBs
  let J := obstacleBalls t L
  have hi := (fixed_local_attachment_data hd hI hL hA ht ht' hSep hm hg hgs).2.2.1.1
  have hlocJ : LocallyFinite (fun B : J => B.val.ball) :=
    locallyFinite_retained_of_injOn hd hI hL hA ht ht' Subset.rfl hi
  have hpos : ∀ B ∈ J, 0 < B.radius := fun _ hB => retained_member_pos hd hI hL ht ht' hB
  have hgap : ∀ B ∈ J, ∀ D ∈ J, B.label.generation < D.label.generation →
      B.radius ≤ gHole p.S * D.radius :=
    fun _ hB _ hD => retained_radius_gap hd hI hL hA ht ht' hm hB hD
  have hsep : ∀ B ∈ J, ∀ D ∈ J, B ≠ D → B.label.generation = D.label.generation →
      R * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center) :=
    fun _ hB _ hD hne => retained_centers_separated_of_threshold hd hI hL hA ht ht'
      (le_trans (by norm_num) hR) hSepR hB hD (fun heq => hne (hi hB hD heq))
  have hinc : ∀ B ∈ J, ∀ D ∈ J, B.label.generation < D.label.generation →
      (eBall B.center (2 * B.radius) ∩ closure D.ball).Nonempty →
        vecEuclideanNorm (B.center - D.center) = D.radius :=
    fun _ hB _ hD => retained_older_incidence hd hI hL hA ht ht' hSep hm hg hgs hB hD
  have hout : ∀ B ∈ J, B.radius ≤ vecEuclideanNorm (z - B.center) := by
    intro B hB
    have hβ : B.toLabel ∈ Bs := hBeq.symm ▸ ⟨B, hB, rfl⟩
    exact radius_le_at_exterior_closure hβ hz
  have hg' := (mul_le_mul_of_nonneg_right hgG (le_trans (by norm_num) hH)).trans_lt hgSmall
  obtain ⟨r, hr, hcut⟩ :=
    exists_retained_density_scale (z := z) hl he heH hσ hσ₁ hσH hg.le hg' hsepSmall hpos hgap hsep
  have hr₀ : 0 < r := hr.elim (fun h => h ▸ hl) (fun h => h ▸ mul_pos hσ hl)
  have hAngle' : 2 * gHole p.S + 4 / H ≤ 1 / (10 * (d : ℝ)) :=
    (add_le_add (mul_le_mul_of_nonneg_left hgG (by norm_num)) le_rfl).trans hAngle
  obtain ⟨c, hc, hclear⟩ :=
    exists_big_ball_free_pocket hd hr₀ hH (hgG.trans hG₁) hR hAngle'
      hpos hout hlocJ hgap hsep hinc
  let W := eBall c (r / (8 * Real.sqrt d))
  have hcover : ∀ x ∈ obstacleSet Bs, ∃ B ∈ J, x ∈ closure B.ball := by
    intro x hx
    obtain ⟨β, hβ, hxB⟩ := fixed_obstacle_mem_closure_ball hloc hx
    rw [hBeq] at hβ
    obtain ⟨B, hB, rfl⟩ := hβ
    exact ⟨B, hB, hxB⟩
  have hlower : ∀ B ∈ J, B.radius < e * r →
      volume (eBall z r ∩ ⋃ D ∈ {D ∈ J | D.label.generation < B.label.generation}, closure D.ball) ≤
        ENNReal.ofReal v * volume (eBall z r) := by
    intro B hB hb
    have hb' := hb.le.trans (mul_le_of_le_one_left hr₀.le he₁)
    obtain ⟨hj, hjS⟩ := retained_generation_kMaxCondition hd hI hL hA ht ht' hB hb'
    refine (measure_mono ?_).trans (hvol p.S hScale hI z hr₀ hj hjS hsum hV)
    rintro x ⟨hx, hxU⟩
    obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hxU
    obtain ⟨hβ, hsub⟩ := closure_retainedBall_subset_nominal hd hI hL hA ht ht' hD.1
    exact ⟨hx, mem_iUnion₂.mpr ⟨D.label, ⟨hβ, hD.2⟩, hsub hxD⟩⟩
  have hvolW := volume_covered_density_pocket hr₀ he he₁ heR hpos hlocJ hsep
    (W := W) hc hcover hcut hclear hlower hv.le
  have hWeq : eBall c (δ * r) = W := by
    dsimp only [W, δ]
    rw [one_div_mul_eq_div]
  have hc' : eBall c (δ * r) ⊆ eBall z r := hWeq.symm ▸ (show W ⊆ eBall z r from hc)
  rw [← hWeq] at hvolW
  have hdens := exterior_density_of_pocket hr₀ hδ (by positivity) hbudget
    isClosed_closure.measurableSet hc' hvolW
  rw [← GoodLambda.eBall_eq_roundBall z hl]
  exact density_transfer_scale hl hσ hσ₁ hr hδ hdens

end IsotropicDrift.Construction

end
