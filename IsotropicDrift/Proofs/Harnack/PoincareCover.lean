/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Foundations.GeomCount.BallPacking
import IsotropicDrift.Foundations.GeomTopo.CoverGraph
import IsotropicDrift.Foundations.GeomTopo.HolesConnected
import IsotropicDrift.Foundations.GeomTopo.RadialMove
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Harnack.Exterior
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Separation
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The finite exterior Poincaré cover

The cover and the overlaps in Section 9, constructed in the original coordinates.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations
open IsotropicDrift.Foundations.HarnackCore (eBall_eq_euclideanBall)

variable {d : ℕ}

private theorem cZero_ge_twenty (hd : 3 ≤ d) : 20 ≤ cZero d := by
  have hs : 1 ≤ Real.sqrt (d : ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)).2 (by
      norm_num
      exact_mod_cast (show 1 ≤ d by omega))
  have hc : 1 ≤ cRad d := by
    rw [cRad]
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  unfold cZero
  calc
    20 ≤ 20 * (1 : ℝ) * 10 ^ 10 * 1 := by norm_num
    _ ≤ _ := by gcongr

private theorem norm_sub_le_add (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  simpa only [sub_add_sub_cancel] using vecEuclideanNorm_add_le (x - y) (y - z)

private theorem exterior_avoids (H : Set (Label d)) {x : Vec d}
    (hx : x ∉ closure (ballUnion 2.10 H)) {β : Label d} (hβ : β ∈ H) :
    2.10 * β.radius ≤ vecEuclideanNorm (x - β.center) :=
  le_of_not_gt fun h => hx (subset_closure (mem_iUnion₂.mpr ⟨β, hβ, h⟩))

private theorem pack_bound {s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 < ℓ) :
    1 + 2 * (s + s * ℓ / 2) / (s * ℓ / 4) = 1 + 2 * (1 + ℓ / 2) / (ℓ / 4) := by
  field_simp

/-- At the clearing radius there is a bounded connected cover. The half-radius
balls at its centers have the exterior half-volume needed for the chaining. -/
theorem harnack_poincare_cover (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ s : ℝ, 0 < s →
      (∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall 0 (2 * s)).Nonempty →
        β.radius ≤ s / 10 ^ 3) →
    let ℓ := 1 / (5 * cZero d)
    let R := s * ℓ
    ∃ t : Finset (Vec d),
      (t.card : ℝ) ≤ (1 + 2 * (1 + ℓ / 2) / (ℓ / 4)) ^ d ∧
      (∀ z ∈ t, eBall z (cZero d * R) ⊆ eBall 0 (1.25 * s)) ∧
      (eBall 0 s \ closure (ballUnion 2.10 H)) ⊆ ⋃ z ∈ t, eBall z R ∧
      (∀ z ∈ t, ENNReal.ofReal (1 / 2) * volume (eBall z (R / 2)) ≤
        volume (eBall z (R / 2) \ closure (ballUnion 2.10 H))) ∧
      ∀ a ∈ t, ∀ b ∈ t, Relation.ReflTransGen
        (fun a b => a ∈ t ∧ b ∈ t ∧ vecEuclideanNorm (a - b) < R / 2) a b := by
  let ℓ := 1 / (5 * cZero d)
  have hc := cZero_ge_twenty hd
  have hcp : 0 < cZero d := by linarith only [hc]
  have hℓ : 0 < ℓ := one_div_pos.mpr (mul_pos (by norm_num) hcp)
  have hℓmax : ℓ ≤ 1 / 100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [hc]
  have hsep : ForHierarchyScales d fun K _ _ => (11 : ℝ) ≤ K.rSep :=
    forHierarchyScales_of_threshold 11 (fun _ h _ _ _ => ⟨0, fun _ _ => h⟩)
  apply ((((holeScale_small (show 0 < ℓ / 17 by positivity)).and hsep).and
    (hierarchy_separation hd)).and (harnack_exterior_half_volume hd)).mono
  intro K _ _ ⟨⟨⟨⟨hg, _⟩, hK⟩, hseparate⟩, hvol⟩ n H hH s hs hsize
  let R := s * ℓ
  have hR : 0 < R := mul_pos hs hℓ
  have hRmax : R ≤ s / 100 := by
    simpa only [R, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hℓmax hs.le
  let J := {β ∈ H | (eBall β.center (2.10 * β.radius) ∩ eBall 0 (1.25 * s)).Nonempty ∧
    R / 8 < 2.10 * β.radius}
  have hnear (β : Label d)
      (hm : (eBall β.center (2.10 * β.radius) ∩ eBall 0 (1.25 * s)).Nonempty) :
      (eBall β.center (2.10 * β.radius) ∩ eBall 0 (2 * s)).Nonempty := by
    obtain ⟨x, hβ, hx⟩ := hm
    exact ⟨x, hβ, (show vecEuclideanNorm (x - 0) < _ from hx).trans (by linarith only [hs])⟩
  have hsmall (β : Label d) (hβ : β ∈ J) : β.radius ≤ s / 10 ^ 3 :=
    hsize β hβ.1 (hnear β hβ.2.1)
  have hJfin : J.Finite := by
    apply (hH.1.2 (Metric.ball 0 (2 * s)) Metric.isBounded_ball).subset
    intro β hβ
    obtain ⟨x, hxβ, hx⟩ := hβ.2.1
    have hdist := norm_sub_le_add β.center x 0
    rw [vecEuclideanNorm_sub_comm β.center x] at hdist
    refine ⟨hβ.1, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h₁ : vecEuclideanNorm (x - β.center) < 2.10 * β.radius := hxβ
    have h₂ : vecEuclideanNorm (x - 0) < 1.25 * s := hx
    have h₃ := hsmall β hβ
    norm_num at h₃
    exact (norm_le_vecEuclideanNorm _).trans_lt (by linarith only [hdist, h₁, h₂, h₃, hs])
  have hA : (1 : ℝ) ≤ 2 * cRad d * cAttach d := by
    have hrad : 1 ≤ cRad d := by
      rw [cRad]
      have h : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [h]
    have h := one_le_mul_of_one_le_of_one_le hrad (one_le_cAttach d)
    linarith only [h, show 2 * cRad d * cAttach d = 2 * (cRad d * cAttach d) by ring]
  have hgenLess (β β' : Label d) (hβ : β ∈ J) (hβ' : β' ∈ J)
      (hgen : β.generation < β'.generation) : False := by
    have hi := (hseparate n H hH 1 le_rfl hA (nominalList H) (nominalList_isRescaledList hH.1)).1
      ⟨β, β.center, β.radius⟩ (mem_image_of_mem _ hβ.1)
      ⟨β', β'.center, β'.radius⟩ (mem_image_of_mem _ hβ'.1) hgen
    change β.radius ≤ _ * β'.radius at hi
    have h' := (mul_le_mul_of_nonneg_left (hsmall β' hβ')
      (show 0 ≤ gHole _ from by
        unfold gHole gammaStar
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (cRad_pos d).le)
          (zero_le_one.trans (one_le_cAttach d))) (Real.rpow_nonneg (stage_radius_pos _ 0).le _))).trans_lt
      (mul_lt_mul_of_pos_right hg (show 0 < s / 10 ^ 3 by positivity))
    have hrel : ℓ / 17 * (s / 10 ^ 3) = R / 17000 := by dsimp only [R]; ring
    rw [hrel] at h'
    have hlarge := hβ.2.2
    exact (by linarith only [hi, h', hlarge, hR] : False)
  let w (β : Label d) := 2.10 * β.radius + R / 2
  have hw (β : Label d) (hβ : β ∈ J) : 0 < w β :=
    add_pos (mul_pos (by norm_num) (hH.1.1 β hβ.1).1) (by positivity)
  have hdis : Pairwise fun i j : J =>
      Disjoint (euclideanClosedBall i.val.center (w i.val))
        (euclideanClosedBall j.val.center (w j.val)) := by
    intro i j hij
    have hgen : i.val.generation = j.val.generation :=
      le_antisymm (le_of_not_gt fun h => hgenLess j i j.property i.property h)
        (le_of_not_gt fun h => hgenLess i j i.property j.property h)
    have hdist := hH.2.1 i i.property.1 j j.property.1 (fun h => hij (Subtype.ext h)) hgen
    have hi := i.property.2.2
    have hj := j.property.2.2
    have hri := (hH.1.1 i i.property.1).1
    have hrj := (hH.1.1 j j.property.1).1
    have hd' := (mul_le_mul_of_nonneg_right hK (add_nonneg hri.le hrj.le)).trans hdist
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have h₁ := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hw i i.property).le).mp hxi
    have h₂ := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hw j j.property).le).mp hxj
    have h₃ := norm_sub_le_add i.val.center x j.val.center
    rw [vecEuclideanNorm_sub_comm i.val.center x] at h₃
    dsimp only [w] at h₁ h₂
    exact (by linarith only [hi, hj, hri, hrj, hd', h₁, h₂, h₃] : False)
  let : Fintype J := hJfin.fintype
  classical
  let A := euclideanClosedBall (0 : Vec d) (s + R / 2) \
    ⋃ i : J, euclideanBall i.val.center (w i.val)
  have hApre : IsPreconnected A := by
    simpa only [A, Finset.mem_univ, iUnion_true] using
      isPreconnected_closedBall_diff_balls hd (show 0 ≤ s + R / 2 by positivity)
        (fun i : J => i.val.center) (fun i : J => w i.val) (fun i => hw i i.property)
        hdis Finset.univ
  have hAbound (z : Vec d) (hz : z ∈ A) : vecEuclideanNorm (z - 0) ≤ s + R / 2 :=
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hz.1
  obtain ⟨t, ht, _, hcard, hnet⟩ :=
    exists_finite_separated_ball_cover (0 : Vec d) (show 0 ≤ s + R / 2 by positivity)
      (show 0 < R / 4 by positivity) hAbound
  have hC : cZero d * R = s / 5 := by
    dsimp only [R, ℓ]
    field_simp
  have hcontain (z : Vec d) (hz : z ∈ t) :
      eBall z (cZero d * R) ⊆ eBall 0 (1.25 * s) := by
    intro x hx
    have hzx : vecEuclideanNorm (x - z) < cZero d * R := hx
    rw [hC] at hzx
    have hz' := hAbound z (ht hz)
    change vecEuclideanNorm (x - 0) < _
    exact (norm_sub_le_add x z 0).trans_lt (by linarith only [hzx, hz', hRmax, hs])
  have hmiss (z : Vec d) (hz : z ∈ t) (β : Label d) (hβ : β ∈ J) :
      w β ≤ vecEuclideanNorm (z - β.center) := by
    apply le_of_not_gt
    intro hz'
    exact (ht hz).2 (mem_iUnion.mpr ⟨⟨β, hβ⟩,
      (mem_euclideanBall_iff_vecEuclideanNorm_lt (hw β hβ)).mpr hz'⟩)
  have hclose (x : Vec d) (hx : x ∈ eBall 0 s \ closure (ballUnion 2.10 H)) :
      ∃ y ∈ A, vecEuclideanNorm (y - x) ≤ R / 2 := by
    by_cases h : x ∈ ⋃ i : J, euclideanBall i.val.center (w i.val)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      have ha := exterior_avoids H hx.2 i.property.1
      have hi' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (hw i i.property)).mp hi
      have hn : x ≠ i.val.center := by
        intro he
        rw [he, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at ha
        exact (mul_pos (by norm_num : (0 : ℝ) < 2.10) (hH.1.1 i i.property.1).1).not_ge ha
      let y := radialToSphere i.val.center (w i.val) x
      have hy : vecEuclideanNorm (y - i.val.center) = w i.val :=
        vecEuclideanNorm_radialToSphere_sub_center hn (hw i i.property)
      have hd' : vecEuclideanNorm (y - x) ≤ R / 2 := by
        apply vecEuclideanNorm_radialToSphere_sub_le hn _ hi'.le
        dsimp only [w]
        linarith only [ha]
      refine ⟨y, ⟨?_, ?_⟩, hd'⟩
      · apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
        have hx' : vecEuclideanNorm (x - 0) < s := hx.1
        exact (norm_sub_le_add y x 0).trans (by linarith only [hd', hx'])
      · intro hym
        obtain ⟨j, hj⟩ := mem_iUnion.mp hym
        have hj' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (hw j j.property)).mp hj
        have hij : i ≠ j := by
          intro he
          subst j
          exact hy.not_lt hj'
        exact Set.disjoint_left.mp (hdis hij)
          ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hw i i.property).le).mpr hy.le)
          ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hw j j.property).le).mpr hj'.le)
    · refine ⟨x, ⟨?_, h⟩, ?_⟩
      · apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
        have hx' : vecEuclideanNorm (x - 0) < s := hx.1
        linarith only [hx', hR]
      · rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        positivity
  refine ⟨t, ?_, hcontain, ?_, ?_, ?_⟩
  · rw [pack_bound hs hℓ] at hcard
    exact hcard
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hclose x hx
    obtain ⟨z, hz, hyz⟩ := hnet y hy
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    have hyz' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (show 0 < R / 4 by positivity)).mp hyz
    rw [vecEuclideanNorm_sub_comm y x] at hxy
    exact (norm_sub_le_add x y z).trans_lt (by linarith only [hxy, hyz', hR])
  · intro z hz
    apply hvol n H hH z (R / 2) (by positivity)
    intro β hβ hmeet
    have hsub : eBall z (R / 2) ⊆ eBall 0 (1.25 * s) :=
      fun x hx =>
        hcontain z hz ((show vecEuclideanNorm (x - z) < R / 2 from hx).trans_le
          (by rw [hC]; linarith only [hRmax, hs]))
    by_contra! hbig
    have hj : β ∈ J := ⟨hβ, hmeet.mono (inter_subset_inter_right _ hsub), by linarith only [hbig]⟩
    obtain ⟨x, hxb, hxz⟩ := hmeet
    have hb' : vecEuclideanNorm (x - β.center) < 2.10 * β.radius := hxb
    have hz' : vecEuclideanNorm (x - z) < R / 2 := hxz
    have ht' := norm_sub_le_add z x β.center
    rw [vecEuclideanNorm_sub_comm z x] at ht'
    have hm := hmiss z hz β hj
    dsimp only [w] at hm
    exact (by linarith only [hb', hz', ht', hm] : False)
  · intro a ha b hb
    have hcov : A ⊆ ⋃ z ∈ (↑t : Set (Vec d)), euclideanBall z (R / 4) :=
      fun x hx => by
        obtain ⟨z, hz, hxz⟩ := hnet x hx
        exact mem_iUnion₂.mpr ⟨z, Finset.mem_coe.mpr hz, hxz⟩
    have hmeet (z : Vec d) (hz : z ∈ (↑t : Set (Vec d))) :
        (A ∩ euclideanBall z (R / 4)).Nonempty := by
      refine ⟨z, ht hz, (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ?_⟩
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      positivity
    have hh := euclid_cover_graph_connected hApre (by positivity) (↑t : Set (Vec d)) hcov hmeet a ha b hb
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_coe.mp h.1, Finset.mem_coe.mp h.2.1,
      (show 2 * (R / 4) = R / 2 by ring) ▸ h.2.2⟩) _ _ hh

end IsotropicDrift.Construction

end
