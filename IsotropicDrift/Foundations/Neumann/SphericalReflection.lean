/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.LevelReflection
public import IsotropicDrift.Foundations.Neumann.SphereCollar
import PDEFoundation.Sobolev.Trace.Chart.AtlasPartition

/-!
# Even spherical Sobolev reflection

A collar at either radial face of a round annulus can be reflected by
inversion. The finite gluing theorem gives the Sobolev extension needed
for the weak Neumann boundary argument of Section 4 of an earlier version.
-/

@[expose] public section

open MeasureTheory PDE Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

open IsotropicDrift.Foundations.Gluing

variable {d : ℕ}

/-- The signed squared radius makes the chosen physical side the sublevel
side in the gluing construction. -/
noncomputable def signedSqRadius (b : Bool) (x : Vec d) : ℝ :=
  if b then vecNormSq x else -vecNormSq x

/-- The matching signed squared wall radius. -/
noncomputable def signedSqWall (b : Bool) (r : ℝ) : ℝ :=
  if b then r ^ 2 else -(r ^ 2)

/-- The full reciprocal collar about the centered sphere of radius r. -/
def sphereCollar (r a : ℝ) : Set (Vec d) :=
  roundAnnulus 0 a (r ^ 2 / a)

/-- The physical side is the sublevel of the signed squared radius.
The sign selects whether that side lies inside or outside the sphere. -/
def signedSphereSide (b : Bool) (r a : ℝ) (s : Bool) : Set (Vec d) :=
  levelSide (sphereCollar r a) (signedSqRadius b) (signedSqWall b r) s

private theorem radius_lt_reciprocal {r a : ℝ} (ha : 0 < a) (har : a < r) :
    r < r ^ 2 / a :=
  (lt_div_iff₀ ha).2 (by
    nlinarith only [mul_lt_mul_of_pos_left har (ha.trans har)])

private theorem vecNormSq_lt_sq_iff {r : ℝ} (hr : 0 < r) (x : Vec d) :
    vecNormSq x < r ^ 2 ↔ vecEuclideanNorm x < r := by
  rw [← vecEuclideanNorm_sq]
  constructor <;> intro h <;> nlinarith only [h, vecEuclideanNorm_nonneg x, hr]

private theorem sq_lt_vecNormSq_iff {r : ℝ} (hr : 0 < r) (x : Vec d) :
    r ^ 2 < vecNormSq x ↔ r < vecEuclideanNorm x := by
  rw [← vecEuclideanNorm_sq]
  constructor <;> intro h <;> nlinarith only [h, vecEuclideanNorm_nonneg x, hr]

private theorem sphereCollar_mem {r a : ℝ} {x : Vec d} :
    x ∈ sphereCollar r a ↔ a < vecEuclideanNorm x ∧ vecEuclideanNorm x < r ^ 2 / a := by
  simp only [sphereCollar, roundAnnulus, mem_ofPred_eq, sub_zero]

private theorem mem_roundAnnulus_zero {a b : ℝ} {x : Vec d} :
    x ∈ roundAnnulus 0 a b ↔ a < vecEuclideanNorm x ∧ vecEuclideanNorm x < b := by
  simp only [roundAnnulus, mem_ofPred_eq, sub_zero]

private theorem sphereCollar_lower {r a : ℝ} (ha : 0 < a) (har : a < r) :
    sphereCollar (d := d) r a ∩ {x | vecNormSq x < r ^ 2} = roundAnnulus 0 a r := by
  ext x
  rw [mem_inter_iff, sphereCollar_mem, mem_ofPred_eq, vecNormSq_lt_sq_iff (ha.trans har),
    mem_roundAnnulus_zero]
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, h.2.trans (radius_lt_reciprocal ha har)⟩, h.2⟩⟩

private theorem sphereCollar_upper {r a : ℝ} (ha : 0 < a) (har : a < r) :
    sphereCollar (d := d) r a ∩ {x | r ^ 2 < vecNormSq x} =
      roundAnnulus 0 r (r ^ 2 / a) := by
  ext x
  rw [mem_inter_iff, sphereCollar_mem, mem_ofPred_eq, sq_lt_vecNormSq_iff (ha.trans har),
    mem_roundAnnulus_zero]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨har.trans h.1, h.2⟩, h.1⟩⟩

/-- The sublevel side is the inner reciprocal collar for a positive
sign and the outer reciprocal collar for a negative sign. -/
theorem signedSphereSide_true {r a : ℝ} (ha : 0 < a) (har : a < r) (b : Bool) :
    signedSphereSide (d := d) b r a true =
      if b then roundAnnulus 0 a r else roundAnnulus 0 r (r ^ 2 / a) := by
  cases b
  · simpa only [signedSphereSide, levelSide, signedSqRadius, signedSqWall, Bool.false_eq_true,
      ite_false, neg_lt_neg_iff] using sphereCollar_upper (d := d) ha har
  · exact sphereCollar_lower ha har

/-- The superlevel side is the reciprocal image of the sublevel side. -/
theorem signedSphereSide_false {r a : ℝ} (ha : 0 < a) (har : a < r) (b : Bool) :
    signedSphereSide (d := d) b r a false =
      if b then roundAnnulus 0 r (r ^ 2 / a) else roundAnnulus 0 a r := by
  cases b
  · simpa only [signedSphereSide, levelSide, signedSqRadius, signedSqWall, Bool.false_eq_true,
      ite_false, neg_lt_neg_iff] using sphereCollar_lower (d := d) ha har
  · exact sphereCollar_upper ha har

private theorem sphereInversion_collar_mapsTo {r a : ℝ} (ha : 0 < a) (har : a < r) (b : Bool) :
    MapsTo (sphereInversion (d := d) r) (signedSphereSide b r a false) (signedSphereSide b r a true) := by
  have hr := ha.trans har
  have hrr : r ^ 2 / r = r := by field_simp
  have hra : r ^ 2 / (r ^ 2 / a) = a := by field_simp
  rw [signedSphereSide_true ha har, signedSphereSide_false ha har]
  cases b
  · simpa only [Bool.false_eq_true, ite_false, hrr] using
      (sphereInversion_mapsTo_roundAnnulus (d := d) (b := r) hr.ne' ha)
  · have h := sphereInversion_mapsTo_roundAnnulus (d := d) (b := r ^ 2 / a) hr.ne' hr
    rw [hra, hrr] at h
    exact h

/-- Inversion on either half-collar has finite Jacobian and derivative bounds. -/
theorem exists_sphereInversion_collar_bounds {r a : ℝ} (ha : 0 < a) (har : a < r) (b : Bool) :
    ∃ (J : ℝ≥0∞) (L : ℝ), J ≠ ∞ ∧ 0 ≤ L ∧
      Measure.map (sphereInversion (d := d) r) (volumeOn (signedSphereSide b r a false)) ≤
        J • volumeOn (signedSphereSide b r a true) ∧
      ∀ x ∈ signedSphereSide b r a false, ∀ i : Fin d,
        vecEuclideanNorm (fderiv ℝ (sphereInversion r) x (basisVec i)) ≤ L := by
  have hr := ha.trans har
  have hrr : r ^ 2 / r = r := by field_simp
  have hra : r ^ 2 / (r ^ 2 / a) = a := by field_simp
  rw [signedSphereSide_false ha har, signedSphereSide_true ha har]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨ENNReal.ofReal ((r ^ 2 / (r ^ 2 / r) ^ 2) ^ d), r ^ 2 / a ^ 2,
      ENNReal.ofReal_ne_top, by positivity, ?_, ?_⟩
    · simpa only [hrr] using map_volumeOn_sphereInversion_le (d := d) hr.ne' ha hr
    · intro x hx i
      simpa only [vecEuclideanNorm_basisVec, mul_one] using
        vecEuclideanNorm_fderiv_sphereInversion_le (r := r) ha hx (basisVec i)
  · simp only [ite_true]
    refine ⟨ENNReal.ofReal ((r ^ 2 / (r ^ 2 / (r ^ 2 / a)) ^ 2) ^ d), r ^ 2 / r ^ 2,
      ENNReal.ofReal_ne_top, by positivity, ?_, ?_⟩
    · simpa only [hrr, hra] using
        map_volumeOn_sphereInversion_le (d := d) hr.ne' hr (div_pos (sq_pos_of_pos hr) ha)
    · intro x hx i
      simpa only [vecEuclideanNorm_basisVec, mul_one] using
        vecEuclideanNorm_fderiv_sphereInversion_le (r := r) hr hx (basisVec i)

/-- Both halves of the signed collar are open. -/
theorem isOpen_signedSphereSide (b : Bool) (r a : ℝ) (s : Bool) :
    IsOpen (signedSphereSide (d := d) b r a s) := by
  apply isOpen_levelSide (isOpen_roundAnnulus ..)
  cases b
  · exact continuous_vecNormSq.neg
  · exact continuous_vecNormSq

/-- The two collar sides are disjoint. -/
theorem disjoint_signedSphereSides (b : Bool) (r a : ℝ) :
    Disjoint (signedSphereSide (d := d) b r a true) (signedSphereSide b r a false) :=
  pairwise_disjoint_levelSide (signedSqRadius b) (signedSqWall b r) (by decide)

/-- The shared spherical wall is null, so integrals over the full collar
are sums of the integrals on the two open sides. -/
theorem volumeOn_sphereCollar_eq_add {r : ℝ} (hr : 0 < r) (a : ℝ) (b : Bool) :
    volumeOn (sphereCollar (d := d) r a) =
      volumeOn (signedSphereSide b r a true) + volumeOn (signedSphereSide b r a false) := by
  have he (x : Vec d) : signedSqRadius b x = signedSqWall b r ↔ vecNormSq x = r ^ 2 := by
    cases b
    · exact neg_inj
    · rfl
  have hnull : volume {x : Vec d | signedSqRadius b x = signedSqWall b r} = 0 := by
    have heq : {x : Vec d | signedSqRadius b x = signedSqWall b r} = euclideanSphere 0 r := by
      ext x
      change signedSqRadius b x = signedSqWall b r ↔ euclideanSqDist x 0 = r ^ 2
      simpa only [euclideanSqDist, sub_zero] using he x
    rw [heq]
    exact volume_euclideanSphere _ hr
  let I := (⋃ s, signedSphereSide (d := d) b r a s)
  have hI : I = signedSphereSide b r a true ∪ signedSphereSide b r a false := by
    ext x
    change (x ∈ ⋃ s, signedSphereSide b r a s) ↔ _
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨s, hs⟩
      cases s
      · exact Or.inr hs
      · exact Or.inl hs
    · rintro (h | h)
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
  have hs : I ⊆ sphereCollar r a :=
    iUnion_subset fun s => levelSide_subset (signedSqRadius b) (signedSqWall b r) s
  have hn : volume (sphereCollar r a \ I) = 0 := volume_sdiff_iUnion_levelSide hnull
  have h_eq : sphereCollar r a \ (sphereCollar r a \ I) = I := by
    ext x
    constructor
    · rintro ⟨hx, hn'⟩
      by_contra h
      exact hn' ⟨hx, h⟩
    · exact fun hx => ⟨hs hx, fun h => h.2 hx⟩
  have hae := sdiff_null_ae_eq_self (s := sphereCollar r a) hn
  rw [h_eq, hI] at hae
  exact (Measure.restrict_congr_set hae.symm).trans
    (Measure.restrict_union (disjoint_signedSphereSides b r a)
      (isOpen_signedSphereSide b r a false).measurableSet)

/-- A Sobolev function on either half of a spherical collar has an even
extension by reciprocal reflection. The weak gradient on the reflected
side is the pullback through inversion. -/
theorem exists_w1p_reflected_across_sphere (hd : 0 < d) {r a : ℝ} (ha : 0 < a)
    (har : a < r) (b : Bool) {p : ℝ} (hp : 1 ≤ p)
    (u : W1pFunction (signedSphereSide (d := d) b r a true) (ENNReal.ofReal p)) :
    ∃ v : W1pFunction (sphereCollar r a) (ENNReal.ofReal p),
      EqOn v.toFun u.toFun (signedSphereSide b r a true) ∧
      EqOn v.grad u.grad (signedSphereSide b r a true) ∧
      EqOn v.toFun (u.toFun ∘ sphereInversion r) (signedSphereSide b r a false) ∧
      EqOn v.grad (pullbackGradient (sphereInversion r) u.grad) (signedSphereSide b r a false) := by
  have hr := ha.trans har
  let U := sphereCollar (d := d) r a
  have hUo : IsOpen U := isOpen_roundAnnulus ..
  have hball := isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    (show 0 < r ^ 2 / a by positivity)
  have hUb : Bornology.IsBounded U := hball.isBoundedDomain.isBounded.subset
    (roundAnnulus_subset_ball 0 a (by positivity))
  have hf : Continuous (signedSqRadius (d := d) b) := by
    cases b
    · exact continuous_vecNormSq.neg
    · exact continuous_vecNormSq
  have he (x : Vec d) : signedSqRadius b x = signedSqWall b r ↔ vecNormSq x = r ^ 2 := by
    cases b
    · exact neg_inj
    · rfl
  have hnull : volume {x : Vec d | signedSqRadius b x = signedSqWall b r} = 0 := by
    have hs : {x : Vec d | signedSqRadius b x = signedSqWall b r} = euclideanSphere 0 r := by
      ext x
      change signedSqRadius b x = signedSqWall b r ↔ euclideanSqDist x 0 = r ^ 2
      simpa only [euclideanSqDist, sub_zero] using he x
    rw [hs]
    exact volume_euclideanSphere _ hr
  have hinv : ContDiffOn ℝ 1 (sphereInversion r) U :=
    ((contDiffOn_sphereInversion r).of_le (by simp)).mono
      fun x hx => ne_zero_of_mem_positive_shell ha hx
  have hDens : TraceLane.ApproxW1p (signedSphereSide b r a true) p u := by
    have hVb := hUb.subset (levelSide_subset (U := U) (signedSqRadius b) (signedSqWall b r) true)
    have hVo := isOpen_levelSide hUo hf (signedSqWall b r) true
    have hBd : HasC1Boundary (signedSphereSide (d := d) b r a true) := by
      rw [signedSphereSide_true ha har]
      cases b
      · exact hasC1Boundary_roundAnnulus 0 hr (radius_lt_reciprocal ha har)
      · exact hasC1Boundary_roundAnnulus 0 ha har
    cases d with
    | zero => omega
    | succ n =>
      obtain ⟨A⟩ := TraceLane.exists_traceAtlas hVo hVb hBd
      exact TraceLane.exists_approxW1p hVo hVb A hp u
  obtain ⟨J, L, hJ, hL, hmap, hD⟩ := exists_sphereInversion_collar_bounds (d := d) ha har b
  exact exists_w1p_reflected_across_level hUo hUb hf hnull hinv (measurable_sphereInversion r)
    (fun x _ hx => sphereInversion_eq_self_of_sq r hr.ne' ((he x).mp hx))
    (sphereInversion_collar_mapsTo ha har b) hJ hmap hL hD hp u hDens

end IsotropicDrift.Foundations.Neumann
