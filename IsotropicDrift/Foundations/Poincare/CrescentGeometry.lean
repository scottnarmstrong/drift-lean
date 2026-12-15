/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentRay
public import IsotropicDrift.Foundations.Poincare.OrthantShell

/-!
# The radius-preserving straightening of the physical crescent

Section 4 of an earlier version uses the unit-radius coordinates in which the parent exteriors
are strict inequalities `(T x)ᵢ + βᵢ |x|² > 0`. This formalizes the
straightening and its inverse on that geometry for the annular Poincaré estimates.
-/

public section

open Set

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

abbrev CoordEquiv (d : ℕ) := Vec d ≃L[ℝ] Vec d

/-- The shell with the indicated parent-ball exteriors read in unit coordinates. -/
@[expose] def physicalCrescent (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d)) (q : ℝ) :
    Set (Vec d) :=
  roundAnnulus 0 1 q ∩ {x | ∀ i ∈ I, 0 < T x i + vecNormSq x * β i}

/-- The translated ray direction used in the straightening formula. -/
@[expose] noncomputable def crescentDirection (T : CoordEquiv d) (β x : Vec d) : Vec d :=
  T (radialUnit x) + vecEuclideanNorm x • β

/-- The radius-preserving radial chart from the crescent to the orthant shell. -/
@[expose] noncomputable def crescentChart (T : CoordEquiv d) (β x : Vec d) : Vec d :=
  vecEuclideanNorm x • radialUnit (crescentDirection T β x)

/-- Inverse radial chart, obtained by positive ray intersection. -/
@[expose] noncomputable def crescentChartInv (T : CoordEquiv d) (β y : Vec d) : Vec d :=
  let a := T.symm (radialUnit y)
  let b := T.symm (vecEuclideanNorm y • β)
  vecEuclideanNorm y • (rayParameter a b • a - b)

private theorem vecNormSq_radialUnit {x : Vec d} (hx : x ≠ 0) :
    vecNormSq (radialUnit x) = 1 := by
  rw [← vecEuclideanNorm_sq, norm_radialUnit hx, one_pow]

private theorem norm_eq_one_of_vecNormSq_eq_one {x : Vec d} (hx : vecNormSq x = 1) :
    vecEuclideanNorm x = 1 := by
  rw [vecEuclideanNorm, hx, Real.sqrt_one]

/-- Enclosing the origin strictly prevents the translated direction from vanishing. -/
theorem crescentDirection_ne_zero (T : CoordEquiv d) (β : Vec d)
    {x : Vec d} (hx : x ≠ 0)
    (hb : vecNormSq (T.symm (vecEuclideanNorm x • β)) < 1) :
    crescentDirection T β x ≠ 0 := by
  intro h
  have ht := congrArg T.symm h
  simp only [crescentDirection, map_add, T.symm_apply_apply, map_zero] at ht
  have he : radialUnit x = -T.symm (vecEuclideanNorm x • β) := eq_neg_of_add_eq_zero_left ht
  have hn := vecNormSq_radialUnit hx
  rw [he, vecNormSq_neg] at hn
  exact (ne_of_lt hb) hn

/-- The straightening preserves the radius under the enclosure condition. -/
theorem vecEuclideanNorm_crescentChart (T : CoordEquiv d) (β : Vec d)
    {x : Vec d} (hx : x ≠ 0)
    (hb : vecNormSq (T.symm (vecEuclideanNorm x • β)) < 1) :
    vecEuclideanNorm (crescentChart T β x) = vecEuclideanNorm x := by
  rw [crescentChart, vecEuclideanNorm_smul, abs_of_nonneg (vecEuclideanNorm_nonneg _),
    norm_radialUnit (crescentDirection_ne_zero T β hx hb), mul_one]

private theorem sign_crescentDirection (T : CoordEquiv d) (β : Vec d)
    {x : Vec d} (hx : 0 < vecEuclideanNorm x) (i : Fin d) :
    0 < crescentDirection T β x i ↔ 0 < T x i + vecNormSq x * β i := by
  have hm : vecEuclideanNorm x * crescentDirection T β x i =
      T x i + vecNormSq x * β i := by
    simp only [crescentDirection, radialUnit, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, ← mul_assoc,
      ← pow_two, vecEuclideanNorm_sq]
  rw [← hm, mul_pos_iff_of_pos_left hx]

/-- The chart takes each parent inequality exactly to the corresponding coordinate sign. -/
theorem sign_crescentChart (T : CoordEquiv d) (β : Vec d)
    {x : Vec d} (hx : x ≠ 0)
    (hb : vecNormSq (T.symm (vecEuclideanNorm x • β)) < 1) (i : Fin d) :
    0 < crescentChart T β x i ↔ 0 < T x i + vecNormSq x * β i := by
  have hρ := vecEuclideanNorm_pos_iff.mpr hx
  have hv := vecEuclideanNorm_pos_iff.mpr (crescentDirection_ne_zero T β hx hb)
  change 0 < vecEuclideanNorm x *
    ((vecEuclideanNorm (crescentDirection T β x))⁻¹ * crescentDirection T β x i) ↔ _
  rw [mul_pos_iff_of_pos_left hρ, mul_pos_iff_of_pos_left (inv_pos.mpr hv)]
  exact sign_crescentDirection T β hρ i

private theorem radialUnit_crescentChart (T : CoordEquiv d) (β : Vec d) {x : Vec d}
    (hx : x ≠ 0) (hb : vecNormSq (T.symm (vecEuclideanNorm x • β)) < 1) :
    radialUnit (crescentChart T β x) = radialUnit (crescentDirection T β x) := by
  rw [crescentChart, radialUnit_smul _ (vecEuclideanNorm_pos_iff.mpr hx)]
  change (vecEuclideanNorm (radialUnit (crescentDirection T β x)))⁻¹ •
    radialUnit (crescentDirection T β x) = _
  rw [norm_radialUnit (crescentDirection_ne_zero T β hx hb), inv_one, one_smul]

/-- The ray formula inverts the chart on the physical shell. -/
theorem crescentChartInv_chart (T : CoordEquiv d) (β : Vec d) {x : Vec d}
    (hx : x ≠ 0) (hb : vecNormSq (T.symm (vecEuclideanNorm x • β)) < 1) :
    crescentChartInv T β (crescentChart T β x) = x := by
  let y := crescentDirection T β x
  let t := vecEuclideanNorm y
  have ht : 0 < t := vecEuclideanNorm_pos_iff.mpr (crescentDirection_ne_zero T β hx hb)
  let a := T.symm (radialUnit y)
  let b := T.symm (vecEuclideanNorm x • β)
  have ha : a ≠ 0 := by
    intro he
    have h := congrArg T he
    simp only [a, T.apply_symm_apply, map_zero] at h
    have hn := norm_radialUnit (crescentDirection_ne_zero T β hx hb)
    rw [show radialUnit (crescentDirection T β x) = 0 from h,
      vecEuclideanNorm_eq_zero_iff.mpr rfl] at hn
    exact zero_ne_one hn
  have he : t • a - b = radialUnit x := by
    dsimp only [a, b]
    rw [← map_smul, norm_smul_radialUnit_self (crescentDirection_ne_zero T β hx hb)]
    simp only [crescentDirection, map_add, T.symm_apply_apply, add_sub_cancel_right]
  have hEq := eq_rayParameter_of_pos_of_vecNormSq_eq_one ha hb ht
    (he.symm ▸ vecNormSq_radialUnit hx)
  rw [crescentChartInv, vecEuclideanNorm_crescentChart T β hx hb,
    radialUnit_crescentChart T β hx hb]
  change vecEuclideanNorm x • (rayParameter a b • a - b) = x
  rw [← hEq, he, norm_smul_radialUnit_self hx]

/-- The inverse chart also preserves the radius. -/
theorem vecEuclideanNorm_crescentChartInv (T : CoordEquiv d) (β : Vec d)
    {y : Vec d} (hy : y ≠ 0)
    (hb : vecNormSq (T.symm (vecEuclideanNorm y • β)) < 1) :
    vecEuclideanNorm (crescentChartInv T β y) = vecEuclideanNorm y := by
  let a := T.symm (radialUnit y)
  let b := T.symm (vecEuclideanNorm y • β)
  have ha : a ≠ 0 := by
    intro h
    have h' := congrArg T h
    simp only [a, T.apply_symm_apply, map_zero] at h'
    have hn := norm_radialUnit hy
    rw [h', vecEuclideanNorm_eq_zero_iff.mpr rfl] at hn
    exact zero_ne_one hn
  have hv := norm_eq_one_of_vecNormSq_eq_one (rayParameter_pos_and_spec ha hb).2
  change vecEuclideanNorm (vecEuclideanNorm y • (rayParameter a b • a - b)) = _
  rw [vecEuclideanNorm_smul, abs_of_nonneg (vecEuclideanNorm_nonneg _), hv, mul_one]

/-- The radial chart of the inverse image recovers the straightened point. -/
theorem crescentChart_chartInv (T : CoordEquiv d) (β : Vec d) {y : Vec d}
    (hy : y ≠ 0) (hb : vecNormSq (T.symm (vecEuclideanNorm y • β)) < 1) :
    crescentChart T β (crescentChartInv T β y) = y := by
  let s := vecEuclideanNorm y
  let a := T.symm (radialUnit y)
  let b := T.symm (s • β)
  let t := rayParameter a b
  let x := crescentChartInv T β y
  have hs : 0 < s := vecEuclideanNorm_pos_iff.mpr hy
  have ha : a ≠ 0 := by
    intro h
    have h' := congrArg T h
    simp only [a, T.apply_symm_apply, map_zero] at h'
    have hn := norm_radialUnit hy
    rw [h', vecEuclideanNorm_eq_zero_iff.mpr rfl] at hn
    exact zero_ne_one hn
  obtain ⟨ht, htv⟩ := rayParameter_pos_and_spec ha hb
  have hnorm : vecEuclideanNorm (t • a - b) = 1 := norm_eq_one_of_vecNormSq_eq_one htv
  have hx : vecEuclideanNorm x = s := vecEuclideanNorm_crescentChartInv T β hy hb
  have hu : radialUnit x = t • a - b := by
    change radialUnit (s • (t • a - b)) = _
    rw [radialUnit_smul _ hs, radialUnit, hnorm, inv_one, one_smul]
  have hDir : crescentDirection T β x = t • radialUnit y := by
    rw [crescentDirection, hx, hu, map_sub, map_smul]
    simp only [a, b, T.apply_symm_apply, sub_add_cancel]
  change crescentChart T β x = _
  rw [crescentChart, hx, hDir, radialUnit_smul _ ht, radialUnit, norm_radialUnit hy, inv_one,
    one_smul, norm_smul_radialUnit_self hy]


/-- The strict parent-wall inequalities define an open crescent. -/
theorem isOpen_physicalCrescent (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d)) (q : ℝ) :
    IsOpen (physicalCrescent T β I q) := by
  apply (isOpen_roundAnnulus _ _ _).inter
  have h : {x : Vec d | ∀ i ∈ I, 0 < T x i + vecNormSq x * β i} =
      ⋂ i : I, {x : Vec d | 0 < T x i.1 + vecNormSq x * β i.1} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun hx i => hx i.1 i.2, fun hx i hi => hx ⟨i, hi⟩⟩
  rw [h]
  apply isOpen_iInter_of_finite
  intro i
  have hn : Continuous (fun x : Vec d => vecNormSq x) := by
    simpa only [euclideanSqDist, sub_zero] using continuous_euclideanSqDist_left (0 : Vec d)
  exact isOpen_lt continuous_const (((continuous_apply i.1).comp T.continuous).add (hn.mul_const _))

/-- The radial chart sends a physical crescent to the orthant shell. -/
theorem mapsTo_crescentChart {q : ℝ} (hq : 1 < q)
    (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d))
    (hb : ∀ x ∈ roundAnnulus (0 : Vec d) 1 q,
      vecNormSq (T.symm (vecEuclideanNorm x • β)) < 1) :
    MapsTo (crescentChart T β) (physicalCrescent T β I q) (orthantShell I q) := by
  intro x hx
  have hmem (a : Vec d) : a ∈ roundAnnulus 0 1 q ↔
        1 < vecEuclideanNorm (a - 0) ∧ vecEuclideanNorm (a - 0) < q :=
    mem_roundAnnulus zero_le_one (zero_lt_one.trans hq)
  have hRad := (hmem x).mp hx.1
  simp only [sub_zero] at hRad
  have hx0 := vecEuclideanNorm_pos_iff.mp (zero_lt_one.trans hRad.1)
  refine ⟨(hmem _).mpr ?_, fun i hi => (sign_crescentChart T β hx0 (hb x hx.1) i).mpr (hx.2 i hi)⟩
  simpa only [sub_zero, vecEuclideanNorm_crescentChart T β hx0 (hb x hx.1)] using hRad

/-- The inverse formula sends the straightened shell back to the physical crescent. -/
theorem mapsTo_crescentChartInv {q : ℝ} (hq : 1 < q)
    (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d))
    (hb : ∀ x ∈ roundAnnulus (0 : Vec d) 1 q,
      vecNormSq (T.symm (vecEuclideanNorm x • β)) < 1) :
    MapsTo (crescentChartInv T β) (orthantShell I q) (physicalCrescent T β I q) := by
  intro y hy
  have hmem (a : Vec d) : a ∈ roundAnnulus 0 1 q ↔
        1 < vecEuclideanNorm (a - 0) ∧ vecEuclideanNorm (a - 0) < q :=
    mem_roundAnnulus zero_le_one (zero_lt_one.trans hq)
  have hRad := (hmem y).mp hy.1
  simp only [sub_zero] at hRad
  have hy0 := vecEuclideanNorm_pos_iff.mp (zero_lt_one.trans hRad.1)
  let x := crescentChartInv T β y
  have hx : vecEuclideanNorm x = vecEuclideanNorm y := vecEuclideanNorm_crescentChartInv T β hy0 (hb y hy.1)
  have hxW : x ∈ roundAnnulus (0 : Vec d) 1 q :=
    (hmem x).mpr (by simpa only [sub_zero, hx] using hRad)
  have hx0 : x ≠ 0 := vecEuclideanNorm_pos_iff.mp (by rw [hx]; exact zero_lt_one.trans hRad.1)
  refine ⟨hxW, fun i hi => (sign_crescentChart T β hx0 (hb x hxW) i).mp ?_⟩
  rw [show crescentChart T β x = y from crescentChart_chartInv T β hy0 (hb y hy.1)]
  exact hy.2 i hi

end IsotropicDrift.Foundations.Poincare
