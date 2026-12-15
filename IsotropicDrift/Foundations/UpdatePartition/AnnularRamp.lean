/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic

/-!
# Support and values of the annular ramp

The ramp of Section 11 is one on the inner ball and
is supported in the ball stated at Section 11.
-/

public section

open Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem quotientDistBalls_le_euc (F : Set (Vec d × ℝ)) (x y z : Vec d) :
    quotientDistBalls F x z ≤ vecEuclideanNorm (x - y) + quotientDistBalls F y z := by
  refine (quotientDistBalls_le_prefix F x y z).trans (add_le_add_left ?_ _)
  rw [vecEuclideanNorm_sub_comm x y]
  split_ifs
  · exact vecEuclideanNorm_nonneg _
  · exact le_rfl

private theorem quotientDistBalls_self (F : Set (Vec d × ℝ)) (x : Vec d) :
    quotientDistBalls F x x = 0 := by
  refine le_antisymm ?_ (quotientDistBalls_nonneg F x x)
  exact quotientDistBalls_le_paidLength F (P := [x]) ⟨rfl, rfl⟩

private theorem continuous_quotientDistBalls_right (F : Set (Vec d × ℝ)) (z : Vec d) :
    Continuous (fun x => quotientDistBalls F x z) := by
  have hLip : LipschitzWith ⟨Real.sqrt d, Real.sqrt_nonneg _⟩ (fun x => quotientDistBalls F x z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    have h := quotientDistBalls_le_euc F x y z
    have h' := quotientDistBalls_le_euc F y x z
    rw [vecEuclideanNorm_sub_comm y x] at h'
    have hdist : |quotientDistBalls F x z - quotientDistBalls F y z| ≤
        vecEuclideanNorm (x - y) := abs_le.mpr ⟨by linarith only [h'], by linarith only [h]⟩
    exact hdist.trans (by rw [dist_eq_norm]; exact vecEuclideanNorm_le_sqrt_natCast_mul_norm _)
  exact hLip.continuous

/-- The ramp from Section 11 is continuous, with values in [0, 1]. -/
theorem annularRamp_continuous_and_mem_Icc (p : ConstructionParams d) (st : State d) (i : Label d) :
    Continuous (annularRamp p st i) ∧ ∀ x, annularRamp p st i x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · unfold annularRamp ramp
    exact continuous_const.max (continuous_const.min
      ((continuous_const.sub (continuous_quotientDistBalls_right _ _)).div_const _))
  · intro x
    unfold annularRamp ramp
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The inner value of the ramp (Section 11). -/
theorem annularRamp_eq_one (p : ConstructionParams d) (st : State d) {i : Label d}
    (hi : 0 < i.radius) {x : Vec d} (hx : x ∈ eBall i.center (1.15 * i.radius)) :
    annularRamp p st i x = 1 := by
  unfold annularRamp ramp
  let F := {q | ∃ j ∈ oldRoots p st, j.generation < i.generation ∧
    q = (j.center, 1.62 * j.radius)}
  have hdist := quotientDistBalls_le_euc F x i.center i.center
  rw [quotientDistBalls_self, add_zero] at hdist
  have hx' : vecEuclideanNorm (x - i.center) < 1.15 * i.radius := hx
  have hd : 0 < 1.37 * i.radius - 1.15 * i.radius := by linarith only [hi]
  have ht : 1 ≤ (1.37 * i.radius - quotientDistBalls F x i.center) /
      (1.37 * i.radius - 1.15 * i.radius) := by
    rw [le_div_iff₀ hd, one_mul]
    linarith only [hdist, hx']
  change max 0 (min 1 ((1.37 * i.radius - quotientDistBalls F x i.center) /
    (1.37 * i.radius - 1.15 * i.radius))) = 1
  rw [min_eq_left ht, max_eq_right zero_le_one]

/-- The outer support of the annular ramp at Section 11. -/
theorem annularRamp_tsupport_subset (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy S n st.labels → ∀ (p : ConstructionParams d), ∀ i ∈ oldRoots p st,
      tsupport (annularRamp p st i) ⊆ eBall i.center (1.39 * i.radius) := by
  have hfixed : ForHierarchyScales d fun K α S =>
      100 ≤ K.tau α * S.mBase ∧ 0 < gHole S ∧ gHole S ≤ 1 / 1000000 := by
    apply forHierarchyScales_fixed_geometry
    intro K α S _ hm hg hgsmall
    exact ⟨hm, hg, small_gHole hg hgsmall⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (oldRoots_subset_dilated_nominal hd)
    (ForHierarchyScales.and (quotientDist_paid_lower_bound hd) hfixed))
  intro K α S ⟨hRoots, hPaid, hm, hg, hgsmall⟩ n st hH p i hi
  obtain ⟨β, hβ, hβi⟩ := hRoots n st hH p hi
  have hr : 0 < i.radius := by
    rw [← hβi]
    exact mul_pos (by norm_num) (hH.1.1 β hβ).1
  let D (γ : Label d) : Label d := ⟨γ.center, 2.50 * γ.radius, γ.generation⟩
  let G : Set (Label d) :=
    {γ ∈ st.labels | D γ ∈ oldRoots p st ∧ γ.generation < i.generation}
  let L : Set (LBall d) :=
    (fun γ : Label d => ⟨γ, γ.center, 4.05 * γ.radius⟩) '' G
  let F : Set (Vec d × ℝ) := {q | ∃ j ∈ oldRoots p st, j.generation < i.generation ∧
    q = (j.center, 1.62 * j.radius)}
  have hL : IsRescaledList st.labels 4.05 L := by
    constructor
    · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
      change a = b at he
      rw [he]
    · rintro _ ⟨a, ha, rfl⟩
      have ha' : a ∈ st.labels := ha.1
      have hp := (hH.1.1 a ha').1
      refine ⟨ha', le_mul_of_one_le_left hp.le (by norm_num), le_rfl, ?_⟩
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      positivity
  have hFL : ballsOfList L = F := by
    ext q
    constructor
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      exact ⟨D γ, hγ.2.1, hγ.2.2, by dsimp only [D]; congr 1; ring⟩
    · rintro ⟨j, hj, hjk, rfl⟩
      obtain ⟨γ, hγ, rfl⟩ := hRoots n st hH p hj
      refine ⟨_, ⟨γ, ⟨hγ, hj, hjk⟩, rfl⟩, ?_⟩
      exact Prod.ext rfl (by change 4.05 * γ.radius = 1.62 * (2.50 * γ.radius); ring)
  have hC : 4.05 ≤ 2 * cRad d * cAttach d := by
    have hRad : (6 : ℝ) ≤ cRad d := by
      unfold cRad
      linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    exact (by linarith only [hRad] : 4.05 ≤ 2 * cRad d).trans
      (le_mul_of_one_le_right (by positivity) (one_le_cAttach d))
  have hgamma : gammaStar S ≤ gHole S := by
    exact le_mul_of_one_le_left (gammaStar_pos S).le (by linarith only [hC])
  have hRcap : meetingRadius (ballsOfList L) univ ≤ ENNReal.ofReal (i.radius / 1000) := by
    apply iSup_le
    intro q
    apply iSup_le
    rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    apply iSup_le
    intro _
    have hgen : γ.generation < β.generation := by rw [congrArg Label.generation hβi]; exact hγ.2.2
    have hrγ := label_radius_le_gammaStar_mul S hH hm hγ.1 hβ hgen
    have hβR := congrArg Label.radius hβi
    change 2.50 * β.radius = i.radius at hβR
    have hγβ := mul_le_mul_of_nonneg_right (hgamma.trans hgsmall) (hH.1.1 β hβ).1.le
    exact ENNReal.ofReal_le_ofReal (by dsimp; linarith only [hrγ, hγβ, hβR, hr])
  have hsupport : Function.support (annularRamp p st i) ⊆ closedEBall i.center (1.385 * i.radius) := by
    intro x hx
    by_contra hn
    have hx' : 1.385 * i.radius < vecEuclideanNorm (x - i.center) :=
      lt_of_not_ge (show ¬ vecEuclideanNorm (x - i.center) ≤ _ from hn)
    have hcap : 1000 * meetingRadius (ballsOfList L) univ ≤
        ENNReal.ofReal (vecEuclideanNorm (x - i.center)) := by
      refine (mul_le_mul_right hRcap _).trans ?_
      rw [show (1000 : ℝ≥0∞) = ENNReal.ofReal 1000 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1000)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hx', hr])
    have hdist : 1.37 * i.radius ≤ quotientDistBalls F x i.center := by
      rw [← hFL]
      apply le_quotientDistBalls
      intro P hP
      exact (by linarith only [hx', hr] : 1.37 * i.radius ≤
        0.99 * vecEuclideanNorm (x - i.center)).trans
        ((hPaid n st.labels hH 4.05 (by norm_num) hC L hL univ isClosed_univ x i.center P hP
          ⟨fun _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩).2 hcap)
    apply hx
    change max 0 (min 1 ((1.37 * i.radius - quotientDistBalls F x i.center) /
      (1.37 * i.radius - 1.15 * i.radius))) = 0
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdist) (by linarith only [hr])))
  have hclosed : IsClosed (closedEBall i.center (1.385 * i.radius)) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  exact (closure_minimal hsupport hclosed).trans (fun x hx => by
    change vecEuclideanNorm (x - i.center) ≤ 1.385 * i.radius at hx
    change vecEuclideanNorm (x - i.center) < 1.39 * i.radius
    linarith only [hx, hr])

end IsotropicDrift.Construction

end
