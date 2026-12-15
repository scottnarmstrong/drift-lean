/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.CapacityCutoff.Ball

/-!
# The quotient ramp at a conductor

Construct the cutoff in Section 13. Collapse precisely the old
balls meeting the collar. Since every ball of this sublist is small,
l.quotient(b) can be applied with the path region equal to the whole space.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal Topology Classical

namespace IsotropicDrift.Foundations.UnitCore

open Construction HarnackTools

variable {d : ℕ}

private theorem quotientDistBalls_le_norm (F : Set (Vec d × ℝ)) (x c : Vec d) :
    quotientDistBalls F x c ≤ vecEuclideanNorm (x - c) := by
  apply (quotientDistBalls_le_paidLength F (P := [x, c]) ⟨rfl, rfl⟩).trans
  rw [paidLength_cons_cons, vecEuclideanNorm_sub_comm c x]
  change (if ∃ B ∈ F, x ∈ closedEBall B.1 B.2 ∧ c ∈ closedEBall B.1 B.2
    then 0 else vecEuclideanNorm (x - c)) + 0 ≤ _
  rw [add_zero]
  split_ifs
  · exact vecEuclideanNorm_nonneg _
  · exact le_rfl

private theorem quotient_eucLip (F : Set (Vec d × ℝ)) (c : Vec d) :
    EucLip 1 (fun x => quotientDistBalls F x c) := by
  have h (x y : Vec d) :
      quotientDistBalls F x c ≤ vecEuclideanNorm (x - y) + quotientDistBalls F y c := by
    refine (quotientDistBalls_le_prefix F x y c).trans (add_le_add_left ?_ _)
    rw [vecEuclideanNorm_sub_comm x y]
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact le_rfl
  intro x y
  have h₁ := h x y
  have h₂ := h y x
  rw [vecEuclideanNorm_sub_comm y x] at h₂
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem quotient_eq_on_ball {F : Set (Vec d × ℝ)} {B : Vec d × ℝ}
    (hB : B ∈ F) (c : Vec d) {x y : Vec d}
    (hx : x ∈ closedEBall B.1 B.2) (hy : y ∈ closedEBall B.1 B.2) :
    quotientDistBalls F x c = quotientDistBalls F y c := by
  have h₁ := quotientDistBalls_le_prefix F x y c
  have h₂ := quotientDistBalls_le_prefix F y x c
  rw [ite_eq_left ⟨B, hB, hx, hy⟩, zero_add] at h₁
  rw [ite_eq_left ⟨B, hB, hy, hx⟩, zero_add] at h₂
  exact le_antisymm h₁ h₂

private theorem classicalGradient_eq_zero_of_locally_const {f : Vec d → ℝ} {x : Vec d}
    (h : f =ᶠ[𝓝 x] (fun _ => f x)) : classicalGradient f x = 0 := by
  funext i
  rw [classicalGradient_apply, h.fderiv_eq, fderiv_const_apply]
  rfl

/-- At the radii of Section 13, the quotient ramp has unit value
on the conductor, support inside its outer collar, and zero gradient on the
old balls. The smallness hypothesis is on the radii of the enlarged balls. -/
theorem exists_conductor_quotient_ramp (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S =>
      ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (c : Vec d) (ℓ : ℝ), 0 < ℓ →
      (∀ β ∈ H, (closedEBall β.center (2.10 * β.radius) ∩
        (eBall c (1.14 * ℓ) \ closedEBall c ℓ)).Nonempty → 2.10 * β.radius ≤ 0.0001 * ℓ) →
      ∃ ξ : Vec d → ℝ,
        EucLip (((1.12 - 1.03) * ℓ)⁻¹) ξ ∧
        tsupport ξ ⊆ eBall c (1.14 * ℓ) ∧
        (∀ x ∈ closedEBall c ℓ, ξ x = 1) ∧
        (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ ((1.12 - 1.03) * ℓ)⁻¹) ∧
        ∀ β ∈ H, ∀ x ∈ eBall β.center (2.10 * β.radius), classicalGradient ξ x = 0 := by
  apply forHierarchyScales_of_threshold (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))
  intro K hSep α hα _
  obtain ⟨N, hN⟩ := quotient_paid_threshold hd hα hSep
  refine ⟨N, ?_⟩
  intro S hS n H hH c ℓ hℓ hsmall
  let G := closedEBall c ℓ
  let O := eBall c (1.14 * ℓ)
  let H' := {β ∈ H | (closedEBall β.center (2.10 * β.radius) ∩ (O \ G)).Nonempty}
  let L := (fun β : Label d => (⟨β, β.center, 2.10 * β.radius⟩ : LBall d)) '' H'
  let F := ballsOfList L
  have hL : IsRescaledList H 2.10 L := by
    constructor
    · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ he
      change β = β' at he
      rw [he]
    · rintro _ ⟨β, hβ, rfl⟩
      have hpos := (hH.1.1 β hβ.1).1.le
      refine ⟨hβ.1, ?_, le_rfl, ?_⟩
      · change β.radius ≤ 2.10 * β.radius
        linarith only [hpos]
      · change vecEuclideanNorm (β.center - β.center) ≤ 2.10 * β.radius
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        positivity
  have hRad : 2 ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have hAtt := hRad.trans ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
    (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hA : (2.10 : ℝ) ≤ 2 * cRad d * cAttach d := by
    have h := mul_le_mul hRad hAtt (by norm_num) (by linarith only [hRad])
    linarith only [h]
  have hb : meetingRadius F univ ≤ ENNReal.ofReal ((0.0001 : ℝ) * ℓ) := by
    unfold meetingRadius
    refine iSup_le fun b => iSup_le fun hb => iSup_le fun _ => ?_
    obtain ⟨_, ⟨β, hβ, rfl⟩, rfl⟩ := hb
    exact ENNReal.ofReal_le_ofReal (hsmall β hβ.1 hβ.2)
  let q := fun x => quotientDistBalls F x c
  have hqsmall (x : Vec d) : q x ≤ vecEuclideanNorm (x - c) := quotientDistBalls_le_norm F x c
  have hqfar (x : Vec d) (hx : (1.14 : ℝ) * ℓ ≤ vecEuclideanNorm (x - c)) :
      0.99 * vecEuclideanNorm (x - c) ≤ q x := by
    apply le_quotientDistBalls F
    intro P hP
    apply (hN S hS n H hH 2.10 (by norm_num) hA L hL univ x c P hP (fun _ _ => mem_univ _)).2
    have hm : (1000 : ℝ≥0∞) * meetingRadius F univ ≤
        1000 * ENNReal.ofReal (0.0001 * ℓ) := by gcongr
    refine hm.trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hx, hℓ])
  let a : ℝ := 1.03 * ℓ
  let b : ℝ := 1.12 * ℓ
  have hab : a < b := by dsimp [a, b]; linarith only [hℓ]
  obtain ⟨hlip, _, h1, hs, hgrad⟩ :=
    CapacityCutoff.ramp_comp_capacity_bounds (quotient_eucLip F c) hab
  have hdiff : b - a = (1.12 - 1.03) * ℓ := by dsimp [a, b]; ring
  rw [hdiff] at hlip hgrad
  let ξ := fun x => ramp a b (q x)
  have hsupport : tsupport ξ ⊆ O := by
    intro x hx
    change vecEuclideanNorm (x - c) < 1.14 * ℓ
    by_contra! hfar
    have h := hqfar x hfar
    have ht : q x ≤ b := hs hx
    dsimp [b] at ht
    linarith only [hfar, h, ht, hℓ]
  have hinner : EqOn ξ (fun _ => 1) (eBall c (1.03 * ℓ)) := by
    intro x hx
    apply h1 x
    exact (hqsmall x).trans hx.le
  refine ⟨ξ, hlip, hsupport, fun x hx => h1 x ((hqsmall x).trans (show _ ≤ a from ?_)),
    hgrad, ?_⟩
  · change vecEuclideanNorm (x - c) ≤ ℓ at hx
    dsimp only [a]
    linarith only [hx, hℓ]
  · intro β hβ x hx
    by_cases hxo : x ∈ O
    · by_cases hxG : x ∈ G
      · have hxi : x ∈ eBall c (1.03 * ℓ) := by
          change vecEuclideanNorm (x - c) ≤ ℓ at hxG
          change vecEuclideanNorm (x - c) < 1.03 * ℓ
          linarith only [hxG, hℓ]
        have heq : ∀ᶠ y in 𝓝 x, y ∈ eBall c (1.03 * ℓ) :=
          (show IsOpen (eBall c (1.03 * ℓ)) from isOpen_lt
          (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds hxi
        apply classicalGradient_eq_zero_of_locally_const
        exact heq.mono fun y hy => (hinner hy).trans (hinner hxi).symm
      · have hsub : eBall β.center (2.10 * β.radius) ⊆ closedEBall β.center (2.10 * β.radius) := by
          intro y hy
          change vecEuclideanNorm (y - β.center) ≤ 2.10 * β.radius
          exact (show vecEuclideanNorm (y - β.center) < 2.10 * β.radius from hy).le
        have hβ' : β ∈ H' := ⟨hβ, x, hsub hx, hxo, hxG⟩
        have hβF : (β.center, 2.10 * β.radius) ∈ F := ⟨_, ⟨β, hβ', rfl⟩, rfl⟩
        have heq : ∀ᶠ y in 𝓝 x, y ∈ eBall β.center (2.10 * β.radius) :=
          (show IsOpen (eBall β.center (2.10 * β.radius)) from isOpen_lt
          (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds hx
        apply classicalGradient_eq_zero_of_locally_const
        exact heq.mono fun y hy => congrArg (ramp a b) (quotient_eq_on_ball hβF c (hsub hy) (hsub hx))
    · funext i
      rw [classicalGradient_apply, fderiv_of_notMem_tsupport ℝ (fun hp => hxo (hsupport hp))]
      rfl

end IsotropicDrift.Foundations.UnitCore
