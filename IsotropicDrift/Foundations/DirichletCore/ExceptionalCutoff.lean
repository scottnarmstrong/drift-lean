/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# The cutoff of the exceptional balls

The paper, Section 15.
-/

public section

open Filter Set PDE PDE.Ch4Infra
open scoped ENNReal Topology
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem quotientDistBalls_self (F : Set (Vec d × ℝ)) (x : Vec d) :
    quotientDistBalls F x x = 0 := by
  classical
  apply le_antisymm _ (quotientDistBalls_nonneg F x x)
  refine (quotientDistBalls_le_paidLength F (P := [x, x]) ⟨rfl, rfl⟩).trans ?_
  rw [paidLength_cons_cons, sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
  simp only [ite_self, zero_add]
  rfl

private theorem quotientDistSet_ne_top {F : Set (Vec d × ℝ)} {G : Set (Vec d)}
    (hG : G.Nonempty) (x : Vec d) : quotientDistSet F G x ≠ ⊤ := by
  obtain ⟨y, hy⟩ := hG
  exact ((iInf₂_le y hy : quotientDistSet F G x ≤ ENNReal.ofReal (quotientDistBalls F x y)).trans_lt
    ENNReal.ofReal_lt_top).ne

private theorem quotientDistSet_toReal_eucLip {F : Set (Vec d × ℝ)} (hF : IsLocallyFiniteBalls F)
    {G : Set (Vec d)} (hG : IsClosed G) (hGne : G.Nonempty) :
    EucLip 1 (fun x => (quotientDistSet F G x).toReal) := by
  intro x y
  obtain ⟨hP, _⟩ := quotientDist_lipschitz_constant F hF G hG hGne
  have h (a b : Vec d) : (quotientDistSet F G a).toReal ≤
      (quotientDistSet F G b).toReal + vecEuclideanNorm (a - b) := by
    have hb := quotientDistSet_ne_top (F := F) hGne b
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩) (hP a b)
    rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (vecEuclideanNorm_nonneg _)] at hh
  have hyx := h y x
  rw [vecEuclideanNorm_sub_comm y x] at hyx
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith only [hyx], by linarith only [h x y]⟩

/-- The exact ramp from Section 15 with its slope and vanishing
properties. F is the collapsed family and G is the closed exceptional cover.
The metric lower bound is the one supplied by l.quotient(b). -/
theorem exists_exceptional_cutoff {F : Set (Vec d × ℝ)} (hF : IsLocallyFiniteBalls F)
    {G : Set (Vec d)} (hG : IsClosed G) (hGne : G.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hpaid : ∀ x y : Vec d, 3 * ρ ≤ vecEuclideanNorm (x - y) →
      0.76 * vecEuclideanNorm (x - y) ≤ quotientDistBalls F x y) :
    let H := ⋃ B ∈ F, eBall B.1 B.2
    ∃ ψ : Vec d → ℝ,
      (∀ x, ψ x = min 1 (max 0 ((quotientDistSet F G x).toReal / ρ - 1))) ∧
      EucLip ρ⁻¹ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ x, vecEuclideanNorm (classicalGradient ψ x) ≤ ρ⁻¹) ∧
      (∀ x ∈ H, classicalGradient ψ x = 0) ∧
      (∀ x ∈ G, ψ x = 0) ∧
      (∀ x ∈ H, (connectedComponentIn H x ∩ G).Nonempty → ψ x = 0) ∧
      (∀ x, (∀ y ∈ G, 3 * ρ ≤ vecEuclideanNorm (x - y)) → ψ x = 1) := by
  intro H
  let t : Vec d → ℝ := fun x => (quotientDistSet F G x).toReal
  let ψ : Vec d → ℝ := fun x => min 1 (max 0 (t x / ρ - 1))
  have hL0 := inv_nonneg.mpr hρ.le
  have hL : EucLip ρ⁻¹ ψ := by
    have h := ((EucLip.smul ρ⁻¹ (quotientDistSet_toReal_eucLip hF hG hGne)).sub
      (EucLip.const (d := d) 1))
    have h' := (EucLip.const (d := d) 1).min ((EucLip.const (d := d) 0).max h)
    simpa only [ψ, t, smul_eq_mul, inv_mul_eq_div, abs_of_nonneg hL0, mul_one,
      add_zero, zero_add, max_eq_right hL0] using h'
  have hRange (x : Vec d) : 0 ≤ ψ x ∧ ψ x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hZero (x : Vec d) (hx : x ∈ G) : ψ x = 0 := by
    have hle : quotientDistSet F G x ≤ ENNReal.ofReal 0 := by
      rw [← quotientDistBalls_self F x]
      exact iInf₂_le x hx
    rw [ENNReal.ofReal_zero] at hle
    have he : quotientDistSet F G x = 0 := le_antisymm hle bot_le
    norm_num [ψ, t, he]
  have hLocal (x : Vec d) (hx : x ∈ H) : ψ =ᶠ[𝓝 x] fun _ => ψ x := by
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ eBall B.1 B.2 := (isOpen_eBall _ _).mem_nhds hxB
    apply hNear.mono
    intro y hy
    have hC := (quotientDist_lipschitz_constant F hF G hG hGne).2 B hB y
      (show y ∈ closedEBall B.1 B.2 from (show vecEuclideanNorm (y - B.1) < B.2 from hy).le)
      x (show x ∈ closedEBall B.1 B.2 from (show vecEuclideanNorm (x - B.1) < B.2 from hxB).le)
    change min 1 (max 0 ((quotientDistSet F G y).toReal / ρ - 1)) =
      min 1 (max 0 ((quotientDistSet F G x).toReal / ρ - 1))
    rw [hC]
  have hOpen : IsOpen H := isOpen_biUnion fun B _ => isOpen_eBall B.1 B.2
  refine ⟨ψ, fun _ => rfl, hL, hRange, ?_, ?_, hZero, ?_, ?_⟩
  · intro x
    by_cases hx : DifferentiableAt ℝ ψ x
    · exact hL.vecEuclideanNorm_classicalGradient_le hL0 hx
    · have he : classicalGradient ψ x = 0 := by
        funext i
        rw [classicalGradient_apply, fderiv_zero_of_not_differentiableAt hx]
        rfl
      rw [he, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hL0
  · intro x hx
    funext i
    rw [classicalGradient_apply, (hLocal x hx).fderiv_eq]
    simp
  · intro x hx hC
    obtain ⟨y, hyC, hyG⟩ := hC
    let A := {y ∈ H | ψ y = 0}
    let B := {y ∈ H | ψ y ≠ 0}
    have hNear (y : Vec d) (hy : y ∈ H) : ∀ᶠ u in 𝓝 y, u ∈ H := hOpen.mem_nhds hy
    have hOpenA : IsOpen A := isOpen_iff_mem_nhds.mpr fun y hy =>
      ((hNear y hy.1).and (hLocal y hy.1)).mono fun u hu => ⟨hu.1, hu.2.trans hy.2⟩
    have hOpenB : IsOpen B := isOpen_iff_mem_nhds.mpr fun y hy =>
      ((hNear y hy.1).and (hLocal y hy.1)).mono fun u hu => ⟨hu.1, hu.2.symm ▸ hy.2⟩
    by_contra h
    have hcover : connectedComponentIn H x ⊆ A ∪ B := by
      intro u hu
      have huH := connectedComponentIn_subset H x hu
      by_cases hψ : ψ u = 0
      · exact Or.inl ⟨huH, hψ⟩
      · exact Or.inr ⟨huH, hψ⟩
    obtain ⟨u, _, hua, hub⟩ := isPreconnected_connectedComponentIn A B hOpenA hOpenB hcover
      ⟨y, hyC, ⟨connectedComponentIn_subset H x hyC, hZero y hyG⟩⟩
      ⟨x, mem_connectedComponentIn hx, ⟨hx, h⟩⟩
    exact hub.2 hua.2
  · intro x hx
    have hge : ENNReal.ofReal (2 * ρ) ≤ quotientDistSet F G x := by
      refine le_iInf fun y => le_iInf fun hy => ENNReal.ofReal_le_ofReal ?_
      have h := hpaid x y (hx y hy)
      linarith only [hx y hy, h, hρ]
    have h := ENNReal.toReal_mono (quotientDistSet_ne_top (F := F) hGne x) hge
    rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hρ.le)] at h
    have h2 : 2 ≤ t x / ρ := (le_div_iff₀ hρ).mpr h
    exact min_eq_left ((by linarith only [h2] : 1 ≤ t x / ρ - 1).trans (le_max_right _ _))

end IsotropicDrift.Foundations.DirichletCore
