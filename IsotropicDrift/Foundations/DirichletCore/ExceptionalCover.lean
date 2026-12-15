/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Foundations.DirichletCore.ExceptionalCutoff
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# The exceptional cutoff for the stage hierarchy and cover

The paper, Section 15.
-/

public section

open Set PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem lies_in_closed_cover_ball (centers : Finset (Vec d)) (ρ : ℝ)
    {y : Vec d} (hy : y ∈ closure (⋃ o ∈ centers, eBall o ρ)) :
    ∃ o ∈ centers, vecEuclideanNorm (y - o) ≤ ρ := by
  rw [centers.closure_biUnion] at hy
  obtain ⟨o, ho, hy⟩ := mem_iUnion₂.mp hy
  refine ⟨o, ho, ?_⟩
  exact closure_minimal (fun x hx => (show vecEuclideanNorm (x - o) < ρ from hx).le)
    (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const) hy

/-- With the paid-length threshold of the hierarchy and the radius bound
at Section 15, the stage cutoff is zero on the closed cover and its incident
components, and one outside the fourfold cover. -/
theorem exists_hierarchy_exceptional_cutoff (hd : 3 ≤ d) (hα : 1 < α)
    (hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ m₀ : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α → m₀ ≤ p.S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (centers : Finset (Vec d)) {ρ : ℝ}, 0 < ρ →
      (∀ β ∈ H, 3.6 * (cRad d * β.radius) ≤ ρ / 30) →
      let B := ⋃ o ∈ centers, eBall o ρ
      let B₄ := ⋃ o ∈ centers, eBall o (4 * ρ)
      ∃ ψ : Vec d → ℝ, EucLip ρ⁻¹ ψ ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ x, vecEuclideanNorm (classicalGradient ψ x) ≤ ρ⁻¹) ∧
        (∀ x ∈ fillBalls H 3.6, classicalGradient ψ x = 0) ∧
        (∀ x ∈ closure B, ψ x = 0) ∧
        (∀ x ∈ fillBalls H 3.6,
          ¬Disjoint (connectedComponentIn (fillBalls H 3.6) x) (closure B) → ψ x = 0) ∧
        (∀ x ∉ B₄, ψ x = 1) := by
  obtain ⟨m₀, hBase⟩ := quotient_paid_threshold hd hα hSep
  refine ⟨m₀, ?_⟩
  rintro ⟨K', E, α', S, η, Λ⟩ hK hA
  dsimp only at hK hA
  subst K' α'
  intro hm n H hH centers ρ hρ hrad B B₄
  have hInv := inv_nonneg.mpr hρ.le
  by_cases hc : centers.Nonempty
  swap
  · have hEmpty : centers = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
    have hB : B = ∅ := by simp [B, hEmpty]
    have hD (x : Vec d) : classicalGradient (fun _ : Vec d => (1 : ℝ)) x = 0 := by
      funext i
      simp [classicalGradient]
    refine ⟨fun _ => 1, ?_, fun _ => ⟨zero_le_one, le_rfl⟩, ?_, fun x _ => hD x, ?_, ?_, fun _ _ => rfl⟩
    · exact (EucLip.const (d := d) 1).mono hInv
    · intro x
      rw [hD, (vecEuclideanNorm_eq_zero_iff.mpr rfl)]
      exact hInv
    · rw [hB, closure_empty]
      exact fun _ h => h.elim
    · rw [hB, closure_empty]
      exact fun _ _ h => (h (disjoint_empty _)).elim
  have hGne : (closure B).Nonempty := by
    obtain ⟨x, hx⟩ := hc
    refine ⟨x, subset_closure (mem_iUnion₂.mpr ⟨x, hx, ?_⟩)⟩
    change vecEuclideanNorm (x - x) < ρ
    simpa only [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] using hρ
  let A := 3.6 * cRad d
  let L : Set (LBall d) :=
    (fun β : Label d => (⟨β, β.center, A * β.radius⟩ : LBall d)) '' H
  let F := ballsOfList L
  have hcr : (2 : ℝ) ≤ cRad d := by
    unfold cRad
    linarith only [show (0 : ℝ) ≤ 12 ^ d by positivity]
  have ha : 1 ≤ A := by dsimp only [A]; linarith only [hcr]
  have hAttach : 2 ≤ cAttach d := hcr.trans
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hAmax : A ≤ 2 * cRad d * cAttach d := by
    dsimp only [A]
    have h := mul_le_mul_of_nonneg_left hAttach (show 0 ≤ 2 * cRad d by positivity)
    linarith only [h, hcr]
  have hL : IsRescaledList H A L := by
    constructor
    · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ he
      change β = γ at he
      rw [he]
    · rintro _ ⟨β, hβ, rfl⟩
      have hb := (hH.1.1 β hβ).1.le
      exact ⟨hβ, le_mul_of_one_le_left hb ha, le_rfl, by
        dsimp
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact mul_nonneg (zero_le_one.trans ha) hb⟩
  have hF : F = (fun β : Label d => (β.center, 3.6 * (cRad d * β.radius))) '' H := by
    change (fun c : LBall d => (c.center, c.radius)) ''
      ((fun β : Label d => (⟨β, β.center, A * β.radius⟩ : LBall d)) '' H) = _
    rw [image_image]
    congr 1
    funext β
    simp [A, mul_assoc]
  have hFinite : IsLocallyFiniteBalls F := by
    intro W hW
    refine ((finite_labels_meeting_ten hH hW).image
      (fun β => (β.center, 3.6 * (cRad d * β.radius)))).subset ?_
    rintro a ⟨haF, x, hxB, hxW⟩
    rw [hF] at haF
    obtain ⟨β, hβ, rfl⟩ := haF
    refine ⟨β, ⟨hβ, x, ?_, hxW⟩, rfl⟩
    have hx : vecEuclideanNorm (x - β.center) ≤ 3.6 * (cRad d * β.radius) := hxB
    exact hx.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))
  have hmeet : meetingRadius F univ ≤ ENNReal.ofReal (ρ / 30) := by
    rw [meetingRadius, hF]
    exact iSup_le fun _ => iSup_le (by
      rintro ⟨β, hβ, rfl⟩
      exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (hrad β hβ))
  have hPaid (x y : Vec d) (hxy : 3 * ρ ≤ vecEuclideanNorm (x - y)) :
      0.76 * vecEuclideanNorm (x - y) ≤ quotientDistBalls F x y := by
    apply le_quotientDistBalls
    intro P hP
    apply (hBase S hm n H hH A ha hAmax L hL univ x y P hP (fun _ _ => mem_univ _)).1
    refine (mul_le_mul_right hmeet _).trans ?_
    rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hxy, hρ])
  have hopen : (⋃ a ∈ F, eBall a.1 a.2) = fillBalls H 3.6 := by
    rw [hF]
    ext x
    simp only [fillBalls, mem_iUnion, mem_image]
    constructor
    · rintro ⟨_, ⟨β, hβ, rfl⟩, hx⟩
      exact ⟨β, hβ, hx⟩
    · rintro ⟨β, hβ, hx⟩
      exact ⟨_, ⟨β, hβ, rfl⟩, hx⟩
  obtain ⟨ψ, _, hLip, hψ, hgrad, hgrad₀, hzero, hpiece, hone⟩ :=
    exists_exceptional_cutoff hFinite isClosed_closure hGne hρ hPaid
  rw [hopen] at hgrad₀ hpiece
  refine ⟨ψ, hLip, hψ, hgrad, hgrad₀, hzero,
    fun x hx h => hpiece x hx (not_disjoint_iff_nonempty_inter.mp h), ?_⟩
  intro x hx₄
  apply hone
  intro y hy
  obtain ⟨o, ho, hyo⟩ := lies_in_closed_cover_ball centers ρ hy
  have hxo : 4 * ρ ≤ vecEuclideanNorm (x - o) :=
    le_of_not_gt fun h => hx₄ (mem_iUnion₂.mpr ⟨o, ho, h⟩)
  have ht := vecEuclideanNorm_add_le (x - y) (y - o)
  rw [sub_add_sub_cancel] at ht
  linarith only [hxo, ht, hyo]

end IsotropicDrift.Foundations.DirichletCore
