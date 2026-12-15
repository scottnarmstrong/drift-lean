/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.AnnularCovariance
public import IsotropicDrift.Proofs.Fill.HierarchyL2
public import IsotropicDrift.Proofs.Fill.ScalarCovariance
import IsotropicDrift.Proofs.Fill.AnnularLocality
import IsotropicDrift.Proofs.Fill.FieldStep
import IsotropicDrift.Proofs.Fill.HierarchySupport

/-!
# Covariance of the forward field composition

On square-integrable inputs, annular covariance and linearity of the
spatial action commute with the finite generation sums.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ}

/-- The square-integrable forward fill commutes with signed permutations
and integer translations, on the same representatives as the scalar
gradient identity. -/
theorem hierarchyFillL2_act (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (U : Set (Vec d)), fillBalls (↑I) 9 ⊆ U →
      ∀ (O : Mat d) (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ),
        let e := fillAction hO z
        let J := I.map (fillLabelEmbedding hO z)
        let L := fun K : Finset (Label d) => hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) K
          (by norm_num) (by norm_num) 7.8 8 n (fun _ => none)
        ∀ Y : Vec d → Vec d, VecMemLp 2 U Y →
          L J (actVec O z Y) =ᵐ[volumeOn (e '' U)] actVec O z (L I Y) := by
  obtain ⟨_, _, hMem⟩ := hierarchyFillL2_through_norm hd (p₁ := 7) (p₂ := 7.8) (p₃ := 8) (p₄ := 9)
    (Q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
  apply forFillScales_fillSeparation (forFillScales_and (hierarchyFillCutoff_bounds hd) hMem)
  intro _ _ _ _ ⟨hcut, hm⟩ n H I hH hI U hballs O hO z e J L Y hY
  let F := fun K : Finset (Label d) => hierarchyFillL2Step (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) K
    (by norm_num) (by norm_num) 7.8 8 (fun _ => none)
  let ξ := fun K : Finset (Label d) => hierarchyFillCutoff (↑K : Set (Label d)) 7 7.8 8 9
  let r := fun β : Label d => cRad d * β.radius
  let B := fun β : Label d => roundAnnulus β.center (r β * 7) (r β * 9)
  let A := fun β : Label d => roundAnnulus (e β.center) (r β * 7) (r β * 9)
  have hJ : (↑J : Set (Label d)) = Label.act O z '' (↑I : Set (Label d)) := by
    rw [Finset.coe_map]
    rfl
  have hr (β : Label d) (hβ : β ∈ I) : 0 < r β :=
    mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hβ)).1
  have hξ (β : Label d) : ξ J (Label.act O z β) = actScalar O z (ξ I β) := by
    funext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change hierarchyFillCutoff (↑J : Set (Label d)) 7 7.8 8 9 (Label.act O z β) (e x) = _
    rw [hJ, fillAction_actScalar]
    exact hierarchyFillCutoff_act hO z (↑I) 7 7.8 8 9 β x
  have hB (β : Label d) (hβ : β ∈ I) : B β ⊆ U := by
    intro x hx
    apply hballs
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (x - β.center) < 9 * r β
    rw [mul_comm]
    exact hx.2
  have hOff (β : Label d) (hβ : β ∈ I) : ∀ x ∉ B β, classicalGradient (ξ I β) x = 0 := by
    have he : B β = eAnnulus β.center (7 * r β) (9 * r β) := by
      change roundAnnulus β.center (r β * 7) (r β * 9) = _
      rw [mul_comm (r β) 7, mul_comm (r β) 9]
      rfl
    rw [he]
    obtain ⟨_, hR, hOne, _, hZero, _, _⟩ := hcut n H (↑I) hH hI I.finite_toSet
      7 7.8 8 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) β hβ
    exact fillCutoff_gradient_eq_zero_off_annulus (hr β hβ).le (by norm_num) hR hOne hZero
  have hLocal (β : Label d) (hβ : β ∈ I) {V V' : Vec d → Vec d} (hV : VecMemLp 2 U V)
      (hV' : V' =ᵐ[volumeOn (e '' U)] actVec O z V) :
      F J (Label.act O z β) V' =ᵐ[volumeOn (e '' U)] actVec O z (F I β V) := by
    have h₀ := mul_pos (hr β hβ) (by norm_num : (0 : ℝ) < 7)
    have h₁ := mul_lt_mul_of_pos_left (by norm_num : (7 : ℝ) < 9) (hr β hβ)
    have he : F I β = annularFillL2Step (by omega : 2 ≤ d) β.center h₀ h₁ (ξ I β) none := by
      funext w
      change hierarchyFillL2Step _ I (by norm_num : (0 : ℝ) < 7)
        (by norm_num : (7 : ℝ) < 9) 7.8 8 (fun _ => none) β w = _
      rw [hierarchyFillL2Step, dite_eq_left (hr β hβ)]
    have he' : F J (Label.act O z β) = annularFillL2Step (by omega : 2 ≤ d) (e β.center) h₀ h₁
        (actScalar O z (ξ I β)) none := by
      have hh : 0 < cRad d * (Label.act O z β).radius := hr β hβ
      have hc : (Label.act O z β).center = e β.center := (fillAction_apply hO z β.center).symm
      funext w
      change hierarchyFillL2Step _ J (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) < 9)
        7.8 8 (fun _ => none) (Label.act O z β) w = _
      rw [hierarchyFillL2Step, dite_eq_left hh, hc]
      exact congrArg (fun χ => annularFillL2Step (by omega : 2 ≤ d) (e β.center) h₀ h₁ χ none w) (hξ β)
    have hA : e '' B β = A β := fillAction_roundAnnulus hO z β.center _ _
    have hAB : A β ⊆ e '' U := hA ▸ image_mono (hB β hβ)
    have hOff' (x : Vec d) (hx : x ∉ A β) : classicalGradient (actScalar O z (ξ I β)) x = 0 := by
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [fillAction_classicalGradient, hOff β hβ y (fun h => hx (hA ▸ mem_image_of_mem e h))]
      change Matrix.toLin' O 0 = 0
      exact map_zero _
    rw [he, he']
    exact (annularFillL2Step_ae_local (by omega : 2 ≤ d) (e β.center) h₀ h₁ hAB hOff' hV').trans
      (annularFillL2Step_act hO z (by omega : 2 ≤ d) β.center h₀ h₁ (hB β hβ) (ξ I β)
        (hOff β hβ) hV)
  have hall (j : ℕ) : fillThrough J (F J) j (actVec O z Y) =ᵐ[volumeOn (e '' U)]
      actVec O z (fillThrough I (F I) j Y) := by
    induction j with
    | zero => exact EventuallyEq.rfl
    | succ j ih =>
      let u := fillThrough I (F I) j Y
      let v := fillThrough J (F J) j (actVec O z Y)
      have hi : v =ᵐ[volumeOn (e '' U)] actVec O z u := ih
      have hu : VecMemLp 2 U u := (hm n H I hH hI U hballs (fun _ => none)
        (fun _ _ _ h => by cases h) j Y hY).1
      let D := I.filter fun β => β.generation = j
      have hStep : ∀ᵐ x ∂volumeOn (e '' U), ∀ β ∈ D,
          F J (Label.act O z β) v x = actVec O z (F I β u) x :=
        D.eventually_all.mpr fun β hβ => hLocal β (Finset.mem_filter.mp hβ).1 hu hi
      apply (fillAction_ae_iff hO z U
        (fun x => fillThrough J (F J) (j + 1) (actVec O z Y) x =
          actVec O z (fillThrough I (F I) (j + 1) Y) x)).mpr
      filter_upwards [(fillAction_ae_iff hO z U _).mp hi, (fillAction_ae_iff hO z U _).mp hStep] with x hx hS
      change fillGeneration J (F J) j v (e x) = actVec O z (fillGeneration I (F I) j u) (e x)
      rw [fillAction_actVec, fillGeneration, fillGeneration, fillLabelEmbedding_filter hO z,
        Finset.sum_map, hx, fillAction_actVec]
      let T := Matrix.toLin' O
      change T (u x) + ∑ β ∈ D, (F J (Label.act O z β) v (e x) - T (u x)) =
        T (u x + ∑ β ∈ D, (F I β u x - u x))
      rw [map_add, map_sum]
      apply congrArg (T (u x) + ·)
      apply Finset.sum_congr rfl
      intro β hβ
      rw [hS β hβ, fillAction_actVec, map_sub]
      rfl
  exact hall (n + 1)

end IsotropicDrift.Construction

end
