/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpace

/-!
# Exterior Sobolev bound for the unit-trace problem, with the constant before the extension

The global extension estimate at exponent two gives the unnormalized
Sobolev inequality of Section 13. The estimate can be used on an a.e.
representative of the closed obstacle.

Ported from the private lemmas of `IsotropicDrift.Proofs.Unit.ExteriorSobolev` (in this library): the
constant `Λ = A κ.C` there does not depend on the extension operator, but the library public
theorem fixes `ext` before `∃ Λ`. Here `Λ` comes first, as the prefix `ForConstructionsKC` needs.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The global exterior Sobolev bound (Section 13) from `p.extension`(i).
The constant depends only on the dimension and the chosen extension kit constants. -/
theorem unitB_sobolev_core (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ) (p : ConstructionParams d),
        κ.Standing p → ExtSpec κ p ext →
      ∀ n (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ O : Set (Vec d), O =ᵐ[volume] obstacleSet Bs →
      ∀ w : H1Function (univ : Set (Vec d)),
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Oᶜ)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Oᶜ)).toReal := by
  have hd₂ : (2 : ℝ) < d := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [h]
  obtain ⟨C, hC, hSob⟩ := sobolev_inequality_wholeSpace_and_zeroBoundary d (by omega)
  let A := C * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2))
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg hC.le (div_nonneg (by linarith only [hd₂]) (by linarith only [hd₂]))
  have hκ : 0 ≤ κ.C := zero_le_one.trans κ.one_le_C
  refine ⟨A * κ.C, mul_nonneg hA hκ, ?_⟩
  intro ext p hp hExt n Bs hBs O hO w
  let V := (obstacleSet Bs)ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hμ : volumeOn Oᶜ = volumeOn V :=
    Measure.restrict_congr_set (hO.mono fun _ hx => congrArg Not hx)
  rw [hμ]
  let u := w.toW1pFunction.restrict hV (subset_univ V)
  have hdata := hExt hp n Bs hBs
  have h2 : (2 : ℝ≥0∞) ∈ extExponents d := mem_insert 2 _
  obtain ⟨DT, hT, hDT, hgrad, hbound, _⟩ := hdata.2.2.2.2.2.1 2 h2 u
  let Tu : W1pFunction (univ : Set (Vec d)) 2 :=
    ⟨ext Bs u, DT, by simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using hT, hDT, hgrad⟩
  have hw : w.toFun =ᵐ[volumeOn V] Tu.toFun :=
    ae_restrict_of_forall_mem hV.measurableSet fun x hx => (hdata.1 u x hx).symm
  have hWh := (hSob 2 (by norm_num) hd₂).1
  have hWh₂ : eLpNorm Tu.toFun (sobolevTwoStar d) volume ≤
      ENNReal.ofReal A * vecLpNorm 2 univ DT := by
    rw [sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd]
    have htwo : ENNReal.ofReal 2 = 2 := by norm_num
    rw [htwo] at hWh
    simpa only [vecLpNorm, Measure.restrict_univ] using hWh Tu
  have hle : eLpNorm w.toFun (sobolevTwoStar d) (volumeOn V) ≤
      ENNReal.ofReal (A * κ.C) * vecLpNorm 2 V u.grad := calc
    _ = eLpNorm Tu.toFun (sobolevTwoStar d) (volumeOn V) := eLpNorm_congr_ae hw
    _ ≤ eLpNorm Tu.toFun (sobolevTwoStar d) volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ENNReal.ofReal A * vecLpNorm 2 univ DT := hWh₂
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal κ.C * vecLpNorm 2 V u.grad) := mul_le_mul_right hbound _
    _ = _ := by rw [← mul_assoc, ENNReal.ofReal_mul hA]
  have hfinite : vecLpNorm 2 V u.grad ≠ ⊤ :=
    (GradMemLpOn.memLp_vecEuclideanNorm u.gradMemLp).eLpNorm_ne_top
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hA hκ)] at hr

/-- The old obstacle gives the fixed obstacle accepted by the extension operator,
and their exteriors have the same restricted volume (Section 13). -/
theorem unitB_obstacle_data (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η lam : ℝ)
      (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      let p : ConstructionParams d := ⟨K, E, α, S, η, lam⟩
      IsFixedObstacleBalls p n (oldBalls p H) ∧ oldObstacle p H =ᵐ[volume] obstacleSet (oldBalls p H) := by
  apply (Vext_ae_eq_compl_oldObstacle hd).mono
  intro K α S hV E η lam n H hH
  let p : ConstructionParams d := ⟨K, E, α, S, η, lam⟩
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  refine ⟨⟨H, hH, 1, 2.50, nominalList H, hA, le_rfl, nominalList_isRescaledList hH.1,
    by norm_num, le_rfl, rfl⟩, ?_⟩
  have hclosure : obstacleSet (oldBalls p H) = closure (oldObstacleSet H) := by
    apply congrArg closure
    ext x
    change x ∈ (⋃ β ∈ LBall.toLabel '' obstacleBalls 2.50 (nominalList H), eBall β.center β.radius)
      ↔ x ∈ ⋃ B ∈ obstacleBalls 2.50 (nominalList H), B.ball
    simp only [mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
      exact ⟨B, hB, hx⟩
    · rintro ⟨B, hB, hx⟩
      exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hx⟩
  change oldObstacleSet H =ᵐ[volume] obstacleSet (oldBalls p H)
  rw [hclosure]
  filter_upwards [hV n H hH] with _ hx
  exact propext ⟨fun h => subset_closure h, fun h =>
    not_not.mp (fun hn => (Iff.of_eq hx).mpr hn h)⟩

/-- The old-obstacle estimate `e.rep.sob` at Section 13: the constant precedes the hierarchy scales and
the extension operator. -/
theorem unitB_exterior_sobolev (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H →
      ∀ ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ,
        ExtSpec κ ⟨K, E, α, S, η, lam⟩ ext →
      ∀ w : H1Function (univ : Set (Vec d)),
        let p : ConstructionParams d := ⟨K, E, α, S, η, lam⟩
        let O := oldObstacle p H
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Oᶜ)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Oᶜ)).toReal := by
  obtain ⟨Λ, hΛ, hSob⟩ := unitB_sobolev_core hd κ
  refine ⟨Λ, hΛ, ((harnack_kit_standing hd κ).and (unitB_obstacle_data hd)).mono ?_⟩
  intro K α S ⟨hstanding, hdata⟩ E η lam n H hH ext hExt w
  let p : ConstructionParams d := ⟨K, E, α, S, η, lam⟩
  exact hSob ext p (hstanding E η lam) hExt n (oldBalls p H)
    (hdata E η lam n H hH).1 (oldObstacle p H) (hdata E η lam n H hH).2 w

end IsotropicDrift.Construction

end
