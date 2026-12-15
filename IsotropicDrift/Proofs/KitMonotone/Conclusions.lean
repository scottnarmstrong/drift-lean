/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.ClassicalLaplacian
public import IsotropicDrift.Proofs.KitMonotone.Order

/-!
# Monotonicity of p.clearing(ii), p.harmonic and t.gradient in the constants

The three statements of Section 8 that choose constants without choosing an operator.
`PoincareSpec κ`, `HarmonicSpec κ` and `GradientSpec κ` are the properties of `κ` asserted by the
statements `p_clearing_poincare`, `p_harmonic` and `t_gradient`: each statement reads
`∃ κ : KitConstants d, …Spec κ`. Each property passes from `κ` to every `κ'` above `κ`, also in the
numerical order: `κ` enters only through the standing assumptions and on the large side of upper
bounds.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The property of `κ` asserted by Proposition `p.clearing`(ii) (Section 8): the Poincaré
inequality off a fixed obstacle, for every ball, with the dilation `C_0 B`. -/
@[expose] def PoincareSpec (κ : KitConstants d) : Prop :=
  ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
      IsFixedObstacleBalls p n Bs → ∀ (x₀ : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ u : PDE.W1pFunction (eBall x₀ (cZero d * R) \ obstacleSet Bs) (3 / 2),
        ⨅ c : ℝ, eLpNorm (fun x => u x - c) (3 / 2)
            (volume.restrict (eBall x₀ R \ obstacleSet Bs)) ≤
          ENNReal.ofReal (κ.C * R) *
            vecLpNorm (3 / 2) (eBall x₀ (cZero d * R) \ obstacleSet Bs) u.grad

/-- The property of `κ` asserted by Proposition `p.harmonic` (Section 8): harmonic
approximation off a fixed obstacle. -/
@[expose] def HarmonicSpec (κ : KitConstants d) : Prop :=
  ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
      IsFixedObstacleBalls p n Bs → ∀ (x : PDE.Vec d) (s kap ωfrac : ℝ) (a : PDE.Vec d → PDE.Mat d),
        0 < s → 0 < kap → kap ≤ 2 * p.K.cEff → 0 ≤ ωfrac → ωfrac ≤ 1 →
        NearIdentityOff p (eBall x (4 * s)) (obstacleSet Bs) a →
        (∀ᵐ y ∂volume.restrict (eBall x (4 * s) \ obstacleSet Bs), OpNormLe (a y - 1) kap) →
        (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall x (2 * s)).Nonempty →
          β.radius ≤ etaExt d * s) →
        volume (eBall x (1.6 * s) ∩ ⋃ β ∈ labelsMeeting (eBall x (2 * s)) Bs,
            eBall β.center (1.5 * β.radius)) ≤ ENNReal.ofReal ωfrac * volume (eBall x (1.6 * s)) →
        ∀ h : PDE.H1Function (eBall x (4 * s)),
          (∀ ψ : PDE.H10Function (eBall x (4 * s)),
            ∫ y in eBall x (4 * s), PDE.vecDot (PDE.matVecMul (a y) (h.grad y)) (ψ.grad y) = 0) →
        ∃ (g : PDE.Vec d → ℝ) (Dg : PDE.Vec d → PDE.Vec d),
          let W := eBall x (1.55 * s)
          let N := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator (obstacleSet Bs)ᶜ h.grad)).toReal
          ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
          (∀ y ∈ W, PDE.euclideanCoordLaplacian g y = 0) ∧
          (∀ y ∈ W, Dg y = fun i => PDE.euclideanCoordDeriv i g y) ∧
          AEStronglyMeasurable Dg (volume.restrict W) ∧ LocallyIntegrableOn Dg W volume ∧
          PDE.HasWeakGradientOn W g Dg ∧
          (∀ y ∈ eBall x (1.51 * s), PDE.vecEuclideanNorm (Dg y) ≤ κ.C * N) ∧
          (∀ y ∈ eBall x s,
            OpNormLe (fun i j => PDE.euclideanCoordSecondDeriv i j g y) (κ.C * s⁻¹ * N)) ∧
          Real.sqrt (⨍ y in eBall x (1.45 * s),
              ((obstacleSet Bs)ᶜ.indicator (fun y => PDE.vecNormSq (h.grad y - Dg y)) y +
                (obstacleSet Bs).indicator (fun y => PDE.vecDot (h.grad y)
                  (PDE.matVecMul (PDE.symmPart (a y)) (h.grad y))) y)) ≤
            κ.C * (kap + ωfrac ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N

/-- The property of `κ` asserted by Theorem `t.gradient` (Section 8), (i) and (ii): gradient
estimates off the holes. -/
@[expose] def GradientSpec (κ : KitConstants d) : Prop :=
  ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
      0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
        (u : PDE.H1Function (eBall y (2 * R))),
        (∀ ψ : PDE.H10Function (eBall y (2 * R)),
          ∫ x in eBall y (2 * R), PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x)
            = 0) →
        (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
          NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
          ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            VecMemLp q (eBall y (2 * R)) F →
            VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
            vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
              ENNReal.ofReal κ.C *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                  avgLpNorm q (eBall y (2 * R)) (sourceSize a F))) ∧
        (∀ (n : ℕ) (Us Vs : Set (Label d)), IsIncreasingPairBalls p n Us Vs →
          NearIdentityOff p (eBall y (2 * R)) (ballsSet Us) a →
          VecMemLp (2 * d : ℕ) (eBall y (2 * R)) F →
          VecMemLp (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ∧
          vecAvgLpNorm (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
              (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (ballsSet Us)ᶜ u.grad) +
                avgLpNorm (2 * d : ℕ) (eBall y (2 * R)) (sourceSize a F)))


/-- `PoincareSpec` is monotone in the numerical order. -/
theorem PoincareSpec.mono_num {κ κ' : KitConstants d} (hs : PoincareSpec κ) (h : κ.NumLE κ') :
    PoincareSpec κ' := by
  intro p hst n Bs hBs x₀ R hR u
  exact (hs p (hst.anti_num h) n Bs hBs x₀ R hR u).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h.C_le hR.le)) _)

/-- `PoincareSpec` is monotone in the constants. -/
theorem PoincareSpec.mono {κ κ' : KitConstants d} (hs : PoincareSpec κ) (h : κ ≤ κ') :
    PoincareSpec κ' :=
  hs.mono_num (KitConstants.numLE_of_le h)

/-- `HarmonicSpec` is monotone in the numerical order. -/
theorem HarmonicSpec.mono_num {κ κ' : KitConstants d} (hs : HarmonicSpec κ) (h : κ.NumLE κ') :
    HarmonicSpec κ' := by
  intro p hst n Bs hBs x s kap ωfrac a hs0 hkap hkapc hω hω1 hnear hop hsmall hvol u hu
  obtain ⟨g, Dg, hg, hlap, hDg, hmeas, hint, hweak, hsup, hhess, henergy⟩ :=
    hs p (hst.anti_num h) n Bs hBs x s kap ωfrac a hs0 hkap hkapc hω hω1 hnear hop hsmall hvol u hu
  refine ⟨g, Dg, hg, hlap, hDg, hmeas, hint, hweak, fun y hy => ?_, fun y hy ξ => ?_, ?_⟩
  · exact (hsup y hy).trans (mul_le_mul_of_nonneg_right h.C_le ENNReal.toReal_nonneg)
  · exact (hhess y hy ξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.C_le (inv_nonneg.2 hs0.le)) ENNReal.toReal_nonneg)
      (Real.sqrt_nonneg _))
  · exact henergy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.C_le (add_nonneg hkap.le (Real.rpow_nonneg hω _)))
      ENNReal.toReal_nonneg)

/-- `HarmonicSpec` is monotone in the constants. -/
theorem HarmonicSpec.mono {κ κ' : KitConstants d} (hs : HarmonicSpec κ) (h : κ ≤ κ') :
    HarmonicSpec κ' :=
  hs.mono_num (KitConstants.numLE_of_le h)

/-- `GradientSpec` is monotone in the numerical order. -/
theorem GradientSpec.mono_num {κ κ' : KitConstants d} (hs : GradientSpec κ) (h : κ.NumLE κ') :
    GradientSpec κ' := by
  intro p hst y R hR a F u hu
  obtain ⟨hfixed, hinc⟩ := hs p (hst.anti_num h) y R hR a F u hu
  refine ⟨fun n Bs₁ Bs₂ hpair hnear q hq hF => ?_, fun n Us Vs hpair hnear hF => ?_⟩
  · obtain ⟨hmem, hbound⟩ := hfixed n Bs₁ Bs₂ hpair hnear q hq hF
    exact ⟨hmem, hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h.C_le) _)⟩
  · obtain ⟨hmem, hbound⟩ := hinc n Us Vs hpair hnear hF
    exact ⟨hmem, hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right h.C_le (sq_nonneg _)))) _)⟩

/-- `GradientSpec` is monotone in the constants. -/
theorem GradientSpec.mono {κ κ' : KitConstants d} (hs : GradientSpec κ) (h : κ ≤ κ') :
    GradientSpec κ' :=
  hs.mono_num (KitConstants.numLE_of_le h)

end IsotropicDrift.Construction

end
