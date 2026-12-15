/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.TruncatedNewton
public import PDEFoundation.Analysis.Newtonian.Defs
import PDEFoundation.Analysis.Newtonian.Potential.KernelBounds
import PDEFoundation.PDE.DGNM.Bridge

/-! # Smooth truncated Newton potentials and their weak equation

Section 8 of an earlier version. For smooth compactly supported
data, the truncated Newton gradient convolution is EllipticRegularityLean's Newton operator
applied to a single coordinate of the mollified datum minus the datum.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.CZ

open PDE NewtonGreen

noncomputable section

variable {d : ℕ}

local notation "L" => ContinuousLinearMap.mul ℝ ℝ
local notation:67 f " ⋆₀ " g:66 => MeasureTheory.convolution f g L volume

private theorem convolution_assoc_compact_right {a b c : Vec d → ℝ}
    (ha : LocallyIntegrable a volume) (hb : Continuous b) (hbc : HasCompactSupport b)
    (hc : Continuous c) (hcc : HasCompactSupport c) :
    (a ⋆₀ b) ⋆₀ c = a ⋆₀ (b ⋆₀ c) := by
  have hab := hbc.convolutionExists_right L ha hb
  have hbc' := hcc.norm.convolutionExists_right L (hb.norm.locallyIntegrable (μ := volume)) hc.norm
  have hNormC := hcc.norm.continuous_convolution_right L (hb.norm.locallyIntegrable (μ := volume)) hc.norm
  have hNormS := hbc.norm.convolution L hcc.norm (μ := volume)
  have haNorm : LocallyIntegrable (fun x => ‖a x‖) volume :=
    ha.mono ha.aestronglyMeasurable.norm (Eventually.of_forall fun x => by rw [norm_norm])
  funext x
  exact convolution_assoc L L L L (by intro u v w; exact mul_assoc u v w)
    ha.aestronglyMeasurable hb.aestronglyMeasurable hc.aestronglyMeasurable
    (Eventually.of_forall hab) (Eventually.of_forall hbc')
    (hNormS.convolutionExists_right L haNorm hNormC x)

private theorem convolution_sub_smooth_left {a b c : Vec d → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (hc : Continuous c) (hcc : HasCompactSupport c) :
    (a - b) ⋆₀ c = (a ⋆₀ c) - (b ⋆₀ c) := by
  funext x
  simp only [convolution_mul, Pi.sub_apply, sub_mul]
  exact integral_sub (hcc.convolutionExists_right L ha hc x)
    (hcc.convolutionExists_right L hb hc x)

private theorem convolution_sub_smooth_right {a b c : Vec d → ℝ}
    (ha : LocallyIntegrable a volume) (hb : Continuous b) (hbc : HasCompactSupport b)
    (hc : Continuous c) (hcc : HasCompactSupport c) :
    a ⋆₀ (b - c) = (a ⋆₀ b) - (a ⋆₀ c) := by
  funext x
  simp only [convolution_mul, Pi.sub_apply, mul_sub]
  exact integral_sub (hbc.convolutionExists_right L ha hb x)
    (hcc.convolutionExists_right L ha hc x)

private theorem kernel_eq_ae (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S) (i : Fin d) :
    let N := fun x : Vec d => newtonKernel x i
    euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) =ᵐ[volume]
      (N ⋆₀ radialMollifier S) - N := by
  let : NeZero d := ⟨by omega⟩
  have hzero : ∀ᵐ x : Vec d ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using (measure_singleton (0 : Vec d) (μ := volume))
  filter_upwards [hzero] with x hx
  change euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) x =
    ((fun y : Vec d => newtonKernel y i) ⋆₀ radialMollifier S) x - newtonKernel x i
  rw [euclideanCoordDeriv_truncatedFundamental hd (contDiff_radialMollifier d S)
      (hasCompactSupport_radialMollifier d hS) i hx, convolution_mul_swap]
  ring

/-- Identify the truncated coordinate convolution with EllipticRegularityLean's Newton potential
for the divergence of the mollified scalar minus the scalar, in direction i. -/
theorem truncated_newton_convolution_eq_newtonPotential (hd : 3 ≤ d)
    {S : ℝ} (hS : 0 < S) (i : Fin d) {F : Vec d → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    let φ := radialMollifier S
    let K := euclideanCoordDeriv i (truncatedFundamental φ)
    (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) =
      newtonPotential (fun x => ((φ ⋆₀ F) x - F x) • basisVec i) := by
  let φ := radialMollifier (d := d) S
  let N := fun x : Vec d => newtonKernel x i
  let K := euclideanCoordDeriv i (truncatedFundamental φ)
  let G := (φ ⋆₀ F) - F
  have hN : LocallyIntegrable N volume := locallyIntegrable_newtonKernel_apply
    (by omega : 0 < d) i
  have hφ := (contDiff_radialMollifier d S).continuous
  have hφc := hasCompactSupport_radialMollifier d hS
  have hG : Continuous (φ ⋆₀ F) :=
    hFc.continuous_convolution_right L hφ.locallyIntegrable hF.continuous
  have hEq : K ⋆₀ F = N ⋆₀ G := by
    calc
      _ = ((N ⋆₀ φ) - N) ⋆₀ F := convolution_congr L (kernel_eq_ae hd hS i) (EventuallyEq.rfl)
      _ = ((N ⋆₀ φ) ⋆₀ F) - N ⋆₀ F :=
        convolution_sub_smooth_left (hφc.continuous_convolution_right L hN hφ).locallyIntegrable
          hN hF.continuous hFc
      _ = (N ⋆₀ (φ ⋆₀ F)) - N ⋆₀ F := by rw [convolution_assoc_compact_right hN hφ hφc hF.continuous hFc]
      _ = _ := (convolution_sub_smooth_right hN hG (hφc.convolution L hFc)
        hF.continuous hFc).symm
  change (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) =
    newtonPotential (fun x => G x • basisVec i)
  have hl : (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) = K ⋆₀ F := by
    funext x
    rw [convolution_lsmul, convolution_mul]
    rfl
  rw [hl, hEq]
  funext x
  rw [convolution_mul_swap, newtonPotential]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change N (x - y) * G y = vecDot (newtonKernel (x - y)) (G y • basisVec i)
    rw [DGNM.vecDot_smul_right, vecDot_basisVec_right, mul_comm]

/-- The truncated coordinate-convolution of smooth compactly supported data
is again smooth and compactly supported. -/
theorem smooth_compact_truncated_newton_convolution (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    (i : Fin d) {F : Vec d → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
    let H := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
    ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H := by
  let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
  let Kc : HasCompactSupport K := HasCompactSupport.intro (isCompact_euclideanClosedBall 0 hS.le)
    (fun _ hy => truncated_newton_gradient_eq_zero_off_ball hd hS i hy)
  exact ⟨hFc.contDiff_convolution_right _ (integrable_truncated_newton_gradient hd hS i).locallyIntegrable hF,
    Kc.convolution _ hFc⟩

end

end IsotropicDrift.Foundations.CZ
