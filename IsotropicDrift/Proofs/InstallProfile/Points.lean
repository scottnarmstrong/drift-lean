/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Proofs.InstallProfile.Profile
import IsotropicDrift.Proofs.InstallProfile.Tools
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The points of `B_{4ℓ}(z)` and the quotient ramp

The geometry of Section 13: `B_{4ℓ}(z)` lies in the core exterior of the repair
ball and off the balls of the candidates, the profile and the solution are controlled there
by their values at `z`, and the ramp of the quotient distance has a vanishing gradient on the
old balls.
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- **The points of `B_{4ℓ}(z)`** (Section 13). The ball lies in the core
exterior; there `|u - 1| ≤ |C_u| 2^{d-2} 𝒫_γ(z)` and `|u| ≤ H_0^{N}`. -/
theorem installProfile_points (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hR : 0 < γ.radius) (hfin : γ.ancestry.Finite) (hcfin : (groupCores γ).Finite)
    (hcS : 2 ≤ c.p.K.cShell)
    (h4r : (4 : ℝ) ≤ c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α))
    (hαpos : ∀ α ∈ γ.ancestry, 0 < α.radius)
    (hcos : ∀ co ∈ groupCores γ, ∃ α ∈ γ.ancestry, 0 ≤ co.radius ∧
      closedEBall co.center co.radius ⊆ closedEBall α.center α.radius ∧
      eBall co.center (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius) ⊆
        closedEBall α.center α.radius)
    {z : Vec d} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hdist : ∀ α ∈ γ.ancestry,
      16 * ℓ ≤ vecEuclideanNorm (z - α.center) - 1.05 * α.radius)
    (hball : eBall z (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius))
    {u : Vec d → ℝ} {Cu : ℝ} (hupos : ∀ x ∈ repairBall γ, 0 < u x)
    (huH : ∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ,
        closedEBall co.center (3.5 * co.radius),
      u x ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard)
    (huosc : ∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
      |u x - 1| ≤ Cu * c.profile n γ x) :
    eBall z (4 * ℓ) ⊆ repairBall γ ∧ eBall z (4 * ℓ) ⊆ coreExterior γ ∧
      0 ≤ c.profile n γ z ∧
      (∀ x ∈ eBall z (4 * ℓ), |u x - 1| ≤ |Cu| * 2 ^ (d - 2) * c.profile n γ z) ∧
      ∀ x ∈ eBall z (4 * ℓ), |u x| ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard := by
  let U := eBall z (4 * ℓ)
  have h8 : 0 < 8 * ℓ := by positivity
  have hU8 : U ⊆ eBall z (8 * ℓ) := HarnackCore.eBall_mono_radius z (by linarith only [hℓ])
  have hUW : U ⊆ repairBall γ :=
    (hU8.trans hball).trans (HarnackCore.eBall_mono_radius γ.center
      (by linarith only [hR]))
  have htri (x y c' : Vec d) : vecEuclideanNorm (x - c') ≤
      vecEuclideanNorm (x - y) + vecEuclideanNorm (y - c') := by
    have h := vecEuclideanNorm_add_le (x - y) (y - c')
    rwa [sub_add_sub_cancel] at h
  have hfar (x : Vec d) (hx : x ∈ U) (α : CandBall d) (hα : α ∈ γ.ancestry) :
      1.05 * α.radius + 12 * ℓ ≤ vecEuclideanNorm (x - α.center) := by
    have h := htri z x α.center
    have hx' : vecEuclideanNorm (x - z) < 4 * ℓ := hx
    rw [vecEuclideanNorm_sub_comm] at hx'
    linarith only [h, hx', hdist α hα]
  have houtα (x : Vec d) (hx : x ∈ U) (α : CandBall d) (hα : α ∈ γ.ancestry) :
      x ∉ closedEBall α.center α.radius := by
    intro h
    change vecEuclideanNorm (x - α.center) ≤ α.radius at h
    have h' := hfar x hx α hα
    linarith only [h, h', hαpos α hα, hℓ]
  have hext : U ⊆ coreExterior γ := by
    intro x hx
    refine ⟨hUW hx, fun h => ?_⟩
    obtain ⟨co, hco, hxco⟩ := mem_iUnion₂.mp h
    obtain ⟨α, hα, _, hsub, _⟩ := hcos co hco
    exact houtα x hx α hα (hsub hxco)
  have hcor (co : CoreBall d) (hco : co ∈ groupCores γ) : 0 ≤ co.radius := by
    obtain ⟨_, _, h, _⟩ := hcos co hco
    exact h
  -- the profile near `z`
  have hPz : 0 ≤ c.profile n γ z :=
    installProfile_profile_nonneg c n hcfin hfin
      (show 0 ≤ c.p.K.cShell by linarith only [hcS]) hcor
      (fun α hα => (hαpos α hα).le) z
  have hcenter (co : CoreBall d) (hco : co ∈ groupCores γ) :
      16 * ℓ ≤ vecEuclideanNorm (z - co.center) := by
    obtain ⟨α, hα, hρ, hsub, _⟩ := hcos co hco
    have hmem : co.center ∈ closedEBall co.center co.radius := by
      change vecEuclideanNorm (co.center - co.center) ≤ co.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hρ
    have h1 : vecEuclideanNorm (co.center - α.center) ≤ α.radius := hsub hmem
    have h2 := htri z co.center α.center
    linarith only [h1, h2, hdist α hα, (hαpos α hα)]
  have hcomp (x : Vec d) (hx : x ∈ U) :
      c.profile n γ x ≤ 2 ^ (d - 2) * c.profile n γ z := by
    have hx' : vecEuclideanNorm (x - z) < 4 * ℓ := hx
    have hhalf (c' : Vec d) (h : 16 * ℓ ≤ vecEuclideanNorm (z - c')) :
        0 < vecEuclideanNorm (z - c') ∧
          vecEuclideanNorm (z - c') ≤ 2 * vecEuclideanNorm (x - c') := by
      have h1 := htri z x c'
      rw [vecEuclideanNorm_sub_comm z x] at h1
      exact ⟨by linarith only [h, hℓ], by linarith only [h, h1, hx', hℓ]⟩
    refine installProfile_profile_compare c n hcfin hfin
      (show 0 ≤ c.p.K.cShell by linarith only [hcS]) hcor
      (fun α hα => (hαpos α hα).le) one_le_two
      (fun co hco => hhalf _ (hcenter co hco)) (fun α hα => hhalf _ ?_)
    linarith only [hdist α hα, (hαpos α hα)]
  have hosc (x : Vec d) (hx : x ∈ U) :
      |u x - 1| ≤ |Cu| * 2 ^ (d - 2) * c.profile n γ z := by
    have hxo : x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius) := by
      refine ⟨hUW hx, fun h => ?_⟩
      obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.mp h
      change vecEuclideanNorm (x - α.center) < 1.01 * α.radius at hxα
      have h' := hfar x hx α hα
      linarith only [hxα, h', hαpos α hα, hℓ]
    have hPx : 0 ≤ c.profile n γ x :=
      installProfile_profile_nonneg c n hcfin hfin
        (show 0 ≤ c.p.K.cShell by linarith only [hcS]) hcor
        (fun α hα => (hαpos α hα).le) x
    refine (huosc x hxo).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hPx).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcomp x hx) (abs_nonneg _)
  have habsu (x : Vec d) (hx : x ∈ U) :
      |u x| ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard := by
    have hxo : x ∈ repairBall γ \
        ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius) := by
      refine ⟨hUW hx, fun h => ?_⟩
      obtain ⟨co, hco, hxco⟩ := mem_iUnion₂.mp h
      change vecEuclideanNorm (x - co.center) ≤ 3.5 * co.radius at hxco
      obtain ⟨α, hα, hρ, hsub, hbig⟩ := hcos co hco
      apply houtα x hx α hα
      by_cases h0 : vecEuclideanNorm (x - co.center) ≤ co.radius
      · exact hsub h0
      · apply hbig
        change vecEuclideanNorm (x - co.center) <
          c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius
        have hρ' : 0 < co.radius := by
          rcases hρ.lt_or_eq with h | h
          · exact h
          · rw [← h, mul_zero] at hxco
            rw [← h] at h0
            exact absurd hxco h0
        exact hxco.trans_lt (mul_lt_mul_of_pos_right
          (lt_of_lt_of_le (by norm_num : (3.5 : ℝ) < 4) h4r) hρ')
    rw [abs_of_pos (hupos x (hUW hx))]
    exact huH x hxo
  exact ⟨hUW, hext, hPz, hosc, habsu⟩

/-- **The quotient ramp** of Section 13: `ξ = 1` on `B_{2ℓ}(z)`, supported in
`B_{4ℓ}(z)`, with `∇ξ = 0` a.e. on the balls `B_{2.10 r̃_β}(x_β)`, `β ∈ ℋ_n`. The hypothesis
`hramp` is the conductor ramp at radius `2ℓ`. -/
theorem installProfile_ramp (c : RepairCtx d) (n : ℕ)
    (hpos : ∀ β ∈ (c.st n).labels, 0 < β.radius) {α₀ : CandBall d} (hα₀ : 0 < α₀.radius)
    (h20000 : (20000 : ℝ) ≤ c.p.S.r n ^ (0.05 * c.p.K.tau c.p.α))
    (hold : ∀ β ∈ (c.st n).labels,
      cRad d * β.radius ≤ c.p.S.r n ^ (-(0.25 * c.p.K.tau c.p.α)) * α₀.radius)
    {z : Vec d} {ℓ : ℝ}
    (hℓmin : c.p.S.r n ^ (-(0.2 * c.p.K.tau c.p.α)) * α₀.radius ≤ ℓ)
    (hr : 0 < c.p.S.r n)
    (hramp : (∀ β ∈ (c.st n).labels, (closedEBall β.center (2.10 * β.radius) ∩
        (eBall z (1.14 * (2 * ℓ)) \ closedEBall z (2 * ℓ))).Nonempty →
        2.10 * β.radius ≤ 0.0001 * (2 * ℓ)) →
      ∃ ξ : Vec d → ℝ,
        EucLip (((1.12 - 1.03) * (2 * ℓ))⁻¹) ξ ∧
        tsupport ξ ⊆ eBall z (1.14 * (2 * ℓ)) ∧
        (∀ x ∈ closedEBall z (2 * ℓ), ξ x = 1) ∧
        (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ ((1.12 - 1.03) * (2 * ℓ))⁻¹) ∧
        ∀ β ∈ (c.st n).labels, ∀ x ∈ eBall β.center (2.10 * β.radius),
          classicalGradient ξ x = 0) :
    ∃ ξ : Vec d → ℝ, EucLip ((0.18 * ℓ)⁻¹) ξ ∧ (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) ∧
      tsupport ξ ⊆ eBall z (4 * ℓ) ∧ (∀ x ∈ eBall z (2 * ℓ), ξ x = 1) ∧
      (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ (0.18 * ℓ)⁻¹) ∧
      ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∈ (⋃ β ∈ (c.st n).labels, eBall β.center (2.10 * β.radius)) →
          classicalGradient ξ x = 0 := by
  let r := c.p.S.r n
  let τ := c.p.K.tau c.p.α
  have hℓ : 0 < ℓ := (mul_pos (Real.rpow_pos_of_pos hr _) hα₀).trans_le hℓmin
  have hsmall : ∀ β ∈ (c.st n).labels, (closedEBall β.center (2.10 * β.radius) ∩
      (eBall z (1.14 * (2 * ℓ)) \ closedEBall z (2 * ℓ))).Nonempty →
      2.10 * β.radius ≤ 0.0001 * (2 * ℓ) := by
    intro β hβ _
    have hβpos : 0 < β.radius := hpos β hβ
    have h1 := hold β hβ
    have hC1 : 1 ≤ cRad d := by
      unfold cRad
      have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [hp]
    have h2 : β.radius ≤ r ^ (-(0.25 * τ)) * α₀.radius :=
      (le_mul_of_one_le_left hβpos.le hC1).trans h1
    have h3 : r ^ (-(0.25 * τ)) * α₀.radius =
        r ^ (-(0.05 * τ)) * (r ^ (-(0.2 * τ)) * α₀.radius) := by
      rw [← mul_assoc, ← Real.rpow_add hr]
      congr 2
      ring
    have h5 : r ^ (-(0.05 * τ)) ≤ 1 / 20000 := by
      rw [Real.rpow_neg hr.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h20000
    have h6 : β.radius ≤ 1 / 20000 * ℓ := by
      refine h2.trans (h3.le.trans ?_)
      exact mul_le_mul h5 hℓmin (mul_nonneg (Real.rpow_nonneg hr.le _) hα₀.le)
        (by norm_num)
    linarith only [h6, hℓ]
  obtain ⟨ξ₀, hξlip, hξs, hξ1, _, hξ0⟩ := hramp hsmall
  have hLip : (((1.12 - 1.03) * (2 * ℓ))⁻¹ : ℝ) = (0.18 * ℓ)⁻¹ := by
    congr 1
    ring
  rw [hLip] at hξlip
  obtain ⟨ξ, hlip, hrange, hsupp, hone, hgradb, hgrad0⟩ :=
    installProfile_clamp hξlip (inv_nonneg.mpr (by positivity))
  have h4 : eBall z (1.14 * (2 * ℓ)) ⊆ eBall z (4 * ℓ) :=
    HarnackCore.eBall_mono_radius z (by linarith only [hℓ])
  refine ⟨ξ, hlip, hrange, (hsupp.trans hξs).trans h4, fun x hx => ?_, hgradb, ?_⟩
  · exact hone x (hξ1 x (show vecEuclideanNorm (x - z) ≤ 2 * ℓ from
      (show vecEuclideanNorm (x - z) < 2 * ℓ from hx).le))
  · filter_upwards [hgrad0] with x hx hxS
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hxS
    exact hx (hξ0 β hβ x hxβ)

end IsotropicDrift.Construction

end
