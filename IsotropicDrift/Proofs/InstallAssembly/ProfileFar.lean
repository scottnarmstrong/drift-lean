/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.InstallProfile.Profile
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# The profile `𝒫_γ` away from the enclosing ball

At a point with `|x - x_γ| ≥ 1.26 R_rep`, every center `c` of `𝒫_γ` (the cores `y_i` and the
candidates `x_α`) lies in `B̄_R(x_γ)`, so `|x - c| ≥ .26 R`, and the profile is at most
`H₀^N N (ρ_core/(.26 R))^{d-2} + r^{-2.05τ} A (ρ̂/(.26 R))^{d-2}`
(Section 13, proof of `(iii)`).
-/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The profile at a point at distance at least `1.26 R` from the center of the group. -/
theorem instAsm_profile_far (c : RepairCtx d) (n : ℕ) (hd : 3 ≤ d) {γ : GroupBall d}
    (hco : (groupCores γ).Finite) (hα : γ.ancestry.Finite) (hH : 0 ≤ c.p.K.cShell)
    (hR : 0 < γ.radius) {x : Vec d} (hx : 1.26 * γ.radius ≤ vecEuclideanNorm (x - γ.center))
    (ρc ρa : ℝ)
    (hcore : ∀ co ∈ groupCores γ,
      0 ≤ co.radius ∧ co.radius ≤ ρc ∧ vecEuclideanNorm (co.center - γ.center) ≤ γ.radius)
    (hcand : ∀ α ∈ γ.ancestry, 0 ≤ α.radius ∧ 4 * (cRad d * α.radius) ≤ ρa ∧
      vecEuclideanNorm (α.center - γ.center) ≤ γ.radius)
    (hsc : ρc ≤ 0.26 * γ.radius) (hsa : ρa ≤ 0.26 * γ.radius) :
    c.profile n γ x ≤
      (2 * c.p.K.cShell) ^ (groupCores γ).ncard * ((groupCores γ).ncard * (ρc / (0.26 * γ.radius))) +
        c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) *
          (γ.ancestry.ncard * (ρa / (0.26 * γ.radius))) := by
  rw [installProfile_profile_eq c n hco hα]
  have hd2 : d - 2 ≠ 0 := by omega
  have hpos : 0 < 0.26 * γ.radius := by positivity
  have hdist (y : Vec d) (hy : vecEuclideanNorm (y - γ.center) ≤ γ.radius) :
      0.26 * γ.radius ≤ vecEuclideanNorm (x - y) := by
    have h := vecEuclideanNorm_add_le (x - y) (y - γ.center)
    rw [sub_add_sub_cancel] at h
    linarith only [h, hx, hy]
  have hr0 : 0 ≤ c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) :=
    Real.rpow_nonneg (hierarchy_radius_pos c.p.S n).le _
  have hH0 : 0 ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard :=
    pow_nonneg (mul_nonneg zero_le_two hH) _
  gcongr
  · -- cores
    have hterm : ∀ co ∈ hco.toFinset,
        (co.radius / vecEuclideanNorm (x - co.center)) ^ (d - 2) ≤ ρc / (0.26 * γ.radius) := by
      intro co hco'
      obtain ⟨h0, h1, h2⟩ := hcore co (hco.mem_toFinset.mp hco')
      have hq : co.radius / vecEuclideanNorm (x - co.center) ≤ ρc / (0.26 * γ.radius) :=
        div_le_div₀ (h0.trans h1) h1 hpos (hdist co.center h2)
      have hs1 : ρc / (0.26 * γ.radius) ≤ 1 := (div_le_one hpos).mpr hsc
      calc (co.radius / vecEuclideanNorm (x - co.center)) ^ (d - 2)
          ≤ (ρc / (0.26 * γ.radius)) ^ (d - 2) :=
            pow_le_pow_left₀ (div_nonneg h0 (vecEuclideanNorm_nonneg _)) hq _
        _ ≤ ρc / (0.26 * γ.radius) :=
            pow_le_of_le_one (div_nonneg (h0.trans h1) hpos.le) hs1 hd2
    have := Finset.sum_le_card_nsmul hco.toFinset _ _ hterm
    rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hco] at this
    exact this
  · -- candidates
    have hterm : ∀ α ∈ hα.toFinset,
        (min 1 (4 * (cRad d * α.radius) / vecEuclideanNorm (x - α.center))) ^ (d - 2) ≤
          ρa / (0.26 * γ.radius) := by
      intro α hα'
      obtain ⟨h0, h1, h2⟩ := hcand α (hα.mem_toFinset.mp hα')
      have hcr : 0 ≤ 4 * (cRad d * α.radius) := by
        have hc : 0 ≤ cRad d := by unfold cRad; positivity
        positivity
      have hq : 4 * (cRad d * α.radius) / vecEuclideanNorm (x - α.center) ≤
          ρa / (0.26 * γ.radius) :=
        div_le_div₀ (hcr.trans h1) h1 hpos (hdist α.center h2)
      have hs1 : ρa / (0.26 * γ.radius) ≤ 1 := (div_le_one hpos).mpr hsa
      have hm : min 1 (4 * (cRad d * α.radius) / vecEuclideanNorm (x - α.center)) ≤
          ρa / (0.26 * γ.radius) := (min_le_right _ _).trans hq
      have hm0 : 0 ≤ min 1 (4 * (cRad d * α.radius) / vecEuclideanNorm (x - α.center)) :=
        le_min zero_le_one (div_nonneg hcr (vecEuclideanNorm_nonneg _))
      calc _ ≤ (ρa / (0.26 * γ.radius)) ^ (d - 2) := pow_le_pow_left₀ hm0 hm _
        _ ≤ ρa / (0.26 * γ.radius) :=
            pow_le_of_le_one (hm0.trans hm) hs1 hd2
    have := Finset.sum_le_card_nsmul hα.toFinset _ _ hterm
    rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hα] at this
    exact this

end IsotropicDrift.Construction

end
