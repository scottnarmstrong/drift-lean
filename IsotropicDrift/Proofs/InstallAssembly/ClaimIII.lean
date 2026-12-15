/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.InstallAssembly.Facts
import IsotropicDrift.Proofs.InstallAssembly.ProfileFar
import IsotropicDrift.Proofs.InstallAssembly.ArithIII
import IsotropicDrift.Proofs.InstallAssembly.RAll
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# `p.install`(iii)

Section 13, proof of `(iii)`: away from `B_{1.26 R}(x_γ)` the profile is at most
`C W₀ r^{-2.34τ}`; with `T (.21 R)⁻¹ ≤ C r^{.13τ}`, `|a'_t - Id| ≤ 1/4`, and the primitive bound
of `p.install`(ii), `T |Σ 𝐫_γ| ≤ r^{-2.19τ}` a.e.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The profile of an admitted group at a point of `|x - x_γ| ≥ 1.26 R` is at most
`5 W₀ r^{-2.3395τ}`. -/
theorem instAsm_profile_far_bound (hd : 3 ≤ d) (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hG : InstAsmGroup c.p n γ) (hcS : 2 ≤ c.p.K.cShell)
    (hr : 1 ≤ c.p.S.r n) (hτ : 0 < c.p.K.tau c.p.α) (h4 : (4 : ℝ) ≤ c.p.S.r n ^ (0.12 * c.p.K.tau c.p.α))
    (hT : c.p.S.r (n + 1) ≤ 3 * c.p.S.r n ^ (c.p.K.tau c.p.α / 2) * c.p.S.r n)
    (hcaps : (2 * c.p.K.cShell) ^ c.p.capW0 n ≤ c.p.S.r n ^ (0.0005 * c.p.K.tau c.p.α))
    {x : Vec d} (hx : 1.26 * γ.radius ≤ vecEuclideanNorm (x - γ.center)) :
    c.profile n γ x ≤ 5 * (c.p.capW0 n : ℝ) * c.p.S.r n ^ (-(2.3395 * c.p.K.tau c.p.α)) := by
  set r := c.p.S.r n with hrdef
  set τ := c.p.K.tau c.p.α with hτdef
  set T := c.p.S.r (n + 1) with hTdef
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hRlo : r ^ (1 + 0.37 * τ) ≤ γ.radius := hG.radius_lo
  have hR0 := hG.radius_pos
  have hpR : 0 < r ^ (1 + 0.37 * τ) := Real.rpow_pos_of_pos hr0 _
  have hH : 0 ≤ c.p.K.cShell := by linarith only [hcS]
  -- the radii
  set ρc : ℝ := r ^ (1 - 1.97 * τ) with hρc
  set ρa : ℝ := (1 / 100 : ℝ) * r ^ (-(2.25 * τ)) * T with hρa
  have hρa0 : 0 ≤ ρa := by
    have : 0 ≤ T := (hierarchy_radius_pos c.p.S (n + 1)).le
    positivity
  -- ρ ≤ .26 R
  have hq : (4 : ℝ) ≤ r ^ (2.34 * τ) := by
    refine h4.trans (Real.rpow_le_rpow_of_exponent_le hr ?_)
    linarith only [hτ]
  have hsc : ρc ≤ 0.26 * γ.radius := by
    have e : r ^ (1 + 0.37 * τ) = r ^ (1 - 1.97 * τ) * r ^ (2.34 * τ) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    have h1 : ρc * 4 ≤ r ^ (1 + 0.37 * τ) := by
      rw [e]
      exact mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hr0.le _)
    linarith only [h1, hRlo, hR0]
  have hsa : ρa ≤ 0.26 * γ.radius := by
    have hTr : T ≤ 3 * r ^ (τ / 2) * r := hT
    have e1 : (1 / 100 : ℝ) * r ^ (-(2.25 * τ)) * (3 * r ^ (τ / 2) * r) =
        (3 / 100 : ℝ) * r ^ (1 - 1.75 * τ) := by
      have : r ^ (-(2.25 * τ)) * (r ^ (τ / 2) * r) = r ^ (1 - 1.75 * τ) := by
        rw [← mul_assoc, ← Real.rpow_add hr0, ← Real.rpow_add_one hr0.ne']
        congr 1
        ring
      calc (1 / 100 : ℝ) * r ^ (-(2.25 * τ)) * (3 * r ^ (τ / 2) * r)
          = (3 / 100 : ℝ) * (r ^ (-(2.25 * τ)) * (r ^ (τ / 2) * r)) := by ring
        _ = _ := by rw [this]
    have h1 : ρa ≤ (3 / 100 : ℝ) * r ^ (1 - 1.75 * τ) := by
      rw [hρa, ← e1]
      exact mul_le_mul_of_nonneg_left hTr (mul_nonneg (by norm_num) (Real.rpow_nonneg hr0.le _))
    have h2 : r ^ (1 - 1.75 * τ) ≤ r ^ (1 + 0.37 * τ) :=
      Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hτ])
    have h3 : (0 : ℝ) ≤ r ^ (1 - 1.75 * τ) := Real.rpow_nonneg hr0.le _
    linarith only [h1, h2, h3, hRlo]
  have hfar := instAsm_profile_far c n hd hG.cores_fin hG.anc_fin hH hG.radius_pos hx ρc ρa
    (fun co hco => ⟨(hG.core_fact co hco).1, (hG.core_fact co hco).2.1,
      (hG.core_fact co hco).2.2⟩)
    (fun α hα => ⟨((hG.cand_fact α hα).1).le, (hG.cand_fact α hα).2.1, (hG.cand_fact α hα).2.2.1⟩)
    hsc hsa
  refine hfar.trans ?_
  have hH1 : (2 * c.p.K.cShell) ^ (groupCores γ).ncard ≤ r ^ (0.0005 * τ) :=
    ((pow_le_pow_right₀ (by linarith only [hcS]) hG.ncard_cores).trans hcaps)
  exact instAsm_profile_far_arith hr hτ hRlo (by positivity) le_rfl hρa0 le_rfl hT hH1
    (Nat.cast_nonneg _) (by exact_mod_cast hG.ncard_cores) (by exact_mod_cast hG.ncard_anc)

/-- **`p.install`(iii).** -/
theorem instAsm_claim_iii (hd : 3 ≤ d) (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d)
    (hG : ∀ γ ∈ c.admitted n, InstAsmGroup c.p n γ) (hcS : 2 ≤ c.p.K.cShell)
    (hr : 1 ≤ c.p.S.r n) (hτ : 0 < c.p.K.tau c.p.α)
    (h4 : (4 : ℝ) ≤ c.p.S.r n ^ (0.12 * c.p.K.tau c.p.α))
    (hT : c.p.S.r (n + 1) ≤ 3 * c.p.S.r n ^ (c.p.K.tau c.p.α / 2) * c.p.S.r n)
    (hcaps : (2 * c.p.K.cShell) ^ c.p.capW0 n ≤ c.p.S.r n ^ (0.0005 * c.p.K.tau c.p.α))
    (hβpos : ∀ β ∈ (c.st n).labels, 0 < β.radius) (hcount : (c.st n).labels.Countable)
    (hinc : removedSet c.p (n + 1) (c.nextLabels n) ⊆
      ballUnion 1.51 (upTo (c.nextLabels n) (n + 1)))
    (hsupp : ∀ γ ∈ c.admitted n,
      tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius))
    (hw : ∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ))
    (hD : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (Vec d)),
      vecEuclideanNorm ((w γ).dzeta x) ≤ (0.21 * γ.radius)⁻¹)
    (hold : ∀ γ ∈ c.admitted n, ∀ β ∈ (c.st n).labels,
      ∀ᵐ x ∂(volume.restrict (eBall β.center (4 * (cRad d * β.radius)))), (w γ).dzeta x = 0)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hprof : ∀ γ ∈ c.admitted n, ∀ x ∈ eBall γ.center (1.49 * γ.radius),
      x ∉ removedSet c.p (n + 1) (c.nextLabels n) →
      |(w γ).u x - 1| + matNorm (c.pGroup kit n γ (w γ) x) ≤ Λ * c.profile n γ x)
    (ha : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet c.p (n + 1) (c.nextLabels n) →
      OpNormLe (c.aNew n x - 1) (1 / 4))
    (hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (c.rAll kit n w x))
      (volume : Measure (Vec d)))
    (hΛW : 143 * (Λ * (c.p.capW0 n : ℝ)) ≤ c.p.S.r n ^ (0.0195 * c.p.K.tau c.p.α)) :
    ENNReal.ofReal (c.p.S.r (n + 1)) *
        eLpNorm (fun x => vecEuclideanNorm (c.rAll kit n w x)) ⊤ volume ≤
      ENNReal.ofReal (c.p.S.r n ^ (-(2.19 * c.p.K.tau c.p.α))) := by
  set r := c.p.S.r n with hrdef
  set τ := c.p.K.tau c.p.α with hτdef
  set T := c.p.S.r (n + 1) with hTdef
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hW0 : (0 : ℝ) ≤ (c.p.capW0 n : ℝ) := Nat.cast_nonneg _
  have hpQ : 0 < r ^ (1 + 0.37 * τ) := Real.rpow_pos_of_pos hr0 _
  have hbound := instAsm_rAll_ae_bound c kit n w (fun γ hγ => (hG γ hγ).radius_pos)
    (fun γ hγ α hα => ((hG γ hγ).cand_fact α hα).1)
    (fun γ hγ α hα => ((hG γ hγ).cand_fact α hα).2.2.2) hβpos hcount hinc hsupp hw hD hold
    Λ (5 * (c.p.capW0 n : ℝ) * r ^ (-(2.3395 * τ))) (0.21 * r ^ (1 + 0.37 * τ))⁻¹ hΛ
    (by positivity) (by positivity) hprof
    (fun γ hγ x hx => instAsm_profile_far_bound hd c n (hG γ hγ) hcS hr hτ h4 hT hcaps hx) ha
    (fun γ hγ => by
      refine inv_anti₀ (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (hG γ hγ).radius_lo (by norm_num))
  have hTpos : 0 ≤ T := (hierarchy_radius_pos c.p.S (n + 1)).le
  have hess : eLpNorm (fun x => vecEuclideanNorm (c.rAll kit n w x)) ⊤ volume ≤
      ENNReal.ofReal (2 * (Λ * (5 * (c.p.capW0 n : ℝ) * r ^ (-(2.3395 * τ)))) *
        (0.21 * r ^ (1 + 0.37 * τ))⁻¹) := by
    rw [eLpNorm_exponent_top hm]
    refine eLpNormEssSup_le_of_ae_bound (hbound.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact hx
  refine (mul_le_mul' le_rfl hess).trans ?_
  rw [← ENNReal.ofReal_mul hTpos]
  exact ENNReal.ofReal_le_ofReal
    (instAsm_iii_final hr hT hΛ hW0 hΛW)

end IsotropicDrift.Construction

end
