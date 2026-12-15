/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Proofs.InstallAssembly.Facts
public import IsotropicDrift.Proofs.InstallAssembly.ClaimIVpt
import IsotropicDrift.Proofs.InstallAssembly.AvgGroup
import IsotropicDrift.Proofs.InstallAssembly.AvgTerm
import IsotropicDrift.Proofs.InstallAssembly.ArithIV
public import IsotropicDrift.Proofs.InstallAssembly.Measurable
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Proofs.InstallAssembly.Disjoint
import IsotropicDrift.Proofs.UpdateCells.Cover

/-!
# `p.install`(iv): the `L̲^{p'}` bound of `(g_all - 1, h^add_all) 1_{ℝ^d ∖ 𝒰_t}` on `Q₀`

Section 13, proof of `(iv)`: Minkowski's inequality over the at most `13^d M` groups meeting
`Q`, the radial estimate `‖|·-c|^{2-d}‖_{L̲^{p'}} ≤ C R^{2-d}` (polar integration; `(d-2)p' < d`),
the bound `Λ 𝒫_γ` of `p.install`(ii), `|Q₀| ≥ |Q|/2` and the sizes `e.rep.sizes`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The exponent `(1/p').toReal = (2d-1)/(2d)`. -/
theorem instAsm_conj_exponent (hd : 3 ≤ d) :
    (1 / ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))).toReal = (2 * (d : ℝ) - 1) / (2 * d) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < 2 * (d : ℝ) - 1 := by linarith only [hd3]
  have h2 : 0 < 2 * (d : ℝ) := by linarith only [hd3]
  rw [one_div, ← ENNReal.ofReal_inv_of_pos (div_pos h2 h1), ENNReal.toReal_ofReal (by positivity),
    inv_div]

theorem instAsm_conj_one_le (hd : 3 ≤ d) : 1 ≤ ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < 2 * (d : ℝ) - 1 := by linarith only [hd3]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((one_le_div h1).mpr (by linarith only [hd3]))

/-- **The pointwise bound of `Φ` on `Q`**, a.e. -/
theorem instAsm_Phi_pointwise (hd : 3 ≤ d) (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hG : ∀ γ ∈ c.admitted n, InstAsmGroup c.p n γ)
    (hcS : 2 ≤ c.p.K.cShell) {Λ H : ℝ} (hΛ : 0 ≤ Λ)
    (hH : (2 * c.p.K.cShell) ^ c.p.capW0 n ≤ H) (U Q : Set (Vec d))
    (Gf : Finset (GroupBall d)) (hGa : ∀ γ ∈ Gf, γ ∈ c.admitted n)
    (hGf : ∀ γ ∈ c.admitted n, ∀ y ∈ Q, y ∈ closedEBall γ.center (1.49 * γ.radius) → γ ∈ Gf)
    (hoff : ∀ γ ∈ c.admitted n, ∀ x ∉ closedEBall γ.center (1.49 * γ.radius),
      c.gGroup n γ (w γ) x = 1 ∧ c.haddGroup kit n γ (w γ) x = 0)
    {y : Vec d} (hii : ∀ γ ∈ c.admitted n, y ∉ U →
      instAsmA c kit n γ (w γ) y ≤ Λ * c.profile n γ y) (hy : y ∈ Q) :
    ‖Uᶜ.indicator (fun y => |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y)) y‖ ≤
      ∑ γ ∈ Gf, instAsmGroupFun γ (instAsmCores γ) (instAsmCands γ) (instAsmA1 Λ H d)
        (instAsmA2 Λ (c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α))) d) y := by
  have hR : ∀ γ ∈ c.admitted n, 0 < γ.radius := fun γ hγ => (hG γ hγ).radius_pos
  have hcS0 : 0 ≤ c.p.K.cShell := by linarith only [hcS]
  have hH0 : 0 ≤ H := (pow_nonneg (by linarith only [hcS]) _).trans hH
  have hnn : ∀ γ ∈ Gf, 0 ≤ instAsmGroupFun γ (instAsmCores γ) (instAsmCands γ) (instAsmA1 Λ H d)
        (instAsmA2 Λ (c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α))) d) y := by
    intro γ _
    have hr0 : 0 ≤ c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) :=
      Real.rpow_nonneg (hierarchy_radius_pos c.p.S n).le _
    unfold instAsmGroupFun
    refine add_nonneg (Finset.sum_nonneg fun co _ => instAsmTerm_nonneg _ _ _ ?_ y)
      (Finset.sum_nonneg fun α _ => instAsmTerm_nonneg _ _ _ ?_ y)
    · exact mul_nonneg (mul_nonneg hΛ hH0) (pow_nonneg (le_max_right _ _) _)
    · exact mul_nonneg (mul_nonneg hΛ hr0) (pow_nonneg (le_max_right _ _) _)
  by_cases hyU : y ∈ U
  · rw [indicator_of_notMem (show y ∉ Uᶜ from fun h => h hyU), norm_zero]
    exact Finset.sum_nonneg hnn
  · rw [indicator_of_mem (show y ∈ Uᶜ from hyU), instAsm_a_eq_sum c kit n w hR Gf hGa Q hGf hoff hy]
    rw [Real.norm_of_nonneg]
    · refine Finset.sum_le_sum fun γ hγ => ?_
      have hγa := hGa γ hγ
      by_cases hcl : y ∈ closedEBall γ.center (1.49 * γ.radius)
      · refine (hii γ hγa hyU).trans ?_
        refine instAsm_Lambda_profile_le hd c n (hG γ hγa) hcS hΛ hH ?_
        have h1 : vecEuclideanNorm (y - γ.center) ≤ 1.49 * γ.radius := hcl
        refine mem_univ_pi.mpr fun i => ?_
        have h2 : |y i - γ.center i| ≤ vecEuclideanNorm (y - γ.center) :=
          (norm_le_pi_norm (y - γ.center) i).trans (norm_le_vecEuclideanNorm _)
        have h3 := abs_le.mp (h2.trans h1)
        have := hR γ hγa
        constructor <;> linarith only [h3.1, h3.2, this]
      · obtain ⟨h1, h2⟩ := hoff γ hγa y hcl
        have hz : instAsmA c kit n γ (w γ) y = 0 := by
          unfold instAsmA
          rw [h1, h2, sub_self, abs_zero]
          have hm0 : matOpNorm (0 : Mat d) = 0 :=
            le_antisymm (matOpNorm_le_of_opNormLe le_rfl fun ξ => by
              have e : matVecMul (0 : Mat d) ξ = 0 := by
                funext i
                simp [matVecMul_apply]
              rw [e, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_mul]) (matOpNorm_nonneg' _)
          rw [hm0, add_zero]
        rw [hz]
        exact hnn γ hγ
    · refine Finset.sum_nonneg fun γ _ => ?_
      unfold instAsmA
      exact add_nonneg (abs_nonneg _) (matOpNorm_nonneg' _)

/-- One group, in `ENNReal`: the normalization, the cube volume and the radial constant combine
to `128 C Λ W r^{-2.6395τ}`. -/
theorem instAsm_group_term_le (hd : 3 ≤ d) {z₀ : Vec d} {r τ T R Λ W H Nc Na ρc ρa Crad A : ℝ} {VQ : ℝ≥0∞}
    (hr : 1 ≤ r) (hτ : 0 < τ) (hr4 : 4 ≤ r ^ (0.12 * τ)) (hΛ : 0 ≤ Λ) (hC : 0 ≤ Crad)
    (hT0 : 0 < T) (hR : r ^ (1 + 0.37 * τ) ≤ R) (hRT : R ≤ r ^ (-(0.12 * τ)) * T)
    (hρc0 : 0 ≤ ρc) (hρc : ρc ≤ r ^ (1 - 1.97 * τ))
    (hρa0 : 0 ≤ ρa) (hρa : ρa ≤ (1 / 100) * r ^ (-(2.25 * τ)) * T)
    (hT : T ≤ 3 * r ^ (τ / 2) * r) (hH0 : 0 ≤ H) (hH : H ≤ r ^ (0.0005 * τ))
    (hNc0 : 0 ≤ Nc) (hNc : Nc ≤ W) (hNa0 : 0 ≤ Na) (hNa : Na ≤ W)
    (hA : A ≤ Λ * H * Nc * ρc ^ (d - 2) + Λ * r ^ (-(2.05 * τ)) * Na * ρa ^ (d - 2))
    (hVQ : ENNReal.ofReal (T ^ d / 2) ≤ VQ) :
    VQ⁻¹ ^ (1 / ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))).toReal *
        volume (cube z₀ (4 * R)) ^
          (1 / ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))).toReal *
        ENNReal.ofReal (A * (Crad * (4 * R) ^ (2 - (d : ℝ)))) ≤
      ENNReal.ofReal (128 * Crad * Λ * W * r ^ (-(2.6395 * τ))) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hRlo : 0 < r ^ (1 + 0.37 * τ) := Real.rpow_pos_of_pos hr0 _
  have hR0 : 0 < R := hRlo.trans_le hR
  have h4R : 0 < 4 * R := by positivity
  set s : ℝ := (2 * (d : ℝ) - 1) / (2 * d) with hs
  have hs0 : 0 ≤ s := by
    rw [hs]
    apply div_nonneg <;> linarith only [hd3]
  rw [instAsm_conj_exponent hd]
  have hTd : 0 < T ^ d := pow_pos hT0 d
  have hTd2 : 0 < T ^ d / 2 := by positivity
  have hVQinv : VQ⁻¹ ≤ ENNReal.ofReal (2 / T ^ d) := by
    have h := ENNReal.inv_le_inv.mpr hVQ
    rw [← ENNReal.ofReal_inv_of_pos hTd2, inv_div] at h
    exact h
  have h1 : VQ⁻¹ ^ s ≤ ENNReal.ofReal (2 / T ^ d) ^ s :=
    ENNReal.rpow_le_rpow hVQinv hs0
  have hvol : volume (cube z₀ (4 * R)) = ENNReal.ofReal ((4 * R) ^ d) :=
    UpdateCells.volume_cube_le _ h4R.le
  rw [hvol]
  calc VQ⁻¹ ^ s * ENNReal.ofReal ((4 * R) ^ d) ^ s *
        ENNReal.ofReal (A * (Crad * (4 * R) ^ (2 - (d : ℝ))))
      ≤ ENNReal.ofReal (2 / T ^ d) ^ s * ENNReal.ofReal ((4 * R) ^ d) ^ s *
        ENNReal.ofReal (A * (Crad * (4 * R) ^ (2 - (d : ℝ)))) := by gcongr
    _ = ENNReal.ofReal ((2 / T ^ d * (4 * R) ^ d) ^ s *
        (A * (Crad * (4 * R) ^ (2 - (d : ℝ))))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (128 * Crad * Λ * W * r ^ (-(2.6395 * τ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmain := instAsm_iv_group hd hr hτ hr4 hΛ hC hT0 hR hRT hρc0 hρc hρa0 hρa hT hH0 hH
          hNc0 hNc hNa0 hNa
        have e : 2 / T ^ d * (4 * R) ^ d = 2 * ((4 * R) ^ d / T ^ d) := by ring
        rw [e]
        refine le_trans ?_ hmain
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
        exact mul_le_mul_of_nonneg_right hA (by positivity)

end IsotropicDrift.Construction

end
