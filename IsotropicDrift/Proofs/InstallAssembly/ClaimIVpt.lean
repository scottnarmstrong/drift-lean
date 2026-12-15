/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.InstallAssembly.Facts
public import IsotropicDrift.Proofs.InstallAssembly.AvgGroup
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.InstallAssembly.Measurable
import IsotropicDrift.Proofs.InstallAssembly.Disjoint
import IsotropicDrift.Proofs.InstallProfile.Profile

/-!
# `p.install`(iv): the pointwise bound of `Φ` by radial terms

On `Q`, `Φ = (g_all - 1, h^add_all) 1_{ℝ^d ∖ 𝒰_t}` has norm `Σ_{γ∈G} (|g_γ-1| + |h^add_γ|)`
(the repair balls are disjoint), and `|g_γ - 1| + |h^add_γ| ≤ Λ 𝒫_γ`, a sum of radial terms,
on `B_{1.49 R}(x_γ) ∖ 𝒰_t` (Section 13, proof of `(iv)`).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The finite set of cores of a group (empty if the set is infinite). -/
@[expose] noncomputable def instAsmCores (γ : GroupBall d) : Finset (CoreBall d) := by
  classical
  exact if h : (groupCores γ).Finite then h.toFinset else ∅

/-- The finite set of candidates of a group (empty if the set is infinite). -/
@[expose] noncomputable def instAsmCands (γ : GroupBall d) : Finset (CandBall d) := by
  classical
  exact if h : γ.ancestry.Finite then h.toFinset else ∅

theorem instAsmCores_eq {γ : GroupBall d} (h : (groupCores γ).Finite) :
    instAsmCores γ = h.toFinset := by
  classical
  simp only [instAsmCores, h, ↓reduceDIte]

theorem instAsmCands_eq {γ : GroupBall d} (h : γ.ancestry.Finite) :
    instAsmCands γ = h.toFinset := by
  classical
  simp only [instAsmCands, h, ↓reduceDIte]

/-- The coefficients of the radial terms about the cores. -/
@[expose] noncomputable def instAsmA1 (Λ H : ℝ) (d : ℕ) (co : CoreBall d) : ℝ :=
  Λ * H * (max co.radius 0) ^ (d - 2)

/-- The coefficients of the radial terms about the candidates. -/
@[expose] noncomputable def instAsmA2 (Λ q : ℝ) (d : ℕ) (α : CandBall d) : ℝ :=
  Λ * q * (max (4 * (cRad d * α.radius)) 0) ^ (d - 2)

/-- `Λ 𝒫_γ ≤ H_γ` on the cube. -/
theorem instAsm_Lambda_profile_le (hd : 3 ≤ d) (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hG : InstAsmGroup c.p n γ) (hcS : 2 ≤ c.p.K.cShell) {Λ H : ℝ} (hΛ : 0 ≤ Λ)
    (hH : (2 * c.p.K.cShell) ^ c.p.capW0 n ≤ H) {y : Vec d}
    (hy : y ∈ cube γ.center (4 * γ.radius)) :
    Λ * c.profile n γ y ≤
      instAsmGroupFun γ (instAsmCores γ) (instAsmCands γ) (instAsmA1 Λ H d)
        (instAsmA2 Λ (c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α))) d) y := by
  have hcS0 : 0 ≤ c.p.K.cShell := by linarith only [hcS]
  have hprof := instAsm_profile_le_terms hd c n hG.cores_fin hG.anc_fin hcS0
    (fun co hco => (hG.core_fact co hco).1) (fun α hα => (hG.cand_fact α hα).1.le) y
  have hH1 : (2 * c.p.K.cShell) ^ (groupCores γ).ncard ≤ H :=
    ((pow_le_pow_right₀ (by linarith only [hcS]) hG.ncard_cores).trans hH)
  have hr0 : 0 ≤ c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) :=
    Real.rpow_nonneg (hierarchy_radius_pos c.p.S n).le _
  have hc : 0 ≤ cRad d := by unfold cRad; positivity
  unfold instAsmGroupFun
  rw [instAsmCores_eq hG.cores_fin, instAsmCands_eq hG.anc_fin]
  simp only [instAsmTerm, indicator_of_mem hy, instAsmA1, instAsmA2]
  calc Λ * c.profile n γ y
      ≤ Λ * (∑ co ∈ hG.cores_fin.toFinset,
          ((2 * c.p.K.cShell) ^ (groupCores γ).ncard * co.radius ^ (d - 2)) *
            vecEuclideanNorm (y - co.center) ^ (2 - (d : ℝ)) +
        ∑ α ∈ hG.anc_fin.toFinset,
          (c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) * (4 * (cRad d * α.radius)) ^ (d - 2)) *
            vecEuclideanNorm (y - α.center) ^ (2 - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hprof hΛ
    _ ≤ _ := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun co hco => ?_) (le_of_eq ?_)
        · have hcor := hG.core_fact co (hG.cores_fin.mem_toFinset.mp hco)
          rw [max_eq_left hcor.1]
          have hn : 0 ≤ co.radius ^ (d - 2) * vecEuclideanNorm (y - co.center) ^ (2 - (d : ℝ)) :=
            mul_nonneg (pow_nonneg hcor.1 _) (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
          calc Λ * ((2 * c.p.K.cShell) ^ (groupCores γ).ncard * co.radius ^ (d - 2) *
                vecEuclideanNorm (y - co.center) ^ (2 - (d : ℝ)))
              = Λ * ((2 * c.p.K.cShell) ^ (groupCores γ).ncard *
                (co.radius ^ (d - 2) * vecEuclideanNorm (y - co.center) ^ (2 - (d : ℝ)))) := by
                ring
            _ ≤ Λ * (H * (co.radius ^ (d - 2) *
                vecEuclideanNorm (y - co.center) ^ (2 - (d : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH1 hn) hΛ
            _ = _ := by ring
        · refine Finset.sum_congr rfl fun α hα => ?_
          have h0 : 0 ≤ 4 * (cRad d * α.radius) :=
            mul_nonneg (by norm_num) (mul_nonneg hc (hG.cand_fact α
              (hG.anc_fin.mem_toFinset.mp hα)).1.le)
          rw [max_eq_left h0]
          ring

end IsotropicDrift.Construction

end
