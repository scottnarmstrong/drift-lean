/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.InstallAssembly.Disjoint
import IsotropicDrift.Proofs.InstallAssembly.RGroup
import IsotropicDrift.Proofs.InstallAssembly.Removed
import IsotropicDrift.Proofs.InstallAssembly.ZetaGrad
import IsotropicDrift.Proofs.UnitB.HarnackClosure

/-!
# `p.install`(iii): a pointwise bound for `Σ_γ 𝐫_γ`

At a.e. point, `Σ_γ 𝐫_γ` is the cutoff residual of the one group whose repair ball contains the
point, which vanishes where `∇ζ_γ = 0`; where `∇ζ_γ ≠ 0` the point lies in the annulus
`1.26 R ≤ |x - x_γ| ≤ 1.49 R` off `𝒰_t`, where the primitive is bounded by `Λ' 𝒫_γ ≤ Λ' P₃`.
The bound is `2 Λ' P₃ (.21 R)⁻¹` (Section 13, proof of `(iii)`).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.install`(iii), pointwise a.e. bound.** `Λ'` bounds `|u_γ - 1| + |𝐏_γ|` by `Λ' 𝒫_γ` on
`B_{1.49 R}(x_γ)` off `𝒰_t`, `P₃` bounds `𝒫_γ` on `|x - x_γ| ≥ 1.26 R`, and `Q'` bounds
`(.21 R_γ)⁻¹`. -/
theorem instAsm_rAll_ae_bound (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d)
    (hR : ∀ γ ∈ c.admitted n, 0 < γ.radius)
    (hαpos : ∀ γ ∈ c.admitted n, ∀ α ∈ γ.ancestry, 0 < α.radius)
    (hanc : ∀ γ ∈ c.admitted n, ∀ α ∈ γ.ancestry,
      eBall α.center (4 * (cRad d * α.radius)) ⊆ closedEBall γ.center γ.radius)
    (hβpos : ∀ β ∈ (c.st n).labels, 0 < β.radius)
    (hcount : (c.st n).labels.Countable)
    (hinc : removedSet c.p (n + 1) (c.nextLabels n) ⊆
      ballUnion 1.51 (upTo (c.nextLabels n) (n + 1)))
    (hsupp : ∀ γ ∈ c.admitted n,
      tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius))
    (hw : ∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ))
    (hD : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (Vec d)),
      vecEuclideanNorm ((w γ).dzeta x) ≤ (0.21 * γ.radius)⁻¹)
    (hold : ∀ γ ∈ c.admitted n, ∀ β ∈ (c.st n).labels,
      ∀ᵐ x ∂(volume.restrict (eBall β.center (4 * (cRad d * β.radius)))), (w γ).dzeta x = 0)
    (Λ' P₃ Q' : ℝ) (hΛ : 0 ≤ Λ') (hP₃ : 0 ≤ P₃) (hQ' : 0 ≤ Q')
    (hprof : ∀ γ ∈ c.admitted n, ∀ x ∈ eBall γ.center (1.49 * γ.radius),
      x ∉ removedSet c.p (n + 1) (c.nextLabels n) →
      |(w γ).u x - 1| + matNorm (c.pGroup kit n γ (w γ) x) ≤ Λ' * c.profile n γ x)
    (hfar : ∀ γ ∈ c.admitted n, ∀ x, 1.26 * γ.radius ≤ vecEuclideanNorm (x - γ.center) →
      c.profile n γ x ≤ P₃)
    (ha : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet c.p (n + 1) (c.nextLabels n) →
      OpNormLe (c.aNew n x - 1) (1 / 4))
    (hQ : ∀ γ ∈ c.admitted n, (0.21 * γ.radius)⁻¹ ≤ Q') :
    ∀ᵐ x ∂(volume : Measure (Vec d)), vecEuclideanNorm (c.rAll kit n w x) ≤ 2 * (Λ' * P₃) * Q' := by
  have hEnn : 0 ≤ Λ' * P₃ := mul_nonneg hΛ hP₃
  have hcnt := instAsm_admitted_countable c n hR
  have hper : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (Vec d)),
      vecEuclideanNorm (c.rGroup kit n γ (w γ) x) ≤ 2 * (Λ' * P₃) * Q' := by
    intro γ hγ
    have hz := instAsm_dzeta_zero_inner c n (hR γ hγ) (w γ) (hw γ hγ).2.2.2.1 (hw γ hγ).2.2.2.2
    have ho := instAsm_dzeta_zero_outer c n (hR γ hγ) (w γ) (hw γ hγ).2.2.2.1
      (hw γ hγ).2.2.2.2 (hsupp γ hγ)
    have hg := instAsm_dzeta_ne_zero_geometry c n hR hαpos hanc hβpos hcount hinc hγ (w γ) hz ho
      (hold γ hγ)
    have hnull := harnack_volume_vecNorm_sphere γ.center (r := 1.49 * γ.radius)
      (by have := hR γ hγ; positivity)
    have hae : ∀ᵐ x ∂(volume : Measure (Vec d)),
        vecEuclideanNorm (x - γ.center) ≠ 1.49 * γ.radius :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [hg, hD γ hγ, ha, hae] with x hgx hDx hax hxs
    by_cases h0 : (w γ).dzeta x = 0
    · classical
      have : c.rGroup kit n γ (w γ) x = 0 := by
        simp only [RepairCtx.rGroup, h0]
        split_ifs
        · have e1 : matVecMul (c.aNew n x).transpose (0 : Vec d) = 0 := by
            funext i
            simp [matVecMul_apply]
          have e2 : matVecMul (c.pGroup kit n γ (w γ) x).transpose (0 : Vec d) = 0 := by
            funext i
            simp [matVecMul_apply]
          rw [e1, e2]
          simp
        · rfl
      rw [this, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (mul_nonneg zero_le_two hEnn) hQ'
    · obtain ⟨hlo, hhi, hU⟩ := hgx h0
      have hxb : x ∈ eBall γ.center (1.49 * γ.radius) :=
        lt_of_le_of_ne hhi hxs
      have hE : |(w γ).u x - 1| + matNorm (c.pGroup kit n γ (w γ) x) ≤ Λ' * P₃ :=
        (hprof γ hγ x hxb hU).trans (mul_le_mul_of_nonneg_left (hfar γ hγ x hlo) hΛ)
      have h := instAsm_rGroup_pointwise c kit n γ (w γ) hEnn (hR γ hγ) hDx hE (hax hU)
      exact h.trans (mul_le_mul_of_nonneg_left (hQ γ hγ) (mul_nonneg zero_le_two hEnn))
  have hall := (ae_ball_iff hcnt).mpr hper
  filter_upwards [hall] with x hx
  by_cases hex : ∃ γ ∈ c.admitted n, x ∈ repairBall γ
  · obtain ⟨γ, hγ, hxγ⟩ := hex
    rw [instAsm_rAll_eq c kit n w (fun γ hγ => (hR γ hγ).le) hγ hxγ]
    exact hx γ hγ
  · push Not at hex
    rw [instAsm_rAll_eq_zero c kit n w (fun γ hγ => (hR γ hγ).le) hex,
      vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg (mul_nonneg zero_le_two hEnn) hQ'

end IsotropicDrift.Construction

end
