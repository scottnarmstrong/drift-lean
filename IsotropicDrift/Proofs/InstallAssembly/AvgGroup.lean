/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.InstallAssembly.AvgTerm
import IsotropicDrift.Proofs.InstallProfile.Profile
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# `p.install`(iv): Minkowski over the groups meeting `Q`

The profile of a group is a finite sum of radial terms, `𝒫_γ ≤ Σ A_co |y - y_co|^{2-d} +
Σ A_α |y - x_α|^{2-d}`; at a point of `Q₀` only the group whose repair ball contains the point
contributes to `(g_all - 1, h^add_all)`, and `‖Φ‖ ≤ Σ_{γ ∈ G} H_γ` on `Q₀` for the finite set `G` of
groups meeting `Q`. Minkowski's inequality and the radial estimate bound `Φ` in `L^{p'}`
(Section 13, proof of `(iv)`).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `(ρ/s)^{d-2} ≤ ρ^{d-2} s^{2-d}`, and the same with `min 1`. -/
theorem instAsm_rad_pow_le (hd : 3 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) (hs : 0 ≤ s) :
    (min 1 (ρ / s)) ^ (d - 2) ≤ ρ ^ (d - 2) * s ^ (2 - (d : ℝ)) ∧
      (ρ / s) ^ (d - 2) ≤ ρ ^ (d - 2) * s ^ (2 - (d : ℝ)) := by
  have hk : d - 2 ≠ 0 := by omega
  have hmin : (min 1 (ρ / s)) ^ (d - 2) ≤ (ρ / s) ^ (d - 2) :=
    pow_le_pow_left₀ (le_min zero_le_one (div_nonneg hρ hs)) (min_le_right _ _) _
  have key : (ρ / s) ^ (d - 2) ≤ ρ ^ (d - 2) * s ^ (2 - (d : ℝ)) := by
    rcases hs.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, zero_pow hk, Real.zero_rpow (by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith only [this]), mul_zero]
    · rw [div_pow, div_eq_mul_inv]
      rw [show (2 - (d : ℝ)) = -((d - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring, Real.rpow_neg hpos.le, Real.rpow_natCast]
  exact ⟨hmin.trans key, key⟩

/-- The profile is bounded by radial terms. -/
theorem instAsm_profile_le_terms (hd : 3 ≤ d) (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hco : (groupCores γ).Finite) (hα : γ.ancestry.Finite) (hH : 0 ≤ c.p.K.cShell)
    (hcor : ∀ co ∈ groupCores γ, 0 ≤ co.radius) (hαr : ∀ α ∈ γ.ancestry, 0 ≤ α.radius)
    (y : Vec d) :
    c.profile n γ y ≤
      ∑ co ∈ hco.toFinset,
          ((2 * c.p.K.cShell) ^ (groupCores γ).ncard * co.radius ^ (d - 2)) *
            vecEuclideanNorm (y - co.center) ^ (2 - (d : ℝ)) +
        ∑ α ∈ hα.toFinset,
          (c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) * (4 * (cRad d * α.radius)) ^ (d - 2)) *
            vecEuclideanNorm (y - α.center) ^ (2 - (d : ℝ)) := by
  rw [installProfile_profile_eq c n hco hα, Finset.mul_sum, Finset.mul_sum]
  have hr0 : 0 ≤ c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) :=
    Real.rpow_nonneg (hierarchy_radius_pos c.p.S n).le _
  have hH0 : 0 ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard :=
    pow_nonneg (mul_nonneg zero_le_two hH) _
  refine add_le_add (Finset.sum_le_sum fun co hco' => ?_) (Finset.sum_le_sum fun α hα' => ?_)
  · have h := (instAsm_rad_pow_le hd (hcor co (hco.mem_toFinset.mp hco'))
      (vecEuclideanNorm (y - co.center)) (vecEuclideanNorm_nonneg _)).2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hH0
  · have hc : 0 ≤ cRad d := by unfold cRad; positivity
    have h := (instAsm_rad_pow_le hd (show 0 ≤ 4 * (cRad d * α.radius) from
      mul_nonneg (by norm_num) (mul_nonneg hc (hαr α (hα.mem_toFinset.mp hα'))))
      (vecEuclideanNorm (y - α.center)) (vecEuclideanNorm_nonneg _)).1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hr0

private theorem instAsm_sum_terms_measurable {ι : Type*} (s : Finset ι) (z₀ : Vec d) (c : ι → Vec d)
    (S : ℝ) (a : ι → ℝ) :
    Measurable (fun y => ∑ i ∈ s, instAsmTerm z₀ (c i) S (a i) y) :=
  Finset.measurable_sum _ fun i _ => instAsmTerm_measurable z₀ (c i) S (a i)

/-- The group function: radial terms about the cores and the candidates. -/
@[expose] noncomputable def instAsmGroupFun (γ : GroupBall d) (F1 : Finset (CoreBall d))
    (F2 : Finset (CandBall d)) (a1 : CoreBall d → ℝ) (a2 : CandBall d → ℝ) (y : Vec d) : ℝ :=
  ∑ co ∈ F1, instAsmTerm γ.center co.center (4 * γ.radius) (a1 co) y +
    ∑ α ∈ F2, instAsmTerm γ.center α.center (4 * γ.radius) (a2 α) y

/-- **Minkowski over the groups meeting `Q`.** -/
theorem instAsm_family_bound {pp : ℝ≥0∞} (hpp1 : 1 ≤ pp) {Crad : ℝ} (hC : 0 ≤ Crad)
    (hrad : ∀ (y x : Vec d) (R : ℝ), 0 < R →
      avgLpNorm pp (cube y R) (fun z => vecEuclideanNorm (z - x) ^ (2 - (d : ℝ))) ≤
        ENNReal.ofReal (Crad * R ^ (2 - (d : ℝ))))
    (G : Finset (GroupBall d)) (hG : ∀ γ ∈ G, 0 < γ.radius)
    (F1 : GroupBall d → Finset (CoreBall d)) (F2 : GroupBall d → Finset (CandBall d))
    (a1 : CoreBall d → ℝ) (a2 : CandBall d → ℝ) (ha1 : ∀ co, 0 ≤ a1 co) (ha2 : ∀ α, 0 ≤ a2 α)
    (U : Set (Vec d)) (hUt : volume U ≠ ⊤) (Φ : Vec d → ℝ)
    (hΦ : AEStronglyMeasurable Φ ((volume U)⁻¹ • volume.restrict U))
    (hpt : ∀ᵐ y ∂(volume.restrict U), ‖Φ y‖ ≤ ∑ γ ∈ G, instAsmGroupFun γ (F1 γ) (F2 γ) a1 a2 y) :
    eLpNorm Φ pp ((volume U)⁻¹ • volume.restrict U) ≤
      ∑ γ ∈ G, (volume U)⁻¹ ^ (1 / pp).toReal * volume (cube γ.center (4 * γ.radius)) ^ (1 / pp).toReal *
        ENNReal.ofReal (((∑ co ∈ F1 γ, a1 co) + ∑ α ∈ F2 γ, a2 α) *
          (Crad * (4 * γ.radius) ^ (2 - (d : ℝ)))) := by
  classical
  have hnn : ∀ γ ∈ G, ∀ y, 0 ≤ instAsmGroupFun γ (F1 γ) (F2 γ) a1 a2 y := by
    intro γ _ y
    unfold instAsmGroupFun
    exact add_nonneg (Finset.sum_nonneg fun co _ => instAsmTerm_nonneg _ _ _ (ha1 co) y)
      (Finset.sum_nonneg fun α _ => instAsmTerm_nonneg _ _ _ (ha2 α) y)
  have hae : ∀ᵐ y ∂((volume U)⁻¹ • volume.restrict U),
      ‖Φ y‖ ≤ ‖∑ γ ∈ G, instAsmGroupFun γ (F1 γ) (F2 γ) a1 a2 y‖ := by
    refine Measure.ae_smul_measure (hpt.mono fun y hy => ?_) _
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun γ hγ => hnn γ hγ y)]
    exact hy
  have hmeasH : ∀ γ ∈ G, Measurable (instAsmGroupFun γ (F1 γ) (F2 γ) a1 a2) := by
    intro γ _
    unfold instAsmGroupFun
    exact (instAsm_sum_terms_measurable _ _ (fun co : CoreBall d => co.center) _ a1).add
      (instAsm_sum_terms_measurable _ _ (fun α : CandBall d => α.center) _ a2)
  have hsum : (fun y => ∑ γ ∈ G, instAsmGroupFun γ (F1 γ) (F2 γ) a1 a2 y) =
      ∑ γ ∈ G, instAsmGroupFun γ (F1 γ) (F2 γ) a1 a2 := by
    funext y
    simp only [Finset.sum_apply]
  refine (eLpNorm_mono_ae hΦ hae).trans ?_
  rw [hsum]
  refine (eLpNorm_sum_le hpp1).trans (Finset.sum_le_sum fun γ hγ => ?_)
  have hR := hG γ hγ
  have hsplit : instAsmGroupFun γ (F1 γ) (F2 γ) a1 a2 =
      (fun y => ∑ co ∈ F1 γ, instAsmTerm γ.center co.center (4 * γ.radius) (a1 co) y) +
        (fun y => ∑ α ∈ F2 γ, instAsmTerm γ.center α.center (4 * γ.radius) (a2 α) y) := rfl
  rw [hsplit]
  refine (eLpNorm_add_le hpp1).trans ?_
  have h4 : 0 < 4 * γ.radius := by positivity
  have b1 := instAsm_terms_bound (pp := pp) hpp1 hC hrad (F1 γ) γ.center
    (fun co : CoreBall d => co.center) a1 h4 ha1 U hUt
  have b2 := instAsm_terms_bound (pp := pp) hpp1 hC hrad (F2 γ) γ.center
    (fun α : CandBall d => α.center) a2 h4 ha2 U hUt
  refine (add_le_add b1 b2).trans (le_of_eq ?_)
  rw [← mul_add, ← ENNReal.ofReal_add, ← add_mul]
  · exact mul_nonneg (Finset.sum_nonneg fun co _ => ha1 co)
      (mul_nonneg hC (Real.rpow_nonneg h4.le _))
  · exact mul_nonneg (Finset.sum_nonneg fun α _ => ha2 α)
      (mul_nonneg hC (Real.rpow_nonneg h4.le _))

end IsotropicDrift.Construction

end
