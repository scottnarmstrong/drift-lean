/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Proofs.InstallAssembly.Facts
public import IsotropicDrift.Proofs.InstallAssembly.ClaimIV
import IsotropicDrift.Proofs.InstallAssembly.ClaimIVpt
import IsotropicDrift.Proofs.InstallAssembly.AvgGroup
import IsotropicDrift.Proofs.InstallAssembly.Measurable
import IsotropicDrift.Proofs.InstallAssembly.Disjoint
import IsotropicDrift.Proofs.UpdateCells.Cover
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# `p.install`(iv): the `L̲^{p'}` bound on `Q₀`

Assembly of Minkowski's inequality over the groups meeting `Q`
(`instAsm_family_bound`), the pointwise bound of `Φ` (`instAsm_Phi_pointwise`), the arithmetic
of one group (`instAsm_group_term_le`) and the number `N` of groups meeting `Q`
(Section 13, proof of `(iv)`, last display).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.install`(iv), the `L̲^{p'}` bound.** -/
theorem instAsm_claim_iv_avg (hd : 3 ≤ d) (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hG : ∀ γ ∈ c.admitted n, InstAsmGroup c.p n γ)
    (hcS : 2 ≤ c.p.K.cShell) (hr : 1 ≤ c.p.S.r n) (hτ : 0 < c.p.K.tau c.p.α)
    (h4 : (4 : ℝ) ≤ c.p.S.r n ^ (0.12 * c.p.K.tau c.p.α))
    (hT : c.p.S.r (n + 1) ≤ 3 * c.p.S.r n ^ (c.p.K.tau c.p.α / 2) * c.p.S.r n)
    (hT0 : 0 < c.p.S.r (n + 1))
    (hcaps : (2 * c.p.K.cShell) ^ c.p.capW0 n ≤ c.p.S.r n ^ (0.0005 * c.p.K.tau c.p.α))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (U : Set (Vec d)) (hU : MeasurableSet U)
    (hoff : ∀ γ ∈ c.admitted n, ∀ x ∉ closedEBall γ.center (1.49 * γ.radius),
      c.gGroup n γ (w γ) x = 1 ∧ c.haddGroup kit n γ (w γ) x = 0)
    (hii : ∀ γ ∈ c.admitted n, ∀ᵐ y ∂(volume : Measure (Vec d)), y ∉ U →
      instAsmA c kit n γ (w γ) y ≤ Λ * c.profile n γ y)
    (hA : ∀ γ ∈ c.admitted n, AEStronglyMeasurable (instAsmA c kit n γ (w γ))
      (volume : Measure (Vec d)))
    {Crad : ℝ} (hC : 0 ≤ Crad)
    (hrad : ∀ (y x : Vec d) (R : ℝ), 0 < R →
      avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (cube y R)
        (fun z => vecEuclideanNorm (z - x) ^ (2 - (d : ℝ))) ≤
        ENNReal.ofReal (Crad * R ^ (2 - (d : ℝ))))
    (x : Vec d) (B : Set (Vec d)) (hB : IsOpen B)
    (hQ₀ : volume (cube x (c.p.S.r (n + 1))) / 2 ≤ volume (cube x (c.p.S.r (n + 1)) \ B))
    (N : ℕ) (hN : {γ ∈ c.admitted n |
      (closedEBall γ.center (1.49 * γ.radius) ∩ cube x (c.p.S.r (n + 1))).Nonempty}.encard ≤
        (N : ℕ∞))
    {Cfin : ℝ}
    (hbound : (N : ℝ) * (128 * Crad * Λ * (c.p.capW0 n : ℝ) *
      c.p.S.r n ^ (-(2.6395 * c.p.K.tau c.p.α))) ≤ Cfin) :
    avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (cube x (c.p.S.r (n + 1)) \ B)
      (Uᶜ.indicator fun y => |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y)) ≤
        ENNReal.ofReal Cfin := by
  classical
  set r := c.p.S.r n with hrdef
  set τ := c.p.K.tau c.p.α with hτdef
  set T := c.p.S.r (n + 1) with hTdef
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hR : ∀ γ ∈ c.admitted n, 0 < γ.radius := fun γ hγ => (hG γ hγ).radius_pos
  have hcnt := instAsm_admitted_countable c n hR
  set Q := cube x T with hQdef
  have hQo : IsOpen Q := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hQ₀m : MeasurableSet (Q \ B) := hQo.measurableSet.diff hB.measurableSet
  have hvolQ : volume Q = ENNReal.ofReal (T ^ d) := UpdateCells.volume_cube_le x hT0.le
  have hQ₀lo : ENNReal.ofReal (T ^ d / 2) ≤ volume (Q \ B) := by
    have h : volume Q / 2 = ENNReal.ofReal (T ^ d / 2) := by
      rw [hvolQ, ENNReal.ofReal_div_of_pos two_pos]
      simp
    rw [← h]
    exact hQ₀
  have hQ₀fin : volume (Q \ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hvolQ]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.sdiff_subset)
  -- the finite set of groups meeting `Q`
  have hfin := Set.finite_of_encard_le_coe hN
  set Gf := hfin.toFinset with hGf
  have hGa : ∀ γ ∈ Gf, γ ∈ c.admitted n := fun γ hγ => (hfin.mem_toFinset.mp hγ).1
  have hGmem : ∀ γ ∈ c.admitted n, ∀ y ∈ Q, y ∈ closedEBall γ.center (1.49 * γ.radius) →
      γ ∈ Gf := fun γ hγ y hy hcl => hfin.mem_toFinset.mpr ⟨hγ, y, hcl, hy⟩
  have hGcard : Gf.card ≤ N := by
    have h : (Gf.card : ℕ∞) ≤ (N : ℕ∞) := by
      rw [← hfin.encard_eq_coe_toFinset_card]
      exact hN
    exact_mod_cast h
  -- the radial terms
  set H : ℝ := r ^ (0.0005 * τ) with hHdef
  set q : ℝ := r ^ (-(2.05 * τ)) with hqdef
  have hH0 : 0 ≤ H := Real.rpow_nonneg hr0.le _
  have hq0 : 0 ≤ q := Real.rpow_nonneg hr0.le _
  have ha1 : ∀ co : CoreBall d, 0 ≤ instAsmA1 Λ H d co := fun co =>
    mul_nonneg (mul_nonneg hΛ hH0) (pow_nonneg (le_max_right _ _) _)
  have ha2 : ∀ α : CandBall d, 0 ≤ instAsmA2 Λ q d α := fun α =>
    mul_nonneg (mul_nonneg hΛ hq0) (pow_nonneg (le_max_right _ _) _)
  -- the pointwise bound, a.e.
  have hall : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ γ ∈ c.admitted n, y ∉ U →
      instAsmA c kit n γ (w γ) y ≤ Λ * c.profile n γ y := (ae_ball_iff hcnt).mpr hii
  set Φ : Vec d → ℝ := Uᶜ.indicator fun y => |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y)
    with hΦdef
  have hpt : ∀ᵐ y ∂(volume.restrict (Q \ B)), ‖Φ y‖ ≤
      ∑ γ ∈ Gf, instAsmGroupFun γ (instAsmCores γ) (instAsmCands γ) (instAsmA1 Λ H d)
        (instAsmA2 Λ q d) y := by
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hQ₀m] with y h1 h2
    exact instAsm_Phi_pointwise hd c kit n w hG hcS hΛ hcaps U Q Gf hGa hGmem hoff
      (fun γ hγ hyU => h1 γ hγ hyU) h2.1
  -- measurability
  have hsum_m : AEStronglyMeasurable (fun y => ∑ γ ∈ Gf, Uᶜ.indicator
      (instAsmA c kit n γ (w γ)) y) (volume : Measure (Vec d)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun γ hγ => (hA γ (hGa γ hγ)).indicator hU.compl
  have hΦm : AEStronglyMeasurable Φ ((volume (Q \ B))⁻¹ • volume.restrict (Q \ B)) := by
    refine AEStronglyMeasurable.smul_measure ?_ _
    refine (hsum_m.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem hQ₀m] with y hy
    by_cases hyU : y ∈ U
    · have hz : ∀ f : Vec d → ℝ, Uᶜ.indicator f y = 0 := fun f =>
        indicator_of_notMem (show y ∉ Uᶜ from fun h => h hyU) f
      simp only [hΦdef, hz, Finset.sum_const_zero]
    · have e := instAsm_a_eq_sum c kit n w hR Gf hGa Q hGmem hoff hy.1
      simp only [hΦdef, indicator_of_mem (show y ∈ Uᶜ from hyU)]
      rw [e]
  -- Minkowski
  have hfam := instAsm_family_bound (pp := ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)))
    (instAsm_conj_one_le hd) hC hrad Gf (fun γ hγ => hR γ (hGa γ hγ))
    instAsmCores instAsmCands (instAsmA1 Λ H d) (instAsmA2 Λ q d) ha1 ha2 (Q \ B) hQ₀fin Φ hΦm
    hpt
  -- bound each group
  have hτ' : 0 < τ := hτ
  have hW : (0 : ℝ) ≤ (c.p.capW0 n : ℝ) := Nat.cast_nonneg _
  have hP : ∀ γ ∈ Gf, (volume (Q \ B))⁻¹ ^ (1 / ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))).toReal *
      volume (cube γ.center (4 * γ.radius)) ^
        (1 / ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))).toReal *
      ENNReal.ofReal (((∑ co ∈ instAsmCores γ, instAsmA1 Λ H d co) +
        ∑ α ∈ instAsmCands γ, instAsmA2 Λ q d α) * (Crad * (4 * γ.radius) ^ (2 - (d : ℝ)))) ≤
      ENNReal.ofReal (128 * Crad * Λ * (c.p.capW0 n : ℝ) * r ^ (-(2.6395 * τ))) := by
    intro γ hγ
    have hγa := hGa γ hγ
    have hGF := hG γ hγa
    have hρa0 : 0 ≤ (1 / 100 : ℝ) * r ^ (-(2.25 * τ)) * T := by
      have := hT0.le
      have := Real.rpow_nonneg hr0.le (-(2.25 * τ))
      positivity
    refine instAsm_group_term_le hd (z₀ := γ.center) (R := γ.radius) hr hτ' h4 hΛ hC hT0
      hGF.radius_lo hGF.radius_hi (Real.rpow_nonneg hr0.le _) le_rfl hρa0 le_rfl hT hH0 le_rfl
      (Nat.cast_nonneg _) (by exact_mod_cast hGF.ncard_cores) (Nat.cast_nonneg _)
      (by exact_mod_cast hGF.ncard_anc) ?_ hQ₀lo
    rw [instAsmCores_eq hGF.cores_fin, instAsmCands_eq hGF.anc_fin]
    have hc : 0 ≤ cRad d := by unfold cRad; positivity
    have hs1 : ∑ co ∈ hGF.cores_fin.toFinset, instAsmA1 Λ H d co ≤
        ((groupCores γ).ncard : ℝ) * (Λ * H * (r ^ (1 - 1.97 * τ)) ^ (d - 2)) := by
      refine (Finset.sum_le_card_nsmul _ _ (Λ * H * (r ^ (1 - 1.97 * τ)) ^ (d - 2))
        fun co hco => ?_).trans ?_
      · have hcf := hGF.core_fact co (hGF.cores_fin.mem_toFinset.mp hco)
        unfold instAsmA1
        rw [max_eq_left hcf.1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcf.1 hcf.2.1 _) (mul_nonneg hΛ hH0)
      · rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hGF.cores_fin]
    have hs2 : ∑ α ∈ hGF.anc_fin.toFinset, instAsmA2 Λ q d α ≤
        ((γ.ancestry).ncard : ℝ) * (Λ * q * ((1 / 100 : ℝ) * r ^ (-(2.25 * τ)) * T) ^ (d - 2)) := by
      refine (Finset.sum_le_card_nsmul _ _
        (Λ * q * ((1 / 100 : ℝ) * r ^ (-(2.25 * τ)) * T) ^ (d - 2)) fun α hα => ?_).trans ?_
      · have hcf := hGF.cand_fact α (hGF.anc_fin.mem_toFinset.mp hα)
        have h0 : 0 ≤ 4 * (cRad d * α.radius) :=
          mul_nonneg (by norm_num) (mul_nonneg hc hcf.1.le)
        unfold instAsmA2
        rw [max_eq_left h0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hcf.2.1 _) (mul_nonneg hΛ hq0)
      · rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hGF.anc_fin]
    calc _ ≤ _ := add_le_add hs1 hs2
      _ = _ := by ring
  -- sum over the groups
  refine hfam.trans ?_
  refine (Finset.sum_le_sum hP).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (Gf.card : ℝ≥0∞) * ENNReal.ofReal (128 * Crad * Λ * (c.p.capW0 n : ℝ) * r ^ (-(2.6395 * τ)))
      ≤ (N : ℝ≥0∞) * ENNReal.ofReal (128 * Crad * Λ * (c.p.capW0 n : ℝ) * r ^ (-(2.6395 * τ))) :=
        mul_le_mul' (by exact_mod_cast hGcard) le_rfl
    _ = ENNReal.ofReal ((N : ℝ) * (128 * Crad * Λ * (c.p.capW0 n : ℝ) *
          r ^ (-(2.6395 * τ)))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal Cfin := ENNReal.ofReal_le_ofReal hbound

end IsotropicDrift.Construction

end
