/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Hit
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Proofs.Hierarchy.Coverage
import PDEFoundation.Ambient.Basis
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The anchor `x_A` (Section 14)

The sphere `∂B_{3.7 r_core}(y)` is connected, of diameter `7.4 r_core`, and the gap clause (T3)
of `d.admission` bounds by `γ_* r_core` the diameter of every component of `𝒦_{b-1}` meeting it.
So the sphere has a point `x_A` outside `𝒦_{b-1}`. It lies outside the balls `B̄_{3.5 r}` of
all cores of the group and in no other repair ball.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Euclidean spheres of `Vec d`, `d ≥ 2`, are preconnected: the radial image of the unit sphere
of the sup norm. -/
theorem mom_sphere_preconnected (hd : 2 ≤ d) (y : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPreconnected {x : Vec d | vecEuclideanNorm (x - y) = ρ} := by
  have hrank : 1 < Module.rank ℝ (Vec d) := by
    rw [show Module.rank ℝ (Vec d) = d from rank_fin_fun d]
    exact_mod_cast hd
  have hsphere := (isConnected_sphere hrank (0 : Vec d) zero_le_one).isPreconnected
  set f : Vec d → Vec d := fun v => y + (ρ / vecEuclideanNorm v) • v with hf
  have hpos (v : Vec d) (hv : v ≠ 0) : 0 < vecEuclideanNorm v := vecEuclideanNorm_pos_iff.mpr hv
  have hne (v : Vec d) (hv : v ∈ Metric.sphere (0 : Vec d) 1) : v ≠ 0 := by
    rintro rfl
    rw [mem_sphere_zero_iff_norm, norm_zero] at hv
    exact zero_ne_one hv
  have hcont : ContinuousOn f (Metric.sphere 0 1) :=
    continuousOn_const.add ((continuousOn_const.div continuous_vecEuclideanNorm.continuousOn
      fun v hv => (hpos v (hne v hv)).ne').smul continuousOn_id)
  have himage : f '' Metric.sphere 0 1 = {x : Vec d | vecEuclideanNorm (x - y) = ρ} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h := hpos v (hne v hv)
      change vecEuclideanNorm (y + (ρ / vecEuclideanNorm v) • v - y) = ρ
      rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_nonneg (div_nonneg hρ h.le),
        div_mul_cancel₀ _ h.ne']
    · intro hx
      change vecEuclideanNorm (x - y) = ρ at hx
      by_cases hxy : x - y = 0
      · have h0 : ρ = 0 := by rw [← hx, vecEuclideanNorm_eq_zero_iff.mpr hxy]
        have hd0 : 0 < d := by omega
        refine ⟨fun _ => 1, ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm]
          have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
          rw [pi_norm_const, norm_one]
        · change y + (ρ / _) • _ = x
          rw [h0, zero_div, zero_smul, add_zero, sub_eq_zero.mp hxy]
      · have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
        have he := hpos _ hxy
        have hρ' : 0 < ρ := hx ▸ he
        set v : Vec d := ‖x - y‖⁻¹ • (x - y) with hv
        have hvn : ‖v‖ = 1 := by
          rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        refine ⟨v, mem_sphere_zero_iff_norm.mpr hvn, ?_⟩
        have hve : vecEuclideanNorm v = ‖x - y‖⁻¹ * ρ := by
          rw [hv, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hn), hx]
        change y + (ρ / vecEuclideanNorm v) • v = x
        have hc : ρ / (‖x - y‖⁻¹ * ρ) * ‖x - y‖⁻¹ = 1 := by
          have := hn.ne'
          have := hρ'.ne'
          field_simp
        rw [hve, hv, smul_smul, hc, one_smul, add_sub_cancel]
  exact himage ▸ hsphere.image f hcont

/-- `γ_* ≤ 1`. -/
theorem mom_gammaStar_le_one {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    gammaStar S ≤ 1 := by
  have hτ : 0 ≤ K.tau α := by
    have h1 := K.gammaA_pos
    exact le_min (by norm_num)
      (le_min (by linarith only [S.one_lt_alpha]) (by linarith only [h1]))
  exact Real.rpow_le_one_of_one_le_of_nonpos (hierarchy_radius_one_le S 0)
    (by linarith only [hτ])

/-- **The anchor** (Section 14). For a core `co` of a group admitted at `b = n + 1`
the sphere `∂B_{3.7 r_core}(y)` has a point outside the old obstacle `𝒦_n`: otherwise the whole
sphere, of diameter `7.4 r_core`, lies in one component of `𝒦_n` meeting the annulus of (T3). -/
theorem mom_exists_anchor (hd : 3 ≤ d) (c : RepairCtx d) {n : ℕ} {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) {co : CoreBall d} (hco : co ∈ groupCores γ) :
    ∃ xA : Vec d, vecEuclideanNorm (xA - co.center) = 3.7 * co.radius ∧
      xA ∉ oldObstacle c.p (c.st n).labels := by
  have hd0 : 0 < d := by omega
  have hcore := (contactGroup_candidate_data (c := c) (n := n) hγ).2.1 co hco
  have hrc : 0 < co.radius := lt_of_lt_of_le (mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (by exact_mod_cast hd0))) (mom_core_radius_large hd0 c hcore)
  by_contra hcon
  push Not at hcon
  set Ob := oldObstacle c.p (c.st n).labels with hOb
  set e : Vec d := basisVec ⟨0, hd0⟩ with he
  set xp : Vec d := co.center + (3.7 * co.radius) • e with hxp
  set xm : Vec d := co.center - (3.7 * co.radius) • e with hxm
  have h37 : 0 ≤ 3.7 * co.radius := mul_nonneg (by norm_num) hrc.le
  have hnorm : vecEuclideanNorm ((3.7 * co.radius) • e) = 3.7 * co.radius := by
    rw [vecEuclideanNorm_smul, he, vecEuclideanNorm_basisVec, mul_one, abs_of_nonneg h37]
  have hp : vecEuclideanNorm (xp - co.center) = 3.7 * co.radius := by
    rw [hxp, add_sub_cancel_left, hnorm]
  have hm : vecEuclideanNorm (xm - co.center) = 3.7 * co.radius := by
    rw [hxm, sub_sub_cancel_left, vecEuclideanNorm_neg, hnorm]
  have hsub : {x : Vec d | vecEuclideanNorm (x - co.center) = 3.7 * co.radius} ⊆ Ob :=
    fun x hx => hcon x hx
  have hcomp := (mom_sphere_preconnected (by omega) co.center h37).subset_connectedComponentIn
    (x := xp) hp hsub
  have hann : xp ∈ Ob ∩ (closedEBall co.center (4 * co.radius) \
      eBall co.center (2 * co.radius)) := by
    refine ⟨hsub hp, ?_, ?_⟩
    · change vecEuclideanNorm (xp - co.center) ≤ 4 * co.radius
      linarith only [hp, hrc]
    · change ¬ vecEuclideanNorm (xp - co.center) < 2 * co.radius
      linarith only [hp, hrc]
  have hT3 := hγ.2.2.2.2.2 co hco xp hann xp (hcomp hp) xm (hcomp hm)
  have hdiam : vecEuclideanNorm (xp - xm) = 7.4 * co.radius := by
    have h : xp - xm = (2 : ℝ) • ((3.7 * co.radius) • e) := by
      rw [hxp, hxm, two_smul]; abel
    rw [h, vecEuclideanNorm_smul, hnorm, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have h1 : min (gammaStar c.p.S)
      (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) * co.radius ≤ 1 * co.radius :=
    mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (mom_gammaStar_le_one c.p.S)) hrc.le
  linarith only [hT3, hdiam, h1, hrc]

/-- The anchor lies outside every ball `B̄_{3.5 r}` of the cores of the group: the cores are
`6`-separated (Section 14). -/
theorem mom_anchor_off_cores (hd : 0 < d) (c : RepairCtx d) {n : ℕ} {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) {co : CoreBall d} (hco : co ∈ groupCores γ) {xA : Vec d}
    (hx : vecEuclideanNorm (xA - co.center) = 3.7 * co.radius) {co' : CoreBall d}
    (hco' : co' ∈ groupCores γ) : xA ∉ closedEBall co'.center (3.5 * co'.radius) := by
  intro hmem
  change vecEuclideanNorm (xA - co'.center) ≤ 3.5 * co'.radius at hmem
  have hdata := (contactGroup_candidate_data (c := c) (n := n) hγ).2.1
  have hrad (q : CoreBall d) (hq : q ∈ groupCores γ) : 0 < q.radius :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast hd)))
      (mom_core_radius_large hd c (hdata q hq))
  have h1 := hrad co hco
  have h2 := hrad co' hco'
  by_cases he : co' = co
  · subst he
    linarith only [hmem, hx, h1]
  · have hsep := mom_cores_isolated c (c.activeAfter n) n (hdata co hco) (hdata co' hco')
      (Ne.symm he)
    change ¬ vecEuclideanNorm (co.center - co'.center) ≤ 6 * (co.radius + co'.radius) at hsep
    have htri := norm_sub_triangle co.center xA co'.center
    rw [vecEuclideanNorm_sub_comm co.center xA] at htri
    exact hsep (by linarith only [htri, hmem, hx, h1, h2])

/-- The anchor lies in no other repair ball of date `b` (Section 14). -/
theorem mom_anchor_off_groups (c : RepairCtx d) {n : ℕ} {γ γ' : GroupBall d}
    (hγ : γ ∈ c.admitted n) (hγ' : γ' ∈ c.admitted n) (hne : γ' ≠ γ) {x : Vec d}
    (hx : x ∈ repairBall γ) : x ∉ repairBall γ' := fun hx' =>
  disjoint_left.mp (c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ'.2.1 hγ.2.1 hne)
    hx' hx

end IsotropicDrift.Construction

end
