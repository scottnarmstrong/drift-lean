/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.RunObligations.InstallNeighborhood
import IsotropicDrift.Foundations.RunObligations.InstallCorrection
import IsotropicDrift.Foundations.RunObligations.InstallFactors
import IsotropicDrift.Proofs.Merge.Repair

/-! # Positivity and skewness of the installed pair (Section 12)

`ρ_{n+1} = g_all ρ'_{n+1}` everywhere and is positive, `h_{n+1}` is skew everywhere, and
`a_{n+1} = g_all a'_{n+1} - h^add_all` a.e. The argument is uniform in the stage: before output nine
there are no admitted groups. -/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isOpen_repairBall' (γ : GroupBall d) : IsOpen (repairBall γ) :=
  (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).isOpen_preimage _
    isOpen_Iio

private theorem closedEBall_subset_repairBall {γ : GroupBall d} (hr : 0 < γ.radius) :
    closedEBall γ.center (1.49 * γ.radius) ⊆ repairBall γ := by
  intro x hx
  change vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius at hx
  change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
  linarith only [hx, hr]

/-- The cutoff takes values in `[0, 1]`. -/
theorem zeta_mem_Icc (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (hr : 0 < γ.radius)
    (x : Vec d) : c.zeta n γ x ∈ Icc (0 : ℝ) 1 := by
  unfold RepairCtx.zeta
  refine ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) ?_), min_le_left _ _⟩
  exact mul_nonneg (by norm_num) hr.le

/-- A group factor `g_γ = 1 + ζ_γ(u_γ - 1)` is positive when `u_γ` is. -/
theorem gGroup_pos (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (hr : 0 < γ.radius)
    (w : InstallWitness d) (hu : ∀ x ∈ repairBall γ, 0 < w.u x) (x : Vec d) :
    0 < c.gGroup n γ w x := by
  by_cases hx : x ∈ repairBall γ
  swap
  · simp only [RepairCtx.gGroup, ite_eq_right hx, zero_lt_one]
  rw [RepairCtx.gGroup, ite_eq_left hx]
  obtain ⟨h0, h1⟩ := zeta_mem_Icc c n hr x
  have hux := hu x hx
  rcases h0.eq_or_lt with h | h
  · rw [← h, zero_mul, add_zero]
    exact zero_lt_one
  · have hp := mul_pos h hux
    linarith only [hp, h1]

/-- `g_γ` lies between `1` and `u_γ`: its distance to `1` is at most `|u_γ - 1|`. -/
theorem abs_gGroup_sub_one_le (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (hr : 0 < γ.radius)
    (w : InstallWitness d) {x : Vec d} (hx : x ∈ repairBall γ) :
    |c.gGroup n γ w x - 1| ≤ |w.u x - 1| := by
  rw [RepairCtx.gGroup, ite_eq_left hx, add_sub_cancel_left, abs_mul]
  obtain ⟨h0, h1⟩ := zeta_mem_Icc c n hr x
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

/-- The data of the installation that the positivity and continuity arguments use. -/
private theorem continuous_gAll_mul (c : RepairCtx d) (kit : Kit d) (n : ℕ) (hd : 0 < d)
    (hF : (c.upd n).IsRepresentative) (w : GroupBall d → InstallWitness d)
    (hw : ∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ))
    (hcut : ∀ γ ∈ c.admitted n,
      tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius)) :
    Continuous (fun x => c.gAll n w x * (c.upd n).rho x) := by
  have hdisj : (c.admitted n).PairwiseDisjoint repairBall := fun _ hγ _ hγ' hne =>
    c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ.2.1 hγ'.2.1 hne
  have hgroup : ∀ γ ∈ c.admitted n,
      Continuous (fun x => c.gGroup n γ (w γ) x * (c.upd n).rho x) := by
    intro γ hγ
    have hr := c.install_radius_pos n hd hγ
    obtain ⟨v, hv, _, hval⟩ := c.exists_install_correction n γ hd hr (hw γ hγ) (hcut γ hγ)
      hF.1 hF.2.2.1 (fun K hK => (hF.2.2.2.2 K hK).1) (b := 0) (Db := 0) continuousOn_const
      HasWeakGradientOn.zero (fun _ => MemLp.zero)
    have heq : (fun x => c.gGroup n γ (w γ) x * (c.upd n).rho x) =
        fun x => (c.upd n).rho x + v.toFun x := by
      funext x
      rw [hval]
      simp only [Pi.zero_apply, add_zero]
      by_cases hx : x ∈ repairBall γ
      · rw [RepairCtx.gGroup, ite_eq_left hx]
        ring
      · have hz : c.zeta n γ x = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (closedEBall_subset_repairBall hr (hcut γ hγ h)))
        rw [RepairCtx.gGroup, ite_eq_right hx, hz]
        ring
    rw [heq]
    exact hF.1.add hv
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨V, hV, hxV, hs⟩ := c.exists_install_neighborhood n hd x
  by_cases hex : ∃ γ ∈ c.admitted n, (V ∩ repairBall γ).Nonempty
  · obtain ⟨γ, hγ, hne⟩ := hex
    refine ((hgroup γ hγ).continuousAt).congr ?_
    filter_upwards [hV.mem_nhds hxV] with y hy
    by_cases hyγ : y ∈ repairBall γ
    · rw [(c.installFactors_on_repairBall kit n w hdisj hγ hyγ).1]
    · have hoff : ∀ γ' ∈ c.admitted n, y ∉ repairBall γ' := by
        intro γ' hγ' hy'
        have : γ' = γ := hs ⟨hγ', y, hy, hy'⟩ ⟨hγ, hne⟩
        exact hyγ (this ▸ hy')
      rw [(c.installFactors_off_repairBalls kit n w hoff).1,
        RepairCtx.gGroup, ite_eq_right hyγ]
  · refine (hF.1.continuousAt).congr ?_
    filter_upwards [hV.mem_nhds hxV] with y hy
    have hoff : ∀ γ' ∈ c.admitted n, y ∉ repairBall γ' :=
      fun γ' hγ' hy' => hex ⟨γ', hγ', y, hy, hy'⟩
    rw [(c.installFactors_off_repairBalls kit n w hoff).1, one_mul]

/-- `g_all` is positive when every unit solution is. -/
theorem gAll_pos (c : RepairCtx d) (kit : Kit d) (n : ℕ) (hd : 0 < d)
    (w : GroupBall d → InstallWitness d)
    (hu : ∀ γ ∈ c.admitted n, ∀ x ∈ repairBall γ, 0 < (w γ).u x) (x : Vec d) :
    0 < c.gAll n w x := by
  have hdisj : (c.admitted n).PairwiseDisjoint repairBall := fun _ hγ _ hγ' hne =>
    c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ.2.1 hγ'.2.1 hne
  by_cases hex : ∃ γ ∈ c.admitted n, x ∈ repairBall γ
  · obtain ⟨γ, hγ, hx⟩ := hex
    rw [(c.installFactors_on_repairBall kit n w hdisj hγ hx).1]
    exact gGroup_pos c n (c.install_radius_pos n hd hγ) (w γ) (hu γ hγ) x
  · have hoff : ∀ γ ∈ c.admitted n, x ∉ repairBall γ := fun γ hγ hx => hex ⟨γ, hγ, hx⟩
    rw [(c.installFactors_off_repairBalls kit n w hoff).1]
    exact zero_lt_one

private theorem isSkew_hAddAll (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d)
    (hP : ∀ γ ∈ c.admitted n, ∀ x ∈ eBall γ.center (1.50 * γ.radius),
      IsSkew (c.pGroup kit n γ (w γ) x)) (x : Vec d) :
    IsSkew (c.hAddAll kit n w x) := by
  have hdisj : (c.admitted n).PairwiseDisjoint repairBall := fun _ hγ _ hγ' hne =>
    c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ.2.1 hγ'.2.1 hne
  by_cases hex : ∃ γ ∈ c.admitted n, x ∈ repairBall γ
  · obtain ⟨γ, hγ, hx⟩ := hex
    rw [(c.installFactors_on_repairBall kit n w hdisj hγ hx).2]
    unfold RepairCtx.haddGroup IsSkew
    split_ifs with h
    · rw [transpose_smul, hP γ hγ x h, smul_neg]
    · rw [transpose_zero, neg_zero]
  · have hoff : ∀ γ ∈ c.admitted n, x ∉ repairBall γ := fun γ hγ hx => hex ⟨γ, hγ, hx⟩
    rw [(c.installFactors_off_repairBalls kit n w hoff).2]
    unfold IsSkew
    rw [transpose_zero, neg_zero]

/-- Section 12. The installed pair at stage `n + 1` is positive and skew everywhere, equals
`g_all ρ'` in its density, and has coefficient `g_all a' - h^add_all` a.e., for the witnesses of
the installation. The inputs are the support of the cutoffs, positivity of the unit solutions,
positivity and skewness of the updated pair, and skewness of the sweep primitives. -/
theorem exists_installed_facts (c : RepairCtx d) (kit : Kit d) (n : ℕ) (hd : 0 < d)
    {next : FieldPair d} (hinstall : c.InstallRel kit n next)
    (hF : (c.upd n).IsRepresentative)
    (hcut : ∀ γ ∈ c.admitted n,
      tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius))
    (hu : ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w → ∀ x ∈ repairBall γ, 0 < w.u x)
    (hrho : ∀ x, 0 < (c.upd n).rho x) (hskew : ∀ x, IsSkew ((c.upd n).h x))
    (hP : ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
      ∀ x ∈ eBall γ.center (1.50 * γ.radius), IsSkew (c.pGroup kit n γ w x)) :
    ∃ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) ∧
      (∀ x, next.rho x = c.gAll n w x * (c.upd n).rho x) ∧
      (∀ x, 0 < next.rho x) ∧ (∀ x, IsSkew (next.h x)) ∧
      (∀ᵐ x ∂volume, next.h x =
        c.gAll n w x • (c.upd n).h x + c.hAddAll kit n w x) ∧
      ∀ ω : Realization d, ∀ᵐ x ∂volume,
        gaugedCoeff ω.a next.rho next.h x =
          c.gAll n w x • gaugedCoeff ω.a (c.upd n).rho (c.upd n).h x -
            c.hAddAll kit n w x := by
  obtain ⟨hrep, w, hw, hρ, hh⟩ := hinstall
  have hcont := continuous_gAll_mul c kit n hd hF w hw hcut
  have heq : next.rho = fun x => c.gAll n w x * (c.upd n).rho x :=
    (hrep.1.ae_eq_iff_eq volume hcont).mp hρ
  have hpos : ∀ x, 0 < next.rho x := by
    intro x
    rw [heq]
    exact mul_pos (gAll_pos c kit n hd w (fun γ hγ => hu γ hγ (w γ) (hw γ hγ)) x) (hrho x)
  have hsk : ∀ᵐ x ∂(volume : Measure (Vec d)), (next.h x)ᵀ = -next.h x := by
    filter_upwards [hh] with x hx
    have h1 := isSkew_hAddAll c kit n w (fun γ hγ => hP γ hγ (w γ) (hw γ hγ)) x
    have h2 := hskew x
    unfold IsSkew at h1 h2
    rw [hx, transpose_add, transpose_smul, h1, h2, smul_neg, neg_add]
  have hsk' : ∀ x, IsSkew (next.h x) := by
    have hT : Continuous (fun x => (next.h x)ᵀ) := hrep.2.1.matrix_transpose
    have h := (hT.ae_eq_iff_eq volume hrep.2.1.neg).mp hsk
    exact fun x => congrFun h x
  refine ⟨w, hw, fun x => congrFun heq x, hpos, hsk', hh, fun ω => ?_⟩
  filter_upwards [hρ, hh] with x h1 h2
  unfold gaugedCoeff
  rw [h1, h2, mul_smul, smul_sub, sub_add_eq_sub_sub]

end IsotropicDrift.Construction

end
