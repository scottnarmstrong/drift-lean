/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StageGeometry
public import IsotropicDrift.Proofs.Excess.NearIdentity
import IsotropicDrift.Proofs.Excess.InstalledFacts
import IsotropicDrift.Proofs.Excess.CoefficientData
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.LABlocks.OpNorm

/-! # The fields of the stages `n` and `n + 1` (Section 12) -/

public section

open MeasureTheory Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B cNext : ℝ}

/-- The old hierarchy is the part of the new one of generation at most `n`. -/
theorem StageData.upTo_labels (D : StageData p kit P X run ω n z Cu CI) :
    upTo (run.state (n + 1) ω).labels n = (run.state n ω).labels := by
  rw [D.step_labels le_rfl]
  exact (RepairCtx.ofRun p (good p kit run) run ω).upTo_nextLabels n
    (D.admissible_at (Nat.le_succ n)).1

/-- `𝒰_n ⊆ 𝒲_4 ⊆ 𝒰_{n+1}` (Section 12). -/
theorem StageData.removed_chain (D : StageData p kit P X run ω n z Cu CI)
    (hG : GeometryFacts p.S) :
    removedSet p n (run.state n ω).labels ⊆ dilatedSet p n (run.state n ω).labels 4 ∧
      dilatedSet p n (run.state n ω).labels 4 ⊆
        removedSet p (n + 1) (run.state (n + 1) ω).labels := by
  set H := (run.state (n + 1) ω).labels with hH
  have hup := D.upTo_labels
  rw [← hH] at hup
  have hrem : removedBalls (run.state n ω).labels n = removedBalls H n := by
    rw [← hup, ← removedBalls_upTo]
  have h4 : wSet n (run.state n ω).labels 4 = wSet n H 4 := by
    have h : wBalls n (run.state n ω).labels 4 = wBalls n H 4 := by
      unfold wBalls enlargementPhases
      rw [hrem]
      simp only [Matrix.cons_val]
    exact congrArg ballsUnion h
  have hchain := hG.chain n H D.admissible
  have h04 : wSet n H 0 ⊆ wSet n H 4 :=
    (hchain 0).trans ((hchain 1).trans ((hchain 2).trans (hchain 3)))
  have h47 : wSet n H 4 ⊆ wSet n H 7 :=
    (hchain 4).trans ((hchain 5).trans (hchain 6))
  rw [dilatedSet_eq_wSet, h4]
  refine ⟨?_, h47⟩
  change ballsUnion (removedBalls (run.state n ω).labels n) ⊆ wSet n H 4
  rw [hrem]
  exact h04

/-- Section 12: the installed fields in terms of the updated ones. -/
theorem StageData.exists_witness (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d) :
    ∃ w : GroupBall d → InstallWitness d,
      (∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
        (RepairCtx.ofRun p (good p kit run) run ω).IsWitness n γ (w γ)) ∧
      (∀ x, (run.state (n + 1) ω).fields.rho x =
        (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x * (run.upd n ω).rho x) ∧
      (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
      (∀ x, IsSkew ((run.state (n + 1) ω).fields.h x)) ∧
      (∀ᵐ x ∂volume, (run.state (n + 1) ω).fields.h x =
        (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x • (run.upd n ω).h x +
          (RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x) ∧
      ∀ᵐ x ∂volume, (run.state (n + 1) ω).coeff ω x =
        (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x •
            gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x -
          (RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x := by
  have hrho : ∀ x, 0 < (run.upd n ω).rho x := by
    intro x
    have h0 := ((D.ind n le_rfl).h3 ω D.realize).2.2.1 x
    have h := mul_pos (D.upd_pos x) h0
    rwa [div_mul_cancel₀ _ h0.ne'] at h
  obtain ⟨w, hw, h1, h2, h3, h5, h4⟩ := exists_installed_facts
    (RepairCtx.ofRun p (good p kit run) run ω) kit n (by omega)
    (D.isRun.step n (Nat.lt_succ_self n) ω D.realize).2.2.2
    (D.isRun.upd_representative n (Nat.lt_succ_self n) ω)
    (fun γ hγ => (D.cut γ hγ).1) (fun γ hγ w hw => (D.unit γ hγ w hw).1) hrho D.upd_skew
    D.sweep_skew
  exact ⟨w, hw, h1, h2, h3, h5, h4 ω⟩

theorem StageData.skew_state (D : StageData p kit P X run ω n z Cu CI) (x : Vec d) :
    ((run.state n ω).fields.h x)ᵀ = -(run.state n ω).fields.h x :=
  ((D.ind n le_rfl).h3 ω D.realize).2.2.2.1 x

/-- The cube coefficients of both stages are data of `d.cg`. -/
theorem StageData.isCGData (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hLam : 1 ≤ p.Lam) {s : ℕ} (hs : s = n ∨ s = n + 1) (y : Vec d) {R σ : ℝ} (hR : 0 < R)
    (hσ : 0 < σ) :
    IsCGData (cube y R) (cubeCoeff p.K (holes p (run.state s ω).labels) (run.state s ω) ω σ
      (cube y R)) := by
  have hrep := D.isRun.state_representative s (by omega) ω
  have hdata : (∀ x, 0 < (run.state s ω).fields.rho x) ∧
      ∀ x, ((run.state s ω).fields.h x)ᵀ = -(run.state s ω).fields.h x := by
    rcases hs with rfl | rfl
    · exact ⟨((D.ind s le_rfl).h3 ω D.realize).2.2.1, D.skew_state⟩
    · obtain ⟨_, _, _, h1, h2, _⟩ := D.exists_witness hd
      exact ⟨h1, h2⟩
  exact excess_isCGData_cubeCoeff p D.realize hLam _ hrep.1 hrep.2.1 hdata.1
    (Filter.Eventually.of_forall hdata.2) y hR hσ

/-- The conditions on `η` and the scales which make the coefficients near the identity. -/
structure ContrastConstants (p : ConstructionParams d) (A CI : ℝ) : Prop where
  lam : 1 ≤ p.Lam
  contrast : p.Lam ≤ 1 + p.K.cEff ^ 2 / 16
  install : 16 * |CI| / p.K.cEff ≤ A

private theorem abs_sub_one_le_of_off (hd : 3 ≤ d) {h : Mat d} {c s : ℝ}
    (hh : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul h ξ) ≤ (c - s) * vecEuclideanNorm ξ) :
    s ≤ c := by
  let ξ : Vec d := Pi.single ⟨0, by omega⟩ 1
  have hξ : 0 < vecEuclideanNorm ξ := by
    refine (vecEuclideanNorm_nonneg ξ).lt_of_ne' fun h0 => ?_
    have h1 := congrFun (vecEuclideanNorm_eq_zero_iff.mp h0) ⟨0, by omega⟩
    simp [ξ] at h1
  have h := (vecEuclideanNorm_nonneg _).trans (hh ξ)
  have h' := nonneg_of_mul_nonneg_left h hξ
  linarith only [h']

/-- (H3) at stage `n`: off `𝒰_n`, `|ρ_n - 1| ≤ c_eff/2` and `|a_n - Id| ≤ 2 c_eff`. -/
theorem StageData.off_removed (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hC : ContrastConstants p A CI) :
    ∀ᵐ x ∂volume, x ∉ removedSet p n (run.state n ω).labels →
      |(run.state n ω).fields.rho x - 1| ≤ p.K.cEff / 2 ∧
      ∀ ξ : Vec d, vecEuclideanNorm (matVecMul ((run.state n ω).coeff ω x - 1) ξ) ≤
        2 * p.K.cEff * vecEuclideanNorm ξ := by
  have hc := p.K.cEff_pos
  have hc16 := p.K.cEff_le
  have h3 := (D.ind n le_rfl).h3 ω D.realize
  have ha := ae_contrast D.realize hC.lam hc.le hC.contrast (by linarith only [hc16])
  filter_upwards [h3.2.2.2.2, ha] with x hx hax hout
  have h2 : (0 : ℝ) ≤ 2 ^ (-((n : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
  have hB : p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) ≤ p.K.cEff / 2 :=
    mul_le_of_le_one_right (by linarith only [hc]) (by linarith only [h2])
  have hh : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul ((run.state n ω).fields.h x) ξ) ≤
      (p.K.cEff / 2 - |(run.state n ω).fields.rho x - 1|) * vecEuclideanNorm ξ :=
    fun ξ => (hx hout ξ).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hB]) (vecEuclideanNorm_nonneg _))
  have hρ := abs_sub_one_le_of_off hd hh
  refine ⟨hρ, fun ξ => ?_⟩
  have hpos := h3.2.2.1 x
  refine (opNormLe_gauged_sub_one hpos.le hax hh ξ).trans
    (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _))
  have hρ2 : (run.state n ω).fields.rho x ≤ 2 := by
    have := (abs_le.mp hρ).2
    linarith only [this, hc16]
  have h := mul_le_mul_of_nonneg_right hρ2 (show 0 ≤ p.K.cEff / 4 by linarith only [hc])
  linarith only [h, hc]

/-- Section 12: off `𝒰_{n+1}`, `|a_{n+1} - Id| ≤ 2 c_eff`. -/
theorem StageData.off_removed_next (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hC : ContrastConstants p A CI) :
    ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
      ∀ ξ : Vec d, vecEuclideanNorm (matVecMul ((run.state (n + 1) ω).coeff ω x - 1) ξ) ≤
        2 * p.K.cEff * vecEuclideanNorm ξ := by
  have hc := p.K.cEff_pos
  have hc16 := p.K.cEff_le
  have h3 := (D.ind n le_rfl).h3 ω D.realize
  have ha := ae_contrast D.realize hC.lam hc.le hC.contrast (by linarith only [hc16])
  obtain ⟨w, hw, hρ, hρpos, _, hhadd, _⟩ := D.exists_witness hd
  -- the combined factors are small off the removed set
  have hsmall : ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
      |(RepairCtx.ofRun p (good p kit run) run ω).gAll n w x - 1| +
          matOpNorm ((RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x) ≤
        p.K.cEff / 16 := by
    by_cases h8 : 8 ≤ n
    swap
    · refine Filter.Eventually.of_forall fun x _ => ?_
      have hadm : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
          x ∉ repairBall γ := fun γ hγ => by
        have h9 : 9 ≤ n + 1 := hγ.1
        omega
      have hg : (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x = 1 :=
        finprod_mem_eq_one_of_forall_eq_one fun γ hγ => by
          simp only [RepairCtx.gGroup, ite_eq_right (hadm γ hγ)]
      have hh : (RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x = 0 :=
        finsum_mem_eq_zero_of_forall_eq_zero fun γ hγ => by
          have h9 : 9 ≤ n + 1 := hγ.1
          omega
      have h0 : matOpNorm (0 : Mat d) ≤ 0 := by
        refine Real.sSup_le ?_ le_rfl
        rintro _ ⟨v, _, rfl⟩
        change vecEuclideanNorm ((0 : Mat d) *ᵥ v) ≤ 0
        rw [zero_mulVec, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      rw [hg, hh, sub_self, abs_zero, zero_add]
      exact h0.trans (by linarith only [hc])
    · refine ((D.installed_all h8 w hw).2.1).mono fun x hx hout => (hx hout).trans ?_
      have hτ := p.K.tau_pos p.S.one_lt_alpha
      have hA : 16 * |CI| / p.K.cEff ≤ p.S.r n ^ (0.17 * p.K.tau p.α) :=
        scale_const_le hS n hC.install (tau_div_le hd hτ.le (by linarith only [hτ]))
      have hr := scale_r_pos p.S n
      have hp := Real.rpow_pos_of_pos hr (0.17 * p.K.tau p.α)
      rw [Real.rpow_neg hr.le, ← div_eq_mul_inv]
      refine (div_le_iff₀ hp).mpr ?_
      have h1 := (div_le_iff₀ hc).mp hA
      linarith only [h1, le_abs_self CI]
  have hbdd : ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
      |(run.state (n + 1) ω).fields.rho x - 1| ≤ 3 * p.K.cEff / 4 ∧
      ∀ ξ : Vec d, vecEuclideanNorm (matVecMul ((run.state (n + 1) ω).fields.h x) ξ) ≤
        (3 * p.K.cEff / 4 - |(run.state (n + 1) ω).fields.rho x - 1|) *
          vecEuclideanNorm ξ := by
    have hchain := D.removed_chain hG
    filter_upwards [hsmall, hhadd, h3.2.2.2.2, D.upd_off] with x hs hh hgx hoff hout
    have hout4 : x ∉ dilatedSet p n (run.state n ω).labels 4 :=
      fun h => hout (hchain.2 h)
    have hout0 : x ∉ removedSet p n (run.state n ω).labels :=
      fun h => hout4 (hchain.1 h)
    obtain ⟨hu1, hu2⟩ := hoff hout4
    set ρ0 := (run.state n ω).fields.rho x with hρ0
    set ρ' := (run.upd n ω).rho x with hρ'
    set g := (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x with hg
    set H := (RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x with hH
    have hpow : p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ≤
        p.K.cEff / 2 * 2 ^ (-((n : ℝ) + 1)) := by
      have h3 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
        rw [Real.rpow_neg two_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        norm_num
      have h2 : (2 : ℝ) ^ (-((n : ℝ) + 4)) =
          2 ^ (-((n : ℝ) + 1)) * (1 / 8) := by
        rw [show -((n : ℝ) + 4) = -((n : ℝ) + 1) + -3 by ring, Real.rpow_add two_pos, h3]
      rw [h2]
      have h0 : 0 ≤ p.K.cEff * (2 : ℝ) ^ (-((n : ℝ) + 1)) :=
        mul_nonneg hc.le (Real.rpow_nonneg two_pos.le _)
      linarith only [h0]
    have htri : |ρ' - 1| ≤ |ρ' - ρ0| + |ρ0 - 1| := abs_sub_le _ _ _
    -- the updated matrix field
    have hh' : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul ((run.upd n ω).h x) ξ) ≤
        (p.K.cEff / 2 - |ρ' - 1|) * vecEuclideanNorm ξ := by
      intro ξ
      have hsplit : matVecMul ((run.upd n ω).h x) ξ =
          matVecMul ((run.state n ω).fields.h x) ξ +
            matVecMul ((run.upd n ω).h x - (run.state n ω).fields.h x) ξ := by
        change _ *ᵥ ξ = _ *ᵥ ξ + (_ - _) *ᵥ ξ
        rw [sub_mulVec]
        abel
      rw [hsplit]
      refine (vecEuclideanNorm_add_le _ _).trans ?_
      refine (add_le_add (hgx hout0 ξ) (hu2 ξ)).trans ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _)
      rw [mul_sub, mul_one]
      linarith only [hpow, htri]
    have ha' := abs_sub_one_le_of_off hd hh'
    have hρ'2 : ρ' ≤ 2 := by
      have := (abs_le.mp ha').2
      linarith only [this, hc16]
    have hρ'0 : 0 ≤ ρ' := by
      have := (abs_le.mp ha').1
      linarith only [this, hc16]
    have hsum := hs hout
    have hHn := matOpNorm_nonneg' H
    have ht0 := abs_nonneg (g - 1)
    have hρeq : (run.state (n + 1) ω).fields.rho x = g * ρ' := hρ x
    have hρ1 : |g * ρ' - 1| ≤ |ρ' - 1| + 2 * |g - 1| := by
      have h : g * ρ' - 1 = (ρ' - 1) + (g - 1) * ρ' := by ring
      rw [h]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg hρ'0, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hρ'2 ht0
    refine ⟨?_, fun ξ => ?_⟩
    · rw [hρeq]
      linarith only [hρ1, ha', hsum, hHn, ht0, hc]
    have hgabs : |g| ≤ 1 + |g - 1| := by
      have h := abs_sub_abs_le_abs_sub g 1
      rw [abs_one] at h
      linarith only [h]
    have hsplit : matVecMul ((run.state (n + 1) ω).fields.h x) ξ =
        g • matVecMul ((run.upd n ω).h x) ξ + matVecMul H ξ := by
      rw [hh]
      change (g • (run.upd n ω).h x + H) *ᵥ ξ =
        g • ((run.upd n ω).h x *ᵥ ξ) + H *ᵥ ξ
      rw [add_mulVec, smul_mulVec]
    rw [hsplit, hρeq]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    rw [vecEuclideanNorm_smul]
    have hX := vecEuclideanNorm_nonneg ξ
    have h1 : |g| * vecEuclideanNorm (matVecMul ((run.upd n ω).h x) ξ) ≤
        ((p.K.cEff / 2 - |ρ' - 1|) + |g - 1| * (p.K.cEff / 2)) * vecEuclideanNorm ξ := by
      have hle : 0 ≤ p.K.cEff / 2 - |ρ' - 1| := by linarith only [ha']
      refine (mul_le_mul hgabs (hh' ξ) (vecEuclideanNorm_nonneg _)
        (by positivity)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hX
      have h2 := mul_le_mul_of_nonneg_left
        (show p.K.cEff / 2 - |ρ' - 1| ≤ p.K.cEff / 2 by
          linarith only [abs_nonneg (ρ' - 1)]) ht0
      linarith only [h2]
    have h2 := opNormLe_matOpNorm H ξ
    refine (add_le_add h1 h2).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hX
    have h3 : |g - 1| * p.K.cEff ≤ |g - 1| * (1 / 16) :=
      mul_le_mul_of_nonneg_left hc16 ht0
    linarith only [hρ1, h3, hsum, hHn, ht0, hc]

  filter_upwards [hbdd, ha] with x hx hax hout ξ
  obtain ⟨hρx, hhx⟩ := hx hout
  have hpos := hρpos x
  refine (opNormLe_gauged_sub_one hpos.le hax hhx ξ).trans
    (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _))
  have hρ2 : (run.state (n + 1) ω).fields.rho x ≤ 2 := by
    have := (abs_le.mp hρx).2
    linarith only [this, hc16]
  have h := mul_le_mul_of_nonneg_right hρ2 (show 0 ≤ p.K.cEff / 4 by linarith only [hc])
  linarith only [h, hc]

end IsotropicDrift.Construction

end
