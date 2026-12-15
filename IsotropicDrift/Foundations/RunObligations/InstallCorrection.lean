/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RunObligations.InstallSobolev
import IsotropicDrift.Foundations.PoincareForms.Morrey
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import PDEFoundation.Sobolev.W1p.Mean
import PDEFoundation.Sobolev.Ch4.Lipschitz

/-! # Individual installation corrections (Section 13) -/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

private theorem isClosed_closedEBall (x : Vec d) (r : ℝ) : IsClosed (closedEBall x r) :=
  isClosed_Iic.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

private theorem isOpen_eBall (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
    |>.isOpen_preimage _ isOpen_Iio

private theorem continuous_quotientDistBalls (F : Set (Vec d × ℝ)) (z : Vec d) :
    Continuous (fun x => quotientDistBalls F x z) := by
  classical
  have hle (x y : Vec d) : quotientDistBalls F x z ≤
      vecEuclideanNorm (x - y) + quotientDistBalls F y z := by
    apply (quotientDistBalls_le_prefix F x y z).trans
    rw [vecEuclideanNorm_sub_comm x y]
    split_ifs
    · exact add_le_add_left (vecEuclideanNorm_nonneg _) _
    · exact le_rfl
  have hLip : Ch4Infra.EucLip 1 (fun x => quotientDistBalls F x z) := by
    intro x y
    rw [one_mul, abs_le]
    have hxy := hle x y
    have hyx := hle y x
    rw [vecEuclideanNorm_sub_comm y x] at hyx
    constructor <;> linarith only [hxy, hyx]
  exact hLip.continuous zero_le_one

private theorem RepairCtx.continuous_install_zeta (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) :
    Continuous (c.zeta n γ) := by
  unfold RepairCtx.zeta distN quotientDist
  exact continuous_const.min
    (((continuous_const.sub (continuous_quotientDistBalls _ _)).max continuous_const).div_const _)

private theorem install_cutoff_product {U : Set (Vec d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hp : 2 ≤ p)
    (ζ f : W1pFunction U p) (hζ : ContinuousOn ζ.toFun (closure U))
    (hf : ContinuousOn f.toFun (closure U)) (hs : tsupport ζ.toFun ⊆ U) :
    ∃ v : W1pFunction univ p, Continuous v.toFun ∧ support v.grad ⊆ U ∧
      v.toFun = fun x => ζ.toFun x * f.toFun x := by
  let q := installSobolevProduct hU hUc hp ζ f hζ hf
  have hq : q.toFun = fun x => ζ.toFun x * f.toFun x :=
    installSobolevProduct_toFun hU hUc hp ζ f hζ hf
  have hqs : tsupport q.toFun ⊆ U := by
    rw [hq]
    exact (tsupport_mul_subset_left (f := ζ.toFun) (g := f.toFun)).trans hs
  let v := Gluing.extendByZero isOpen_univ hU (subset_univ _) q (installRelativeZeroTrace hqs)
  have hv : v.toFun = U.indicator q.toFun := Gluing.extendByZero_toFun ..
  have hvD : v.grad = U.indicator q.grad := Gluing.extendByZero_grad ..
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hv]
    exact continuous_indicator_of_tsupport_subset hU (hq ▸ (hζ.mul hf).mono subset_closure) hqs
  · rw [hvD]
    exact support_indicator_subset
  · rw [hv, ← hq]
    ext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun ht => hx (hqs ht))]

private theorem cutoff_bounds (γ : GroupBall d) (hr : 0 < γ.radius) :
    let U := eBall γ.center (1.495 * γ.radius)
    IsOpen U ∧ IsCompact (closure U) ∧
    closure U ⊆ eBall γ.center (1.50 * γ.radius) ∧
    closure U ⊆ repairBall γ ∧ closedEBall γ.center (1.49 * γ.radius) ⊆ U := by
  dsimp only
  have hcl : closure (eBall γ.center (1.495 * γ.radius)) ⊆
      closedEBall γ.center (1.495 * γ.radius) :=
    closure_minimal (fun x hx => show vecEuclideanNorm (x - γ.center) ≤ _ from
      le_of_lt (show vecEuclideanNorm (x - γ.center) < _ from hx)) (isClosed_closedEBall _ _)
  have hK : IsCompact (closedEBall γ.center (1.495 * γ.radius)) := by
    apply Metric.isCompact_of_isClosed_isBounded (isClosed_closedEBall _ _)
    apply (Metric.isBounded_closedBall (x := γ.center) (r := 1.495 * γ.radius)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm (x - γ.center)).trans hx
  refine ⟨isOpen_eBall _ _, hK.of_isClosed_subset isClosed_closure hcl, ?_, ?_, ?_⟩
  · intro x hx
    have h := hcl hx
    change vecEuclideanNorm (x - γ.center) ≤ 1.495 * γ.radius at h
    change vecEuclideanNorm (x - γ.center) < 1.50 * γ.radius
    linarith only [h, hr]
  · intro x hx
    have h := hcl hx
    change vecEuclideanNorm (x - γ.center) ≤ 1.495 * γ.radius at h
    change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
    linarith only [h, hr]
  · intro x hx
    change vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius at hx
    change vecEuclideanNorm (x - γ.center) < 1.495 * γ.radius
    linarith only [hx, hr]

/-- The zero-extended scalar correction `ζ ((u-1)a + b)`, where `a` is an incoming
component and `b` is zero or one continuous entry of the sweep primitive
(Section 13). -/
theorem RepairCtx.exists_install_correction (c : RepairCtx d) (n : ℕ) (γ : GroupBall d)
    (hd : 0 < d) (hr : 0 < γ.radius) {w : InstallWitness d}
    (hw : c.IsWitness n γ w)
    (hs : tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius))
    {a b : Vec d → ℝ} {Da Db : Vec d → Vec d}
    (ha : Continuous a) (hDa : HasWeakGradientOn univ a Da)
    (hDaLp : ∀ K : Set (Vec d), Bornology.IsBounded K →
      GradMemLpOn K (2 * d : ℕ) Da)
    (hb : ContinuousOn b (eBall γ.center (1.50 * γ.radius)))
    (hDb : HasWeakGradientOn (eBall γ.center (1.50 * γ.radius)) b Db)
    (hDbLp : GradMemLpOn (eBall γ.center (1.50 * γ.radius)) (2 * d : ℕ) Db) :
    ∃ v : W1pFunction univ (2 * d : ℕ), Continuous v.toFun ∧
      support v.grad ⊆ repairBall γ ∧
      v.toFun = fun x => c.zeta n γ x * ((w.u x - 1) * a x + b x) := by
  let U := eBall γ.center (1.495 * γ.radius)
  obtain ⟨hU, hUc, hUB, hUW, hKU⟩ := cutoff_bounds γ hr
  have hUB' : U ⊆ eBall γ.center (1.50 * γ.radius) := subset_closure.trans hUB
  have hp : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  let : Fact ((1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨one_le_two.trans hp⟩
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact
      (measure_mono subset_closure).trans_lt hUc.measure_lt_top⟩
  have hz := c.continuous_install_zeta n γ
  let ζ := installSobolevOn (p := (2 * d : ℕ)) hUc hz.continuousOn
    (hw.2.2.2.2.restrict hU (subset_univ _)) (fun i =>
      ((hw.2.2.2.1 i).mono_measure (Measure.restrict_mono_set volume (subset_univ _)))
        |>.mono_exponent le_top)
  let u := installSobolevOn hUc (hw.2.1.mono hUW)
    (hw.2.2.1.2.1.restrict hU (subset_closure.trans hUW))
    (fun i => (hw.2.2.1.2.2 _ hUc hUW i).mono_measure
      (Measure.restrict_mono_set volume subset_closure))
  let aU := installSobolevOn hUc ha.continuousOn (hDa.restrict hU (subset_univ _))
    (hDaLp U (hUc.isBounded.subset subset_closure))
  let bU := installSobolevOn hUc (hb.mono hUB) (hDb.restrict hU hUB') (fun i =>
    (hDbLp i).mono_measure (Measure.restrict_mono_set volume hUB'))
  have eζ : ζ.toFun = c.zeta n γ := installSobolevOn_toFun ..
  have eu : u.toFun = w.u := installSobolevOn_toFun ..
  have ea : aU.toFun = a := installSobolevOn_toFun ..
  have eb : bU.toFun = b := installSobolevOn_toFun ..
  let u₀ := u - W1pFunction.const (U := U) (p := (2 * d : ℕ)) 1
  have hu₀ : u₀.toFun = fun x => w.u x - 1 := by
    rw [W1pFunction.sub_toFun]
    exact funext fun x => congrArg₂ (· - ·) (congrFun eu x)
      (W1pFunction.const_apply (U := U) (p := (2 * d : ℕ)) 1 x)
  have hζ : ContinuousOn ζ.toFun (closure U) := eζ ▸ hz.continuousOn
  have hu : ContinuousOn u₀.toFun (closure U) := hu₀ ▸ ((hw.2.1.mono hUW).sub continuousOn_const)
  have haU : ContinuousOn aU.toFun (closure U) := ea ▸ ha.continuousOn
  have hbU : ContinuousOn bU.toFun (closure U) := eb ▸ hb.mono hUB
  let m := installSobolevProduct hU hUc hp u₀ aU hu haU
  have hm : m.toFun = fun x => u₀.toFun x * aU.toFun x :=
    installSobolevProduct_toFun hU hUc hp u₀ aU hu haU
  have hf : ContinuousOn (m + bU).toFun (closure U) := by
    rw [W1pFunction.add_toFun, hm]
    exact (hu.mul haU).add hbU
  have hsU : tsupport ζ.toFun ⊆ U := by
    rw [eζ]
    exact hs.trans hKU
  obtain ⟨v, hv, hvD, hvf⟩ := install_cutoff_product hU hUc hp ζ (m + bU) hζ hf hsU
  refine ⟨v, hv, hvD.trans (subset_closure.trans hUW), ?_⟩
  simpa only [eζ, W1pFunction.add_toFun, hm, hu₀, ea, eb] using hvf

/-- Morrey supplies continuous scalar representatives for each entry of the inward
sweep primitive on the installation ball (Section 13). -/
theorem exists_install_continuous_primitive (hd : 2 ≤ d) {x : Vec d} {R : ℝ} (hR : 0 < R)
    {P : Vec d → Mat d} {DP : Fin d → Fin d → Vec d → Vec d}
    (hP : IsW1pMat (2 * d : ℕ) (eBall x R) P DP) (i j : Fin d) :
    ∃ b : Vec d → ℝ,
      b =ᵐ[volume.restrict (eBall x R)] (fun y => P y i j) ∧
      ContinuousOn b (eBall x R) ∧ HasWeakGradientOn (eBall x R) b (DP i j) := by
  have he := HarnackCore.eBall_eq_euclideanBall x hR
  have hp : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ENNReal.ofReal_natCast]
  obtain ⟨_, _, hm⟩ := PoincareForms.exists_morrey_ball_two_mul hd
  rw [hp] at hm
  let w : W1pFunction (euclideanBall x R) (2 * d : ℕ) :=
    ⟨fun y => P y i j, DP i j, he ▸ hP.1 i j, he ▸ hP.2.2 i j, he ▸ hP.2.1 i j⟩
  obtain ⟨b, hb, hbc, _⟩ := hm x R hR w
  rw [he]
  exact ⟨b, hb, hbc, Gluing.hasWeakGradientOn_congr w.hasWeakGradient hb.symm EventuallyEq.rfl⟩

end IsotropicDrift.Construction
