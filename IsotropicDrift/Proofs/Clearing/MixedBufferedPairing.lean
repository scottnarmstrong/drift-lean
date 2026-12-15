/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.SourcePairing
public import IsotropicDrift.Foundations.Extension.Density
import IsotropicDrift.Proofs.Clearing.SupportedDensity
import PDEFoundation.Sobolev.Trace.Density.Glue
import PDEFoundation.Sobolev.Trace.Smooth.PullbackBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local wall testing with two exponents

The annular weak identity (Section 8 of an earlier version). The artificial
boundary lies outside the support of the localized test.
-/

public section

open Set MeasureTheory PDE Filter Metric
open scoped Topology ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations

variable {n : ℕ}

/-- Restricting to an open read window preserves inward translations
at physical walls in its interior. -/
private theorem exists_inward_direction_inter_window
    {E U : Set (Vec (n + 1))} (hE : IsOpen E) (hU : IsOpen U)
    {x : Vec (n + 1)} (hx : x ∈ U ∩ frontier (U ∩ E))
    (hin : ∀ x ∈ U ∩ frontier E, ∃ (O : Set (Vec (n + 1))) (e : Vec (n + 1)) (δ : ℝ),
      IsOpen O ∧ x ∈ O ∧ 0 < δ ∧
      ∀ y ∈ closure E ∩ O, ∀ t : ℝ, 0 < t → t < δ → y + t • e ∈ E) :
    ∃ (O : Set (Vec (n + 1))) (e : Vec (n + 1)) (δ : ℝ),
      IsOpen O ∧ x ∈ O ∧ 0 < δ ∧
      ∀ y ∈ closure (U ∩ E) ∩ O, ∀ t : ℝ, 0 < t → t < δ → y + t • e ∈ U ∩ E := by
  rw [(hU.inter hE).frontier_eq] at hx
  have hcl : closure (U ∩ E) ⊆ closure E := closure_mono inter_subset_right
  have hxE : x ∈ frontier E := by
    rw [hE.frontier_eq]
    exact ⟨hcl hx.2.1, fun h => hx.2.2 ⟨hx.1, h⟩⟩
  obtain ⟨O, e, δ, hO, hxO, hδ, hd⟩ := hin x ⟨hx.1, hxE⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp (hU.inter hO) x ⟨hx.1, hxO⟩
  have hEpos : 0 < ‖e‖ + 1 := by positivity
  let a := r / (2 * (‖e‖ + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨ball x (r / 2), e, min δ a, isOpen_ball,
    mem_ball_self (half_pos hr), lt_min hδ ha, ?_⟩
  intro y hy t ht htδ
  have hy' := mem_ball.mp hy.2
  have hyO : y ∈ U ∩ O := hrO (mem_ball.mpr (by linarith only [hy', hr]))
  have ht' : t < a := htδ.trans_le (min_le_right _ _)
  have hta : t * (2 * (‖e‖ + 1)) < r := (lt_div_iff₀ (by positivity)).mp ht'
  have htE : t * ‖e‖ < r / 2 := by linarith only [hta, ht]
  have hmove : dist (y + t • e) y = t * ‖e‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  have htri := dist_triangle (y + t • e) y x
  rw [hmove] at htri
  exact ⟨(hrO (mem_ball.mpr (by linarith only [htri, htE, hy']))).1,
    hd y ⟨hcl hy.1, hyO.2⟩ t ht (htδ.trans_le (min_le_left _ _))⟩

/-- The ambient identity gives all Sobolev wall tests at the conjugate
exponent using the physical charts in the interior of the read window. -/
theorem integral_vecDot_grad_eq_of_ambient_negDiv_mixed_charts
    {U E B : Set (Vec (n + 1))} (hU : IsOpen U) (hE : IsOpen E)
    (hb : Bornology.IsBounded U) (hin : Extension.HasLocalInwardDirections E)
    {h s a b : ℝ} (hh : h.HolderConjugate s) (hab : a.HolderConjugate b)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hEmbedding : ∀ w : W1pFunction (U ∩ E) (ENNReal.ofReal s),
      MemLpOn B (ENNReal.ofReal b) w.toFun ∧
      eLpNormOn B (ENNReal.ofReal b) w.toFun ≤ C * w1pNorm (U ∩ E) s w)
    {J : Vec (n + 1) → Vec (n + 1)} {g : Vec (n + 1) → ℝ}
    (hJs : tsupport J ⊆ U) (hgs : tsupport g ⊆ U)
    (hJ : GradMemLpOn (U ∩ E) (ENNReal.ofReal h) J)
    (hg : MemLpOn B (ENNReal.ofReal a) g)
    (hJzero : ∀ᵐ x ∂volume, x ∉ U ∩ E → J x = 0)
    (hgzero : ∀ᵐ x ∂volume, x ∉ B → g x = 0)
    (hdiv : DeRham.has_divergence J (-g)) (u : W1pFunction (U ∩ E) (ENNReal.ofReal s)) :
    (∫ x in U ∩ E, vecDot (J x) (u.grad x)) = ∫ x in B, g x * u x := by
  let V := U ∩ E
  have hV : IsOpen V := hU.inter hE
  have hbV : Bornology.IsBounded V := hb.subset inter_subset_left
  have hcompact : IsCompact (tsupport J ∪ tsupport g) :=
    hb.isCompact_closure.of_isClosed_subset (isClosed_closure.union isClosed_closure)
      ((union_subset hJs hgs).trans subset_closure)
  obtain ⟨χ, hχ, hχc, hχU, hχone⟩ :=
    TraceLane.exists_cutoff_near_compact hcompact hU (union_subset hJs hgs)
  let : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.2 hh.symm.lt.le⟩
  let v := u.mulContDiffHasCompactSupport hχ hχc
  have hv (x : Vec (n + 1)) (_ : x ∈ V) (hx : x ∉ tsupport χ) :
      v.toFun x = 0 ∧ v.grad x = 0 := by
    have hD : classicalGradient χ x = 0 := funext fun i =>
      TraceLane.fderiv_eq_zero_of_notMem_tsupport hx i
    simp only [v, W1pFunction.mulContDiffHasCompactSupport_toFun,
      W1pFunction.mulContDiffHasCompactSupport_grad, image_eq_zero_of_notMem_tsupport hx,
      hD, zero_mul, zero_smul, smul_zero, add_zero, true_and]
  have hIn (x : Vec (n + 1)) (hx : x ∈ tsupport χ ∩ frontier V) :=
    exists_inward_direction_inter_window hE hU ⟨hχU hx.1, hx.2⟩
      (fun x hx => hin x hx.2)
  have hε (k : ℕ) : 0 < ((k : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  choose φ hφ hφc hclose using fun k : ℕ =>
    exists_compact_smooth_approx_of_supported_inward_directions hV hbV hχc.isCompact hIn
      hh.symm.lt.le v hv (hε k)
  have hnorm : Tendsto (fun k => w1pPairNorm V s (φ k - v.toFun) (classicalGradient (φ k) - v.grad))
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) fun k => (hclose k).le
  have hvanish : Tendsto (fun k => C * w1pPairNorm V s (φ k - v.toFun)
        (classicalGradient (φ k) - v.grad)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hnorm (Or.inr hC.ne)
  have hval : Tendsto (fun k => eLpNorm (φ k - v.toFun) (ENNReal.ofReal b) (volumeOn B))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvanish (fun _ => bot_le)
    intro k
    let wk := W1pFunction.ofContDiff hV ((hφ k).of_le (by norm_num)) (hφc k) (ENNReal.ofReal s) - v
    exact (hEmbedding wk).2
  have hpair := integral_vecDot_grad_eq_of_ambient_negDiv_of_source_approx hh hab
    hJ hg hJzero hgzero hdiv v (hEmbedding v).1 hφ hφc hnorm hval
  have he (x : Vec (n + 1)) (hx : x ∈ tsupport J ∪ tsupport g) :
      v.toFun x = u.toFun x ∧ v.grad x = u.grad x := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := hχone x hx
    have hD : classicalGradient χ x = 0 := by
      funext i
      rw [classicalGradient_apply, he.fderiv_eq, fderiv_const_apply]
      rfl
    simp only [v, W1pFunction.mulContDiffHasCompactSupport_toFun,
      W1pFunction.mulContDiffHasCompactSupport_grad, he.self_of_nhds,
      hD, one_mul, one_smul, smul_zero, add_zero, true_and]
  change (∫ x in V, vecDot (J x) (u.grad x)) = ∫ x in B, g x * u x
  calc
    _ = ∫ x in V, vecDot (J x) (v.grad x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change vecDot (J x) (u.grad x) = vecDot (J x) (v.grad x)
        by_cases hx : x ∈ tsupport J
        · rw [(he x (Or.inl hx)).2]
        · rw [image_eq_zero_of_notMem_tsupport hx]
          simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    _ = ∫ x in B, g x * v.toFun x := hpair
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change g x * v.toFun x = g x * u.toFun x
        by_cases hx : x ∈ tsupport g
        · rw [(he x (Or.inr hx)).1]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

end IsotropicDrift.Construction
