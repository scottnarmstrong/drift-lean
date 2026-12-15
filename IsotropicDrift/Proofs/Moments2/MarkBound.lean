/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Marks
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Probability.Separated
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.InductionStep.EventsLocal
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.Data.Int.Interval

/-!
# Measurability of `J_q` and the mark bound (Section 14)

`J_q`, the indicator that the cell `q` of level `h` is marked, is
`ℱ_{m_h}(x_q + 65 r_h □₀)`-measurable by `l.separated`(i) at the dates `h' ∈ [h-8, h]`, and
`ℙ[J_q = 1] ≤ 9(6r_h)^d max_{h'} q_{h'} ≤ r_h^{-Υδ₁/2}`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The integer sites within `dist_∞ ≤ 2 r_h` of the cell with index `j`: a finite box. -/
@[expose] noncomputable def momNearSites (p : ConstructionParams d) (h : ℕ) (j : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc
    (momCellSite p h j i - (5 * 3 ^ p.S.m h / 2 : ℕ))
    (momCellSite p h j i + (5 * 3 ^ p.S.m h / 2 : ℕ))

/-- The box `momNearSites` consists exactly of the sites with `dist_∞(w, q) ≤ 2 r_h`. -/
theorem mem_momNearSites (p : ConstructionParams d) (h : ℕ) (j w : Fin d → ℤ) :
    w ∈ momNearSites p h j ↔
      dist (latticePoint w) (p.S.r h • latticePoint j) ≤ 5 * p.S.r h / 2 := by
  have hr : 0 < p.S.r h := hierarchy_radius_pos p.S h
  rw [momNearSites, Fintype.mem_piFinset, ← latticePoint_momCellSite,
    dist_pi_le_iff (div_nonneg (mul_nonneg (by norm_num) hr.le) zero_le_two)]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, Real.dist_eq]
  set R : ℕ := 5 * 3 ^ p.S.m h / 2 with hR
  set c : ℤ := momCellSite p h j i with hc
  change _ ↔ |(w i : ℝ) - (c : ℝ)| ≤ 5 * p.S.r h / 2
  have hcast : ((5 * 3 ^ p.S.m h : ℕ) : ℝ) = 5 * p.S.r h := by
    rw [ScaleParameters.r]; push_cast; rfl
  have key : |(w i : ℝ) - (c : ℝ)| ≤ 5 * p.S.r h / 2 ↔ |w i - c| ≤ (R : ℤ) := by
    have e : |(w i : ℝ) - (c : ℝ)| = ((w i - c).natAbs : ℝ) := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [e, ← hcast, le_div_iff₀ two_pos, Int.abs_eq_natAbs, Int.ofNat_le, hR,
      Nat.le_div_iff_mul_le two_pos]
    exact_mod_cast Iff.rfl
  rw [key, abs_le]
  omega

/-- There are at most `(6 r_h)^d` such sites. -/
theorem card_momNearSites_le (p : ConstructionParams d) (h : ℕ) (j : Fin d → ℤ) :
    ((momNearSites p h j).card : ℝ) ≤ (6 * p.S.r h) ^ d := by
  have h1 : 1 ≤ 3 ^ p.S.m h := Nat.one_le_pow _ _ (by norm_num)
  have hc : (momNearSites p h j).card ≤ (6 * 3 ^ p.S.m h) ^ d := by
    rw [momNearSites, Fintype.card_piFinset]
    calc
      _ ≤ ∏ _ : Fin d, 6 * 3 ^ p.S.m h := by
        refine Finset.prod_le_prod fun i _ => ?_
        rw [Int.card_Icc]
        omega
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h' := (Nat.cast_le (α := ℝ)).mpr hc
  rw [ScaleParameters.r]
  exact_mod_cast h'

/-- `J_q = 1` is the finite union of the failure events at the dates `h' ∈ [h-8, h]` and the
nearby sites. -/
theorem momMarked_eq_biUnion (p : ConstructionParams d) (kit : Kit d) (run : Run d) (h : ℕ)
    (j : Fin d → ℤ) :
    {ω | momMarked p kit run h j ω} =
      ⋃ h' ∈ Finset.Icc (h - 8) h, ⋃ w ∈ momNearSites p h j,
        {ω | failure p run h' (good p kit run h') w ω} := by
  have hr : 0 < p.S.r h := hierarchy_radius_pos p.S h
  ext ω
  simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_Icc, exists_prop]
  constructor
  · rintro ⟨h', h1, h2, w, hw, hf⟩
    exact ⟨h', ⟨by omega, h1⟩, w,
      (mem_momNearSites p h j w).mpr ((mom_near_cell_iff hr j _).mp hw), hf⟩
  · rintro ⟨h', ⟨h1, h2⟩, w, hw, hf⟩
    exact ⟨h', h2, by omega, w,
      (mom_near_cell_iff hr j _).mpr ((mem_momNearSites p h j w).mp hw), hf⟩

/-- **Measurability of `J_q`** (Section 14), from `l.separated`(i) at the dates
`h' ∈ [h-8, h]`: `{J_q = 1} ∈ ℱ_{m_h}(x_q + 65 r_h □₀)`. -/
theorem mom_marked_measurable_of_failure (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (h : ℕ) (j : Fin d → ℤ)
    (hF : ∀ h' ≤ h, ∀ w : Fin d → ℤ,
      MeasurableSet[realSigmaOn p.Lam (p.S.m h') (cube (latticePoint w) (60 * p.S.r h'))]
        {ω : RealSpace d p.Lam | failure p run h' (good p kit run h') w ω.1}) :
    MeasurableSet[realSigmaOn p.Lam (p.S.m h)
        (cube (p.S.r h • latticePoint j) (65 * p.S.r h))]
      {ω : RealSpace d p.Lam | momMarked p kit run h j ω.1} := by
  have hr : 0 < p.S.r h := hierarchy_radius_pos p.S h
  have he : {ω : RealSpace d p.Lam | momMarked p kit run h j ω.1} =
      ⋃ h' ∈ Finset.Icc (h - 8) h, ⋃ w ∈ momNearSites p h j,
        {ω : RealSpace d p.Lam | failure p run h' (good p kit run h') w ω.1} := by
    have h0 := congrArg (fun s => (Subtype.val : RealSpace d p.Lam → Realization d) ⁻¹' s)
      (momMarked_eq_biUnion p kit run h j)
    simpa only [preimage_iUnion, preimage_ofPred_eq] using h0
  rw [he]
  refine Finset.measurableSet_biUnion _ fun h' hh' => ?_
  refine Finset.measurableSet_biUnion _ fun w hw => ?_
  have hle := (Finset.mem_Icc.mp hh').2
  have hrr : p.S.r h' ≤ p.S.r h := hierarchy_radius_mono p.S hle
  have hr' : 0 < p.S.r h' := hierarchy_radius_pos p.S h'
  have hm : p.S.m h' ≤ p.S.m h := by
    unfold ScaleParameters.r at hrr
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hrr
  refine realSigmaOn_mono' hm ?_ _ (hF h' hle w)
  have hwd := (mem_momNearSites p h j w).mp hw
  rw [Foundations.PoincareForms.cube_eq_metric_ball _ (mul_pos (by norm_num) hr'),
    Foundations.PoincareForms.cube_eq_metric_ball _ (mul_pos (by norm_num) hr)]
  intro x hx
  rw [Metric.mem_ball] at hx ⊢
  linarith only [dist_triangle x (latticePoint w) (p.S.r h • latticePoint j), hx, hwd, hrr]

/-- The arithmetic of the mark bound: for `h' ∈ [h-8, h]`, the nine dates and `(6r_h)^d` sites
cost `9(6r_h)^d q_{h'} ≤ r_h^{-Υδ₁/2}`. Here `x = m_h`, `y = m_{h'}`, `r = r_h`, `s = r_{h'}`,
`D = d`, `U = Υ`, `δ = δ₁`. -/
private theorem mom_mark_arithmetic {d U : ℕ} {C δ r s x y : ℝ} (hC : 0 ≤ C)
    (hr : 18 * 6 ^ d * (C + 1) ≤ r) (h4 : 4 ≤ r ^ (δ / 100))
    (hU : 148 * (d : ℝ) ≤ U * δ) (hUδ : 100 ≤ U * δ)
    (hxr : r = (3 : ℝ) ^ x) (hys : s = (3 : ℝ) ^ y) (hxy : x ≤ 1.33 * y)
    (hx : 8 * ((d : ℝ) + U * δ / 2 + 1) * Real.log 3 ≤ x) :
    9 * (6 * r) ^ d * (Real.exp (-(y ^ 2)) + C * 2 ^ U * s ^ ((d : ℝ) - U * δ)) ≤
      r ^ (-((U : ℝ) * δ / 2)) := by
  have h6 : (1 : ℝ) ≤ 6 ^ d := one_le_pow₀ (by norm_num)
  have h18 : 18 * 6 ^ d ≤ r := le_trans (le_mul_of_one_le_right (by positivity)
    (by linarith only [hC])) hr
  have hr1 : 1 ≤ r := le_trans (by linarith only [h6]) h18
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hs0 : 0 < s := hys ▸ Real.rpow_pos_of_pos three_pos _
  set E : ℝ := (d : ℝ) + U * δ / 2 + 1 with hE
  have hE0 : 0 < E := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hE]; linarith only [this, hUδ]
  have hx0 : 0 ≤ x := le_trans (mul_nonneg (mul_nonneg (by norm_num) hE0.le) hlog3.le) hx
  have hsix : (6 * r) ^ d = 6 ^ d * r ^ (d : ℝ) := by
    rw [mul_pow, Real.rpow_natCast]
  have hpow (a : ℝ) : 0 < r ^ a := Real.rpow_pos_of_pos hr0 a
  -- the Gaussian term
  have hgauss : 18 * 6 ^ d * r ^ (d : ℝ) * Real.exp (-(y ^ 2)) ≤
      r ^ (-((U : ℝ) * δ / 2)) := by
    have hstep : 18 * 6 ^ d * r ^ (d : ℝ) * r ^ ((U : ℝ) * δ / 2) ≤ r ^ E := by
      have h1 : r ^ E = r * (r ^ (d : ℝ) * r ^ ((U : ℝ) * δ / 2)) := by
        rw [hE, show (d : ℝ) + U * δ / 2 + 1 = 1 + (d + U * δ / 2) by ring,
          Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_one]
      rw [h1, mul_assoc]
      exact mul_le_mul_of_nonneg_right h18 (mul_pos (hpow _) (hpow _)).le
    have hexp : r ^ E ≤ Real.exp (y ^ 2) := by
      rw [hxr, ← Real.rpow_mul three_pos.le, Real.rpow_def_of_pos three_pos]
      refine Real.exp_le_exp.mpr ?_
      have hxy2 : x ^ 2 ≤ (1.33 * y) ^ 2 := pow_le_pow_left₀ hx0 hxy 2
      have h8 := mul_le_mul_of_nonneg_right hx hx0
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith only [hxy2, h8, hy2]
    rw [Real.rpow_neg hr0.le, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div, le_div_iff₀ (hpow _)]
    exact hstep.trans hexp
  -- the excursion term
  have hexc : 18 * 6 ^ d * r ^ (d : ℝ) * (C * 2 ^ U * s ^ ((d : ℝ) - U * δ)) ≤
      r ^ (-((U : ℝ) * δ / 2)) := by
    have hneg : (d : ℝ) - U * δ ≤ 0 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith only [hU, this]
    have hsr : s ^ ((d : ℝ) - U * δ) ≤ r ^ (((d : ℝ) - U * δ) / 1.33) := by
      rw [hxr, hys, ← Real.rpow_mul three_pos.le, ← Real.rpow_mul three_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h := mul_le_mul_of_nonpos_right
        (show x / 1.33 ≤ y by rw [div_le_iff₀ (by norm_num)]; linarith only [hxy]) hneg
      calc y * ((d : ℝ) - U * δ) ≤ x / 1.33 * ((d : ℝ) - U * δ) := h
        _ = x * (((d : ℝ) - U * δ) / 1.33) := by ring
    have h2U : (2 : ℝ) ^ U ≤ r ^ ((U : ℝ) * δ / 100) := by
      have h := pow_le_pow_left₀ zero_le_two (le_trans (by norm_num : (2 : ℝ) ≤ 4) h4) U
      rw [← Real.rpow_natCast (r ^ (δ / 100)), ← Real.rpow_mul hr0.le] at h
      rwa [show (U : ℝ) * δ / 100 = δ / 100 * U by ring]
    have hconst : 18 * 6 ^ d * C ≤ r ^ ((U : ℝ) * δ / 100) := by
      have h1 : 18 * 6 ^ d * C ≤ r := le_trans
        (mul_le_mul_of_nonneg_left (by linarith only) (by positivity)) hr
      refine h1.trans ?_
      have h := Real.rpow_le_rpow_of_exponent_le hr1
        (show (1 : ℝ) ≤ U * δ / 100 by linarith only [hUδ])
      rwa [Real.rpow_one] at h
    calc
      _ = (18 * 6 ^ d * C) * 2 ^ U * r ^ (d : ℝ) * s ^ ((d : ℝ) - U * δ) := by ring
      _ ≤ r ^ ((U : ℝ) * δ / 100) * r ^ ((U : ℝ) * δ / 100) * r ^ (d : ℝ) *
            r ^ (((d : ℝ) - U * δ) / 1.33) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hconst h2U
          (pow_nonneg zero_le_two _) (hpow _).le) (hpow _).le) hsr
          (Real.rpow_nonneg hs0.le _) ?_
        exact (mul_pos (mul_pos (hpow _) (hpow _)) (hpow _)).le
      _ = r ^ ((U : ℝ) * δ / 100 + U * δ / 100 + d + ((d : ℝ) - U * δ) / 1.33) := by
        rw [Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_add hr0]
      _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
        have e : ((d : ℝ) - U * δ) / 1.33 = (d - U * δ) * (100 / 133) := by ring
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        rw [e]
        linarith only [hU, this, hUδ]
  rw [hsix]
  calc
    _ = (18 * 6 ^ d * r ^ (d : ℝ) * Real.exp (-(y ^ 2)) +
          18 * 6 ^ d * r ^ (d : ℝ) * (C * 2 ^ U * s ^ ((d : ℝ) - U * δ))) / 2 := by ring
    _ ≤ (r ^ (-((U : ℝ) * δ / 2)) + r ^ (-((U : ℝ) * δ / 2))) / 2 :=
      div_le_div_of_nonneg_right (add_le_add hgauss hexc) zero_le_two
    _ = _ := by ring

/-- `Υδ₁ ≥ 10⁶ d`, from the first entry of `Υ` (`e.params.other`). -/
private theorem mom_upsilon_delta1 (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d)
    (hα : 1 < α) :
    0 < K.delta1 α ∧ 148 * (d : ℝ) ≤ (K.upsilon α : ℝ) * K.delta1 α ∧
      100 ≤ (K.upsilon α : ℝ) * K.delta1 α := by
  have hτ := mom_tau_pos K hα
  have hτ' := mom_tau_le K α
  have hn : (0 : ℝ) < nSub d := by
    have : 0 < nSub d := by unfold nSub; omega
    exact_mod_cast this
  have hδ1 : 0 < K.delta1 α := div_pos hτ (mul_pos (by norm_num) hn)
  have hδ : 0 < K.delta α := div_pos (mul_pos hτ hδ1) (by norm_num)
  have hU : 4 * 10 ^ 5 * (d : ℝ) / K.delta α ≤ K.upsilon α :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  rw [div_le_iff₀ hδ] at hU
  have hle : K.delta α ≤ K.delta1 α := by
    have h := mul_le_mul_of_nonneg_right (show K.tau α ≤ 16 by linarith only [hτ']) hδ1.le
    unfold DimensionalConstants.delta
    linarith only [h]
  have h := hU.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨hδ1, by linarith only [h, hd'], by linarith only [h, hd']⟩

/-- **The mark bound** (Section 14). Under `𝒮(i)`, `i ≤ h`, for every cell `q` of
level `h`: `{J_q = 1}` is `ℱ_{m_h}(x_q + 65 r_h □₀)`-measurable and
`ℙ[J_q = 1] ≤ r_h^{-Υδ₁/2}`. -/
theorem mom_mark_bound (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ h : ℕ, IsRunUpTo p kit P X run h →
      (∀ i ≤ h, InductionHypothesis p kit P X run i) →
      ∀ j : Fin d → ℤ,
        MeasurableSet[realSigmaOn p.Lam (p.S.m h)
            (cube (p.S.r h • latticePoint j) (65 * p.S.r h))]
          {ω : RealSpace d p.Lam | momMarked p kit run h j ω.1} ∧
        P {ω | momMarked p kit run h j (X ω)} ≤
          ENNReal.ofReal (p.S.r h ^ (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) := by
  obtain ⟨C, hsep⟩ := separated_failures hd
  intro κ
  specialize hsep κ
  refine eventuallyDim_mono (fun K E hsep α hα hαd => ?_) hsep
  obtain ⟨hδ1, hU, hUδ⟩ := mom_upsilon_delta1 K hd hα
  set B : ℝ := 18 * 6 ^ d * (|C| + 1) with hB
  have hB0 : 0 < B := mul_pos (by positivity) (by positivity)
  obtain ⟨N₁, h₁⟩ := hierarchy_scale_threshold (K := K) hα B hB0 1 one_pos
  obtain ⟨N₂, h₂⟩ := hierarchy_scale_threshold (K := K) hα 4 (by norm_num)
    (K.delta1 α / 100) (div_pos hδ1 (by norm_num))
  set M₃ : ℕ := ⌈8 * ((d : ℝ) + (K.upsilon α : ℝ) * K.delta1 α / 2 + 1) * Real.log 3⌉₊
    with hM₃
  have e1 := hsep α hα hαd
  unfold EventuallyScales at e1 ⊢
  filter_upwards [e1, eventually_ge_atTop (max (max N₁ N₂) (max M₃ 40))] with m a1 hm
  filter_upwards [a1] with η b1
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2 e3 e4 e5 kit hkit run h hrun hIH j
  simp only [max_le_iff] at hm
  obtain ⟨⟨hm1, hm2⟩, hm3, hm40⟩ := hm
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hsepP := b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2 e3 e4 e5 kit hkit run
  have hF (h' : ℕ) (hh' : h' ≤ h) :=
    hsepP h' (hrun.restrict hh') (hIH h' hh').h1_state (hIH h' hh').h1_events
      (hIH h' hh').h5 (hIH h' hh').h6
  refine ⟨mom_marked_measurable_of_failure p kit run h j fun h' hh' w =>
    ((hF h' hh').1 w).1, ?_⟩
  set r := p.S.r h with hr
  have hr0 : 0 < r := hierarchy_radius_pos S h
  set Q : ℝ := r ^ (-((K.upsilon α : ℝ) * K.delta1 α / 2)) / (9 * (6 * r) ^ d) with hQ
  have hden : 0 < 9 * (6 * r) ^ d := mul_pos (by norm_num) (pow_pos
    (mul_pos (by norm_num) hr0) _)
  have hQ0 : 0 ≤ Q := div_nonneg (Real.rpow_nonneg hr0.le _) hden.le
  have hone (h' : ℕ) (hh' : h' ∈ Finset.Icc (h - 8) h) (w : Fin d → ℤ) :
      P {ω | failure p run h' (good p kit run h') w (realize a bs ω)} ≤
        ENNReal.ofReal Q := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh'
    refine ((hF h' hhi).1 w).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hbase : S.mBase = m := hS
    have hmh : m ≤ S.m h := by
      have h0 := Scales.base_add_le_exponent (τ := K.tau α) (m₀ := S.mBase)
        (mom_tau_pos K hα) S.one_le_mBase (h + 2)
      have e : S.m h = Scales.exponent (K.tau α) S.mBase (h + 2) :=
        mShifted_eq_exponent S (h + 2)
      omega
    have hcomp : (S.m h : ℝ) ≤ 1.33 * (S.m h' : ℝ) := by
      have h0 := (Scales.entrance_a (τ := K.tau α) (m₀ := S.mBase) (mom_tau_pos K hα)
        (mom_tau_le K α) (hbase ▸ hm40)).2.2 (h + 2) (h' + 2) (by omega) (by omega)
      have e (k : ℕ) : S.m k = Scales.exponent (K.tau α) S.mBase (k + 2) :=
        mShifted_eq_exponent S (k + 2)
      have hmono : S.m h ≤ Scales.exponent (K.tau α) S.mBase (h + 2 + 1) := by
        rw [e]
        exact (Scales.exponent_strictMono (mom_tau_pos K hα) S.one_le_mBase).monotone
          (Nat.le_succ _)
      rw [← e h'] at h0
      exact (Nat.cast_le.mpr hmono).trans h0.le
    have hB' : B ≤ r := by
      have h0 := h₁ S (hbase ▸ hm1) h
      rwa [Real.rpow_one] at h0
    have h4 : 4 ≤ r ^ (K.delta1 α / 100) := h₂ S (hbase ▸ hm2) h
    have hx : 8 * ((d : ℝ) + (K.upsilon α : ℝ) * K.delta1 α / 2 + 1) * Real.log 3 ≤
        (S.m h : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hm3.trans hmh))
    have harith := mom_mark_arithmetic (d := d) (U := K.upsilon α) (C := |C|)
      (δ := K.delta1 α) (r := r) (s := p.S.r h') (x := (S.m h : ℝ)) (y := (S.m h' : ℝ))
      (abs_nonneg C) (hB ▸ hB') h4 hU hUδ (mom_r_rpow S h) (mom_r_rpow S h') hcomp hx
    rw [hQ, le_div_iff₀ hden, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hden.le) harith
    unfold failureBound
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg zero_le_two _)) ?_)
    exact Real.rpow_nonneg (hierarchy_radius_pos S h').le _
  have heq : {ω | momMarked p kit run h j (realize a bs ω)} =
      ⋃ h' ∈ Finset.Icc (h - 8) h, ⋃ w ∈ momNearSites p h j,
        {ω | failure p run h' (good p kit run h') w (realize a bs ω)} := by
    have h0 := congrArg (fun s => (realize a bs) ⁻¹' s) (momMarked_eq_biUnion p kit run h j)
    simpa only [preimage_iUnion, preimage_ofPred_eq] using h0
  change P {ω | momMarked p kit run h j (realize a bs ω)} ≤ _
  rw [heq]
  have hcard : (Finset.Icc (h - 8) h).card ≤ 9 := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ h' ∈ Finset.Icc (h - 8) h, ∑ _w ∈ momNearSites p h j, ENNReal.ofReal Q := by
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun h' hh' => ?_)
      exact (measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun w _ => hone h' hh' w)
    _ = ENNReal.ofReal (((Finset.Icc (h - 8) h).card : ℝ) *
          (((momNearSites p h j).card : ℝ) * Q)) := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (9 * ((6 * r) ^ d * Q)) := by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul (by exact_mod_cast hcard)
        (mul_le_mul_of_nonneg_right (card_momNearSites_le p h j) hQ0)
        (mul_nonneg (Nat.cast_nonneg _) hQ0) (by norm_num))
    _ = _ := by
      congr 1
      rw [hQ, ← mul_assoc, mul_div_cancel₀ _ hden.ne']

end IsotropicDrift.Construction

end
