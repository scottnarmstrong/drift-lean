/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.l_rough_thorin
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# `A_p ≤ max {1, A_q}` and the norms for `1 < p < 2`

Support for the proof step `l.rough#perturb` (Section 6).  From the three lines estimate
for simple fields, duality and density give `A_p ≤ max {1, A_q}` for `2 ≤ p ≤ q`
(Riesz–Thorin).  By self-adjointness `ℛ` is also bounded on `L^p`, `1 < p < 2`.
-/

public section

open MeasureTheory Set Filter PDE Complex
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

namespace IsotropicDrift.GraphNodesB

variable {d : ℕ}

private theorem graphNodeB_integral_rpow_eq_zero {f : Vec d → GraphNodeBCVec d} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) volume) (h : ∫ x, ‖f x‖ ^ p = 0) :
    f =ᵐ[volume] 0 := by
  have hint : Integrable (fun x => ‖f x‖ ^ p) volume := by
    have := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp.le] at this
  have h0 := (integral_eq_zero_iff_of_nonneg
    (fun x => Real.rpow_nonneg (norm_nonneg _) _) hint).mp h
  filter_upwards [h0] with x hx
  exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp hx)

/-- The three lines estimate for arbitrary simple fields. -/
private theorem graphNodeB_thorin_simple (hd : 0 < d) {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hq : 2 < q) {H K : SimpleFunc (Vec d) (GraphNodeBCVec d)} (hH : MemLp H 2 volume)
    (hK : MemLp K 2 volume) :
    ‖∫ x, graphNodeBBil (graphNodeBRiesz d (hH.toLp _) x) (K x)‖ ≤
      max 1 (graphNodeBRieszNorm d q) * (∫ x, ‖H x‖ ^ p) ^ (1 / p) *
        (∫ x, ‖K x‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := by
  set M := max 1 (graphNodeBRieszNorm d q) with hM
  set p' : ℝ := p / (p - 1) with hp'
  have hp0 : 0 < p := by linarith only [hp]
  have hp'0 : 0 < p' := div_pos hp0 (by linarith only [hp])
  set a : ℝ := (∫ x, ‖H x‖ ^ p) ^ (1 / p) with ha
  set b : ℝ := (∫ x, ‖K x‖ ^ p') ^ (1 / p') with hb
  have hHn : 0 ≤ ∫ x, ‖H x‖ ^ p := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hKn : 0 ≤ ∫ x, ‖K x‖ ^ p' := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have ha0 : 0 ≤ a := Real.rpow_nonneg hHn _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hKn _
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  rcases ha0.eq_or_lt with h | hapos
  · have h0 : ∫ x, ‖H x‖ ^ p = 0 :=
      (Real.rpow_eq_zero hHn (one_div_ne_zero hp0.ne')).mp (ha ▸ h.symm)
    have hz := graphNodeB_integral_rpow_eq_zero hp0 (graphNodeB_simple_memLp hH) h0
    have hz' : hH.toLp _ = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      exact hH.coeFn_toLp.trans hz
    have hI : ∫ x, graphNodeBBil (graphNodeBRiesz d (hH.toLp _) x) (K x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      rw [hz', map_zero]
      filter_upwards [Lp.coeFn_zero (GraphNodeBCVec d) 2 (volume : Measure (Vec d))] with x hx
      rw [hx]
      simp [graphNodeBBil]
    rw [hI, norm_zero]
    exact mul_nonneg (mul_nonneg hM0 ha0) hb0
  rcases hb0.eq_or_lt with h | hbpos
  · have h0 : ∫ x, ‖K x‖ ^ p' = 0 :=
      (Real.rpow_eq_zero hKn (one_div_ne_zero hp'0.ne')).mp (hb ▸ h.symm)
    have hz := graphNodeB_integral_rpow_eq_zero hp'0 (graphNodeB_simple_memLp hK) h0
    have hI : ∫ x, graphNodeBBil (graphNodeBRiesz d (hH.toLp _) x) (K x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with x hx
      rw [hx]
      simp [graphNodeBBil]
    rw [hI, norm_zero]
    exact mul_nonneg (mul_nonneg hM0 ha0) hb0
  -- normalize
  let c : ℂ := ((a⁻¹ : ℝ) : ℂ)
  let e : ℂ := ((b⁻¹ : ℝ) : ℂ)
  have hH' : MemLp (H.map fun v => c • v) 2 volume := hH.const_smul c
  have hK' : MemLp (K.map fun v => e • v) 2 volume := hK.const_smul e
  have hnorm (F : SimpleFunc (Vec d) (GraphNodeBCVec d)) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
      (hsF : s = (∫ x, ‖F x‖ ^ r) ^ (1 / r)) :
      ∫ x, ‖F.map (fun v => ((s⁻¹ : ℝ) : ℂ) • v) x‖ ^ r = 1 := by
    have hF0 : 0 ≤ ∫ x, ‖F x‖ ^ r := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    have hsr : s ^ r = ∫ x, ‖F x‖ ^ r := by
      rw [hsF, one_div, Real.rpow_inv_rpow hF0 hr.ne']
    have h1 : ∀ x, ‖F.map (fun v => ((s⁻¹ : ℝ) : ℂ) • v) x‖ ^ r = (s ^ r)⁻¹ * ‖F x‖ ^ r := by
      intro x
      change ‖((s⁻¹ : ℝ) : ℂ) • F x‖ ^ r = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
        Real.mul_rpow (inv_nonneg.mpr hs.le) (norm_nonneg _), Real.inv_rpow hs.le]
    simp only [h1]
    rw [integral_const_mul, ← hsr, inv_mul_cancel₀ (Real.rpow_pos_of_pos hs _).ne']
  have h := graphNodeB_thorin_normalized hd hp hpq hq hH' hK' (hnorm H p a hp0 hapos ha)
    (hnorm K p' b hp'0 hbpos hb)
  have hLp : hH'.toLp _ = c • hH.toLp _ := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl)
  have hI : ∫ x, graphNodeBBil (graphNodeBRiesz d (hH'.toLp _) x)
        ((K.map fun v => e • v) x) =
      c * e * ∫ x, graphNodeBBil (graphNodeBRiesz d (hH.toLp _) x) (K x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    rw [hLp, map_smul]
    filter_upwards [Lp.coeFn_smul c (graphNodeBRiesz d (hH.toLp _))] with x hx
    rw [hx, Pi.smul_apply]
    change graphNodeBBil (c • graphNodeBRiesz d (hH.toLp _) x) (e • K x) = _
    unfold graphNodeBBil
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [hI, norm_mul, norm_mul] at h
  have hc : ‖c‖ = a⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hapos.le)]
  have he : ‖e‖ = b⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
  rw [hc, he, ← mul_inv, inv_mul_le_iff₀ (mul_pos hapos hbpos)] at h
  exact h.trans_eq (by ring)

private theorem graphNodeB_eLpNorm_eq {f : Vec d → GraphNodeBCVec d} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p) ^ (1 / p)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div]

/-- A field in `L²` and `L^q` is in `L^p` for `2 ≤ p ≤ q`. -/
private theorem graphNodeB_memLp_between {f : Vec d → GraphNodeBCVec d} {p q : ℝ} (hp : 2 ≤ p)
    (hpq : p ≤ q) (h2 : MemLp f 2 volume) (hq : MemLp f (ENNReal.ofReal q) volume) :
    MemLp f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith only [hp]
  have hq0 : 0 < q := by linarith only [hp, hpq]
  have h2' : Integrable (fun x => ‖f x‖ ^ (2 : ℝ)) volume := by
    have := h2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    rwa [ENNReal.toReal_ofNat] at this
  have hq' : Integrable (fun x => ‖f x‖ ^ q) volume := by
    have := hq.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hq0.le] at this
  refine (integrable_norm_rpow_iff h2.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  refine (h2'.add hq').mono' (h2.aestronglyMeasurable.norm.aemeasurable.pow_const p
    |>.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Pi.add_apply]
  rcases le_total ‖f x‖ 1 with h | h
  · rcases (norm_nonneg (f x)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hp0.ne', Real.zero_rpow two_ne_zero, Real.zero_rpow hq0.ne',
        add_zero]
    · exact (Real.rpow_le_rpow_of_exponent_ge h0 h hp).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le h hpq).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))

/-- Duality: `‖ℛH‖_p ≤ max {1, A_q} ‖H‖_p` for a simple field `H`. -/
private theorem graphNodeB_thorin_dual (hd : 0 < d) {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hq : 2 < q) {H : SimpleFunc (Vec d) (GraphNodeBCVec d)} (hH : MemLp H 2 volume) :
    eLpNorm (graphNodeBRiesz d (hH.toLp _)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (max 1 (graphNodeBRieszNorm d q)) *
        eLpNorm H (ENNReal.ofReal p) volume := by
  set M := max 1 (graphNodeBRieszNorm d q) with hM
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 < p := by linarith only [hp]
  set p' : ℝ := p / (p - 1) with hp'
  have hpc : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp1
  have hp'0 : 0 < p' := hpc.symm.pos
  set F : GraphNodeBL2 d := graphNodeBRiesz d (hH.toLp _) with hF
  have hA := graphNodeB_rieszNorm_mem (graphNodeB_rieszBounds_nonempty (d := d) hd hq.le)
  have hHq : MemLp (hH.toLp _ : GraphNodeBL2 d) (ENNReal.ofReal q) volume :=
    (graphNodeB_simple_memLp hH).ae_eq hH.coeFn_toLp.symm
  have hFq : MemLp F (ENNReal.ofReal q) volume :=
    (hA.2 _ hHq).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hHq.eLpNorm_lt_top)
  have hFp : MemLp F (ENNReal.ofReal p) volume :=
    graphNodeB_memLp_between hp hpq (Lp.memLp F) hFq
  have hHp : MemLp H (ENNReal.ofReal p) volume := graphNodeB_simple_memLp hH
  rw [graphNodeB_eLpNorm_eq hp0 hFp, graphNodeB_eLpNorm_eq hp0 hHp,
    ← ENNReal.ofReal_mul hM0]
  refine ENNReal.ofReal_le_ofReal ?_
  set I : ℝ := ∫ x, ‖F x‖ ^ p with hI
  set a : ℝ := (∫ x, ‖H x‖ ^ p) ^ (1 / p) with ha
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have ha0 : 0 ≤ a :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
  rcases hI0.eq_or_lt with h0 | hIpos
  · rw [← h0, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    exact mul_nonneg hM0 ha0
  -- the dual field
  let conjF (x : Vec d) : GraphNodeBCVec d := WithLp.toLp 2 fun i => conj (F x i)
  let T (x : Vec d) : GraphNodeBCVec d := ((‖F x‖ ^ (p - 2) : ℝ) : ℂ) • conjF x
  have hconj (x : Vec d) : ‖conjF x‖ = ‖F x‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      change ‖conj (F x i)‖ ^ 2 = ‖F x i‖ ^ 2
      rw [RCLike.norm_conj]
  have hTn (x : Vec d) : ‖T x‖ = ‖F x‖ ^ (p - 1) := by
    change ‖((‖F x‖ ^ (p - 2) : ℝ) : ℂ) • conjF x‖ = _
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hconj]
    rcases (norm_nonneg (F x)).eq_or_lt with h | h
    · rw [← h, mul_zero, Real.zero_rpow (by linarith only [hp])]
    · conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add h, Real.rpow_one]
  have hTp (x : Vec d) : ‖T x‖ ^ p' = ‖F x‖ ^ p := by
    rw [hTn, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    rw [hp']
    have : p - 1 ≠ 0 := by linarith only [hp]
    field_simp
  have hTm : AEStronglyMeasurable T volume := by
    have h1 : AEStronglyMeasurable (fun x => ((‖F x‖ ^ (p - 2) : ℝ) : ℂ))
        (volume : Measure (Vec d)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable F).norm.aemeasurable.pow_const _).aestronglyMeasurable
    have h2 : AEStronglyMeasurable conjF (volume : Measure (Vec d)) := by
      have hc : Continuous fun v : GraphNodeBCVec d =>
          (WithLp.toLp 2 (fun i => conj (v i)) : GraphNodeBCVec d) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
          Complex.continuous_conj.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) i))
      exact hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
    exact h1.smul h2
  have hIint : Integrable (fun x => ‖F x‖ ^ p) volume := by
    have := hFp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have hTmem : MemLp T (ENNReal.ofReal p') volume := by
    refine (integrable_norm_rpow_iff hTm (ENNReal.ofReal_pos.mpr hp'0).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp'0.le]
    simpa only [hTp] using hIint
  have hpair : ∫ x, graphNodeBBil (F x) (T x) = (I : ℂ) := by
    rw [hI, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : graphNodeBBil (F x) (T x) =
        ((‖F x‖ ^ (p - 2) : ℝ) : ℂ) * ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      push_cast
      unfold graphNodeBBil
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change F x i * (((‖F x‖ ^ (p - 2) : ℝ) : ℂ) * conj (F x i)) = _
      rw [← Complex.mul_conj']
      ring
    change graphNodeBBil (F x) (T x) = ((‖F x‖ ^ p : ℝ) : ℂ)
    rw [h1, ← Complex.ofReal_mul]
    congr 1
    rcases (norm_nonneg (F x)).eq_or_lt with h | h
    · rw [← h, zero_pow two_ne_zero, mul_zero, Real.zero_rpow hp0.ne']
    · rw [← Real.rpow_two, ← Real.rpow_add h, sub_add_cancel]
  -- approximate the dual field by simple fields
  have hmain : I ≤ M * a * I ^ (1 / p') := by
    have hε : ∀ ε : ℝ, 0 < ε → I ≤ M * a * (I ^ (1 / p') + ε) + I ^ (1 / p) * ε := by
      intro ε hε
      obtain ⟨g, hg, hgmem⟩ := hTmem.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofReal_ne_top
        (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε).ne'
      have hg2 : MemLp g 2 volume := by
        have h := (SimpleFunc.memLp_iff_finMeasSupp (ENNReal.ofReal_pos.mpr hp'0).ne'
          ENNReal.ofReal_ne_top).mp hgmem
        exact (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).mpr h
      have hdiff : MemLp (fun x => T x - g x) (ENNReal.ofReal p') volume := hTmem.sub hgmem
      have hdiffn : (∫ x, ‖T x - g x‖ ^ p') ^ (1 / p') ≤ ε := by
        have h1 := graphNodeB_eLpNorm_eq hp'0 hdiff
        have h2 : eLpNorm (fun x => T x - g x) (ENNReal.ofReal p') volume ≤
            ENNReal.ofReal ε := hg.le
        rw [h1] at h2
        exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp h2
      have hgn : (∫ x, ‖g x‖ ^ p') ^ (1 / p') ≤ I ^ (1 / p') + ε := by
        have h1 : eLpNorm g (ENNReal.ofReal p') volume ≤
            eLpNorm T (ENNReal.ofReal p') volume +
              eLpNorm (fun x => T x - g x) (ENNReal.ofReal p') volume := by
          have h := eLpNorm_sub_le (μ := volume) (f := T) (g := fun x => T x - g x)
            (p := ENNReal.ofReal p') (ENNReal.one_le_ofReal.mpr hpc.symm.lt.le)
          have e : T - (fun x => T x - g x) = g := by
            funext x
            simp
          rwa [e] at h
        have hTI : ∫ x, ‖T x‖ ^ p' = I := by
          simp only [hTp, hI]
        rw [graphNodeB_eLpNorm_eq hp'0 hgmem, graphNodeB_eLpNorm_eq hp'0 hTmem,
          graphNodeB_eLpNorm_eq hp'0 hdiff, hTI,
          ← ENNReal.ofReal_add (Real.rpow_nonneg hI0 _) (Real.rpow_nonneg
            (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)] at h1
        have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.rpow_nonneg hI0 _)
          (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
            _))).mp h1
        exact h2.trans (add_le_add le_rfl hdiffn)
      have h1 := graphNodeB_thorin_simple hd hp hpq hq hH hg2
      have h2 := graphNodeB_norm_integral_bil_le hpc (f := F) (g := fun x => T x - g x)
        hFp hdiff
      have hint1 : Integrable (fun x => graphNodeBBil (F x) (g x)) volume := by
        let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal p') :=
          hpc.ennrealOfReal
        exact graphNodeB_integrable_bil hFp hgmem
      have hint2 : Integrable (fun x => graphNodeBBil (F x) (T x - g x)) volume := by
        let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal p') :=
          hpc.ennrealOfReal
        exact graphNodeB_integrable_bil hFp hdiff
      have hsplit : (I : ℂ) = (∫ x, graphNodeBBil (F x) (g x)) +
          ∫ x, graphNodeBBil (F x) (T x - g x) := by
        rw [← hpair, ← integral_add hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        unfold graphNodeBBil
        dsimp only
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PiLp.sub_apply]
        ring
      have h3 : I ≤ ‖∫ x, graphNodeBBil (F x) (g x)‖ +
          ‖∫ x, graphNodeBBil (F x) (T x - g x)‖ := by
        have h := norm_add_le (∫ x, graphNodeBBil (F x) (g x))
          (∫ x, graphNodeBBil (F x) (T x - g x))
        rwa [← hsplit, Complex.norm_real, Real.norm_of_nonneg hI0] at h
      refine h3.trans (add_le_add ?_ ?_)
      · exact h1.trans (mul_le_mul_of_nonneg_left hgn (mul_nonneg hM0 ha0))
      · exact h2.trans (mul_le_mul_of_nonneg_left hdiffn (Real.rpow_nonneg hI0 _))
    have hlim : Tendsto (fun ε : ℝ => M * a * (I ^ (1 / p') + ε) + I ^ (1 / p) * ε)
        (𝓝[>] 0) (𝓝 (M * a * I ^ (1 / p'))) := by
      have hc : Continuous fun ε : ℝ => M * a * (I ^ (1 / p') + ε) + I ^ (1 / p) * ε := by
        fun_prop
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hε)
  have hsplit : I = I ^ (1 / p) * I ^ (1 / p') := by
    rw [← Real.rpow_add hIpos]
    have : 1 / p + 1 / p' = 1 := by
      have h := hpc.inv_add_inv_eq_one
      simpa only [one_div] using h
    rw [this, Real.rpow_one]
  have h := hmain
  nth_rewrite 1 [hsplit] at h
  exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hIpos _)

/-- **Riesz–Thorin** (Section 6): `max {1, A_q}` bounds `ℛ` on `L^p`,
`2 ≤ p ≤ q`. -/
theorem graphNodeB_rieszBounds_interpolate (hd : 0 < d) {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    max 1 (graphNodeBRieszNorm d q) ∈ graphNodeBRieszBounds d p := by
  set M := max 1 (graphNodeBRieszNorm d q) with hM
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  refine ⟨hM0, fun G hG => ?_⟩
  rcases (hp.trans hpq).eq_or_lt with hq2 | hq
  · have hp2 : p = 2 := le_antisymm (hpq.trans hq2.ge) hp
    have h := (graphNodeB_one_mem_rieszBounds_two d).2 G (hp2 ▸ hG)
    rw [← hp2] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  have hp0 : 0 < p := by linarith only [hp]
  have hpE : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hGm : Measurable (G : Vec d → GraphNodeBCVec d) := (Lp.stronglyMeasurable G).measurable
  let H (n : ℕ) : SimpleFunc (Vec d) (GraphNodeBCVec d) :=
    SimpleFunc.approxOn G hGm univ 0 (mem_univ _) n
  have hH2 (n : ℕ) : MemLp (H n) 2 volume :=
    SimpleFunc.memLp_approxOn hGm (Lp.memLp G) (mem_univ _) MemLp.zero n
  have htend {r : ℝ≥0∞} (hr : r ≠ ⊤) (hGr : MemLp G r volume) :
      Tendsto (fun n => eLpNorm (⇑(H n) - ⇑G) r volume) atTop (𝓝 0) := by
    refine SimpleFunc.tendsto_approxOn_Lp_eLpNorm hGm (mem_univ _) hr
      (Eventually.of_forall fun x => by simp) ?_
    simpa using hGr.eLpNorm_lt_top
  have hL2 : Tendsto (fun n => (hH2 n).toLp _) atTop (𝓝 G) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (htend ENNReal.ofNat_ne_top (Lp.memLp G)).congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hH2 n).coeFn_toLp] with x hx
    rw [Pi.sub_apply, Pi.sub_apply, hx]
  have hR : Tendsto (fun n => graphNodeBRiesz d ((hH2 n).toLp _)) atTop
      (𝓝 (graphNodeBRiesz d G)) :=
    ((graphNodeBRiesz d).continuous.tendsto G).comp hL2
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hR).exists_seq_tendsto_ae
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun k => Lp.aestronglyMeasurable (graphNodeBRiesz d ((hH2 (ns k)).toLp _))) _
    (Lp.aestronglyMeasurable (graphNodeBRiesz d G)) hae
  refine hfatou.trans ?_
  have hbound (k : ℕ) :
      eLpNorm (graphNodeBRiesz d ((hH2 (ns k)).toLp _)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M * (eLpNorm (⇑(H (ns k)) - ⇑G) (ENNReal.ofReal p) volume +
          eLpNorm G (ENNReal.ofReal p) volume) := by
    refine (graphNodeB_thorin_dual hd hp hpq hq (hH2 (ns k))).trans
      (mul_le_mul_right ?_ _)
    have h := eLpNorm_add_le (μ := volume) (f := ⇑(H (ns k)) - ⇑G) (g := ⇑G)
      (p := ENNReal.ofReal p) (ENNReal.one_le_ofReal.mpr (by linarith only [hp]))
    rwa [sub_add_cancel] at h
  have hlim : Tendsto (fun k => ENNReal.ofReal M *
      (eLpNorm (⇑(H (ns k)) - ⇑G) (ENNReal.ofReal p) volume +
        eLpNorm G (ENNReal.ofReal p) volume)) atTop
      (𝓝 (ENNReal.ofReal M * eLpNorm G (ENNReal.ofReal p) volume)) := by
    have h := ((htend hpE hG).comp hns.tendsto_atTop).add_const
      (eLpNorm G (ENNReal.ofReal p) volume)
    rw [zero_add] at h
    exact ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  exact (liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hlim.liminf_eq

/-- **`ℛ` is bounded on `L^p`, `1 < p < 2`**, by self-adjointness, with the norm at the
conjugate exponent. -/
theorem graphNodeB_rieszBounds_dual (hd : 0 < d) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    graphNodeBRieszNorm d (p / (p - 1)) ∈ graphNodeBRieszBounds d p := by
  set p' : ℝ := p / (p - 1) with hp'
  have hpc : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp1
  have hp0 : 0 < p := hpc.pos
  have hp'0 : 0 < p' := hpc.symm.pos
  have hp'2 : 2 ≤ p' := by
    rw [hp', le_div_iff₀ (by linarith only [hp1])]
    linarith only [hp2]
  have hA := graphNodeB_rieszNorm_mem (graphNodeB_rieszBounds_nonempty (d := d) hd hp'2)
  refine ⟨hA.1, fun G hG => ?_⟩
  set A := graphNodeBRieszNorm d p' with hAdef
  set F : GraphNodeBL2 d := graphNodeBRiesz d G with hF
  have hFm : Measurable (F : Vec d → GraphNodeBCVec d) := (Lp.stronglyMeasurable F).measurable
  set g : ℝ := (∫ x, ‖G x‖ ^ p) ^ (1 / p) with hg
  have hg0 : 0 ≤ g :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
  let S (n : ℕ) : Set (Vec d) := {x | ‖x‖ ≤ n ∧ ‖F x‖ ≤ n}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le hFm.norm measurable_const)
  have hSfin (n : ℕ) : volume (S n) ≠ ⊤ := by
    refine ((measure_mono fun x hx => ?_).trans_lt
      ((isCompact_closedBall (0 : Vec d) n).measure_lt_top)).ne
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.1
  have hkey (n : ℕ) : ∫⁻ x in S n, ‖F x‖ₑ ^ p ≤ ENNReal.ofReal ((A * g) ^ p) := by
    let k (x : Vec d) : GraphNodeBCVec d :=
      (S n).indicator (fun x => ((‖F x‖ ^ (p - 2) : ℝ) : ℂ) • F x) x
    have hkm : AEStronglyMeasurable k volume := by
      have h1 : AEStronglyMeasurable (fun x => ((‖F x‖ ^ (p - 2) : ℝ) : ℂ))
          (volume : Measure (Vec d)) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hFm.norm.aemeasurable.pow_const _).aestronglyMeasurable
      exact (h1.smul (Lp.aestronglyMeasurable F)).indicator (hS n)
    have hkn (x : Vec d) : ‖k x‖ = (S n).indicator (fun x => ‖F x‖ ^ (p - 1)) x := by
      by_cases hx : x ∈ S n
      · simp only [k, indicator_of_mem hx]
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        rcases (norm_nonneg (F x)).eq_or_lt with h | h
        · rw [← h, mul_zero, Real.zero_rpow (by linarith only [hp1])]
        · conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add h, Real.rpow_one]
      · simp only [k, indicator_of_notMem hx, norm_zero]
    have hkmem (r : ℝ≥0∞) : MemLp k r volume := by
      have hbd : MemLp ((S n).indicator fun _ => ((n : ℝ) ^ (p - 1))) r volume :=
        memLp_indicator_const r (hS n) _ (Or.inr (hSfin n))
      refine hbd.mono hkm (Eventually.of_forall fun x => ?_)
      rw [hkn]
      by_cases hx : x ∈ S n
      · rw [indicator_of_mem hx, indicator_of_mem hx,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hx.2 (by linarith only [hp1])
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        exact norm_nonneg _
    set J : ℝ := ∫ x in S n, ‖F x‖ ^ p with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    have hJint : IntegrableOn (fun x => ‖F x‖ ^ p) (S n) volume := by
      refine Integrable.mono' (integrableOn_const (C := (n : ℝ) ^ p) (hSfin n))
        (hFm.norm.aemeasurable.pow_const p).aestronglyMeasurable
        (ae_restrict_of_forall_mem (hS n) fun x hx => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hx.2 hp0.le
    have hlint : ∫⁻ x in S n, ‖F x‖ₑ ^ p = ENNReal.ofReal J := by
      rw [hJ, ofReal_integral_eq_lintegral_ofReal hJint
        (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hlint]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hJ0.eq_or_lt with h0 | hJpos
    · rw [← h0]
      exact Real.rpow_nonneg (mul_nonneg hA.1 hg0) _
    set K : GraphNodeBL2 d := (hkmem 2).toLp _ with hK
    have hpair : ⟪K, F⟫_ℂ = (J : ℂ) := by
      rw [L2.inner_def, hJ, ← integral_complex_ofReal,
        ← integral_indicator (hS n)]
      refine integral_congr_ae ?_
      filter_upwards [(hkmem 2).coeFn_toLp] with x hx
      rw [hx]
      by_cases h : x ∈ S n
      · simp only [k, indicator_of_mem h]
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
        rcases (norm_nonneg (F x)).eq_or_lt with h' | h'
        · rw [← h', Real.zero_rpow hp0.ne']
          simp
        · have e : ‖F x‖ ^ p = ‖F x‖ ^ (p - 2) * ‖F x‖ ^ 2 := by
            rw [← Real.rpow_two, ← Real.rpow_add h', sub_add_cancel]
          rw [e]
          push_cast
          rfl
      · simp only [k, indicator_of_notMem h, inner_zero_left]
    have hself : ⟪K, F⟫_ℂ = ⟪graphNodeBRiesz d K, G⟫_ℂ := by
      change ⟪K, -((graphNodeBGradSpace d).starProjection G)⟫_ℂ =
        ⟪-((graphNodeBGradSpace d).starProjection K), G⟫_ℂ
      rw [inner_neg_right, inner_neg_left,
        (graphNodeBGradSpace d).inner_starProjection_left_eq_right]
    have hKp : MemLp K (ENNReal.ofReal p') volume := (hkmem _).ae_eq (hkmem 2).coeFn_toLp.symm
    have hKn : eLpNorm K (ENNReal.ofReal p') volume = ENNReal.ofReal (J ^ (1 / p')) := by
      rw [eLpNorm_congr_ae (hkmem 2).coeFn_toLp, graphNodeB_eLpNorm_eq hp'0 (hkmem _)]
      congr 2
      rw [hJ, ← integral_indicator (hS n)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hkn]
      by_cases h : x ∈ S n
      · rw [indicator_of_mem h, indicator_of_mem h, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        rw [hp']
        have : p - 1 ≠ 0 := by linarith only [hp1]
        field_simp
      · rw [indicator_of_notMem h, indicator_of_notMem h, Real.zero_rpow hp'0.ne']
    have hRK := hA.2 K hKp
    have hRKp : MemLp (graphNodeBRiesz d K) (ENNReal.ofReal p') volume :=
      hRK.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKp.eLpNorm_lt_top)
    have hRKn : (∫ x, ‖graphNodeBRiesz d K x‖ ^ p') ^ (1 / p') ≤ A * J ^ (1 / p') := by
      rw [hKn, graphNodeB_eLpNorm_eq hp'0 hRKp, ← ENNReal.ofReal_mul hA.1] at hRK
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hA.1 (Real.rpow_nonneg hJ0 _))).mp hRK
    have hholder : ‖⟪graphNodeBRiesz d K, G⟫_ℂ‖ ≤
        (∫ x, ‖graphNodeBRiesz d K x‖ ^ p') ^ (1 / p') * g := by
      rw [L2.inner_def]
      have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg hpc.symm
        (Eventually.of_forall fun x => norm_nonneg (graphNodeBRiesz d K x))
        (Eventually.of_forall fun x => norm_nonneg (G x)) hRKp.norm hG.norm
      refine le_trans (norm_integral_le_of_norm_le ?_
        (Eventually.of_forall fun x => norm_inner_le_norm _ _)) h1
      let : ENNReal.HolderConjugate (ENNReal.ofReal p') (ENNReal.ofReal p) :=
        hpc.symm.ennrealOfReal
      exact memLp_one_iff_integrable.mp (hRKp.norm.mul hG.norm)
    have hJle : J ≤ A * g * J ^ (1 / p') := by
      have h : J = ‖⟪graphNodeBRiesz d K, G⟫_ℂ‖ := by
        rw [← hself, hpair, Complex.norm_real, Real.norm_of_nonneg hJ0]
      calc J = ‖⟪graphNodeBRiesz d K, G⟫_ℂ‖ := h
        _ ≤ (∫ x, ‖graphNodeBRiesz d K x‖ ^ p') ^ (1 / p') * g := hholder
        _ ≤ A * J ^ (1 / p') * g := mul_le_mul_of_nonneg_right hRKn hg0
        _ = A * g * J ^ (1 / p') := by ring
    have hsplit : J = J ^ (1 / p) * J ^ (1 / p') := by
      rw [← Real.rpow_add hJpos]
      have : 1 / p + 1 / p' = 1 := by
        have h := hpc.inv_add_inv_eq_one
        simpa only [one_div] using h
      rw [this, Real.rpow_one]
    have hroot : J ^ (1 / p) ≤ A * g := by
      have h := hJle
      nth_rewrite 1 [hsplit] at h
      exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hJpos _)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hJ0 _) hroot hp0.le
    rwa [one_div, Real.rpow_inv_rpow hJ0 hp0.ne'] at h
  have hpE : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have htotal : ∫⁻ x, ‖F x‖ₑ ^ p ≤ ENNReal.ofReal ((A * g) ^ p) := by
    have hmono : Monotone fun n => (S n).indicator fun x => ‖F x‖ₑ ^ p := by
      intro m n hmn x
      refine indicator_le_indicator_of_subset (fun y hy => ?_) (fun _ => zero_le) x
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact ⟨hy.1.trans this, hy.2.trans this⟩
    have hsup (x : Vec d) : ⨆ n, (S n).indicator (fun x => ‖F x‖ₑ ^ p) x = ‖F x‖ₑ ^ p := by
      refine le_antisymm (iSup_le fun n => indicator_le_self _ _ x) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ ‖F x‖)
      refine le_iSup_of_le n ?_
      change _ ≤ (S n).indicator (fun x => ‖F x‖ₑ ^ p) x
      rw [indicator_of_mem (show x ∈ S n from
        ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩)]
    have h1 : ∫⁻ x, ‖F x‖ₑ ^ p = ⨆ n, ∫⁻ x, (S n).indicator (fun x => ‖F x‖ₑ ^ p) x := by
      rw [← lintegral_iSup (fun n => (hFm.enorm.pow_const p).indicator (hS n)) hmono]
      exact lintegral_congr fun x => (hsup x).symm
    rw [h1]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator (hS n)]
    exact hkey n
  have hGn : eLpNorm G (ENNReal.ofReal p) volume = ENNReal.ofReal g :=
    graphNodeB_eLpNorm_eq hp0 hG
  rw [hGn, ← ENNReal.ofReal_mul hA.1, eLpNorm_eq_lintegral_rpow_enorm_toReal hpE
    ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable F), ENNReal.toReal_ofReal hp0.le, one_div]
  refine (ENNReal.rpow_inv_le_iff hp0).mpr (htotal.trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA.1 hg0) hp0.le]

end IsotropicDrift.GraphNodesB

end
