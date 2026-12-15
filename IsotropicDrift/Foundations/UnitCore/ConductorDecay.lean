/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import Mathlib.MeasureTheory.Function.EssSup
import IsotropicDrift.Foundations.UnitCore.Conductor
import IsotropicDrift.Foundations.CapacityCutoff.Scale
import IsotropicDrift.Foundations.CapacityCutoff.Decay
import PDEFoundation.Measure.BallVolume
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Capacitary decay at a Harnack ball

The energy and level truncation of the potential in Section 13,
give the inverse power d−2. The Sobolev input is e.rep.sob and the
Harnack input is the zero-drift logarithmic band from Section 4, on the observation ball.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift CapacityCutoff

variable {d : ℕ}

private theorem essSup_le_of_log_band {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeBot (ae μ)] {u : X → ℝ} (hu : ∀ᵐ x ∂μ, 0 < u x) {l k C : ℝ}
    (hwidth : k - l ≤ C) (hband : ∀ᵐ x ∂μ, Real.log (u x) ∈ Icc l k) :
    essSup u μ ≤ Real.exp C * essInf u μ := by
  have hl : (fun _ => Real.exp l) ≤ᵐ[μ] u := by
    filter_upwards [hu, hband] with x hx h
    exact (Real.le_log_iff_exp_le hx).1 h.1
  have hk : u ≤ᵐ[μ] fun _ => Real.exp k := by
    filter_upwards [hu, hband] with x hx h
    exact (Real.log_le_iff_le_exp hx).1 h.2
  exact (essSup_le_of_ae_le _ hk (IsBoundedUnder.isCoboundedUnder_le ⟨_, hl⟩)).trans
    (calc
      Real.exp k ≤ Real.exp (C + l) := Real.exp_le_exp.mpr (by linarith only [hwidth])
      _ = Real.exp C * Real.exp l := Real.exp_add _ _
      _ ≤ Real.exp C * essInf u μ :=
        mul_le_mul_of_nonneg_left (le_essInf_of_ae_le _ hl
          (IsBoundedUnder.isCoboundedUnder_ge ⟨_, hk⟩)) (Real.exp_pos _).le)

private theorem harmonic_restrict_outside_conductor {B G V : Set (Vec d)}
    (hB : IsOpen B) (hG : MeasurableSet G) (hV : IsOpen V) (hVBG : V ⊆ B \ G)
    {A : CoeffField d} {κ M : ℝ} (hA : IsBoundedCoercive A B κ M)
    (p : H10Function B)
    (hp : ∀ v : H10Function B, (∀ᵐ x ∂volumeOn G, v x = 0) →
      ∫ x in B, vecDot (matVecMul (A x) (p.grad x)) (v.grad x) = 0) :
    IsWeakDivergenceFormHarmonicOn A V (p.toH1Function.restrict hV (hVBG.trans sdiff_subset)) := by
  intro φ
  let v := H10Function.ofContDiff hB φ.contDiff φ.hasCompactSupport
    (φ.tsupport_subset.trans (hVBG.trans sdiff_subset))
  have hvg : v.grad = φ.grad := by
    rw [H10Function.ofContDiff_grad]
    rfl
  have hv : ∀ᵐ x ∂volumeOn G, v x = 0 :=
    ae_restrict_of_forall_mem hG fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => (hVBG (φ.tsupport_subset h)).2 hx
  have hint := integrableOn_vecDot_of_memVectorL2On
    (hA.memVectorL2On_matVecMul p.gradMemL2) v.gradMemL2
  have heq := hp v hv
  have hz : ∀ x ∉ V, vecDot (matVecMul (A x) (p.grad x)) (φ.grad x) = 0 := by
    intro x hx
    have hg : φ.grad x = 0 := by
      funext i
      rw [WeakTestFunction.grad_apply, WeakTestFunction.partialDeriv,
        fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h))]
      rfl
    rw [hg, DGNM.vecDot_zero_right]
  have hreg : (∫ x in V, vecDot (matVecMul (A x) (p.grad x)) (φ.grad x)) = 0 := by
    rw [hvg] at heq
    have hzero : ∀ᵐ x ∂volumeOn B, x ∉ V →
        vecDot (matVecMul (A x) (p.grad x)) (φ.grad x) = 0 := Eventually.of_forall hz
    have he := setIntegral_eq_integral_of_ae_compl_eq_zero hzero
    rw [Measure.restrict_restrict hV.measurableSet,
      inter_eq_self_of_subset_left (hVBG.trans sdiff_subset)] at he
    exact he.trans heq
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hvg] at hint
    exact hint.mono_set (hVBG.trans sdiff_subset)
  · simp only [Pi.zero_apply, zero_mul, integrableOn_zero]
  · simp only [Pi.zero_apply, DGNM.vecDot_zero_left, integrableOn_zero]
  · simpa only [H1Function.restrict_grad, Pi.zero_apply, zero_mul, DGNM.vecDot_zero_left,
      integral_zero, sub_zero] using hreg

private theorem cutoff_energy_scale (hd : 3 ≤ d) (c : Vec d) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {ξ : Vec d → ℝ} (hs : tsupport ξ ⊆ euclideanBall c (1.14 * ℓ))
    (hg : ∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ ((1.12 - 1.03) * ℓ)⁻¹) :
    (∫ x, vecEuclideanNorm (classicalGradient ξ x) ^ 2) ≤
      ((volume (euclideanBall (0 : Vec d) 1)).toReal * (1.14 : ℝ) ^ d / (1.12 - 1.03) ^ 2) *
        ℓ ^ (d - 2) := by
  let R := (1.14 : ℝ) * ℓ
  let L := (((1.12 - 1.03) : ℝ) * ℓ)⁻¹
  have hR : 0 < R := mul_pos (by norm_num) hℓ
  have hz : ∀ x ∉ euclideanBall c R, vecEuclideanNorm (classicalGradient ξ x) ^ 2 = 0 := by
    intro x hx
    have hgrad : classicalGradient ξ x = 0 := by
      funext i
      rw [classicalGradient_apply, fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
      rfl
    rw [hgrad, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := euclideanBall c R)
    (f := fun x => vecEuclideanNorm (classicalGradient ξ x) ^ 2) (C := L ^ 2)
    (lt_top_iff_ne_top.mpr (volume_euclideanBall_ne_top c hR.le)) (fun x _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hg x) 2)
  refine (le_abs_self _).trans (hi.trans_eq ?_)
  rw [Measure.real, volume_euclideanBall_toReal_eq_unit_mul_of_pos c hR]
  have hh : ℓ ^ d = ℓ ^ (d - 2) * ℓ ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (show 2 ≤ d by omega)]
  dsimp only [L, R]
  rw [mul_pow, hh]
  field_simp

/-- The capacitary estimate in Section 13, from the quotient ramp
and the Harnack band on the observation ball. The available exterior volume
is the lower half of the observation ball, as in l.hierarchy(c). -/
theorem exists_conductor_potential_decay (d : ℕ) (hd : 3 ≤ d) (Λ CH : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B E : Set (Vec d)), IsOpen B → Bornology.IsBounded B → MeasurableSet E → E ⊆ B →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ → IsBoundedCoercive a B κ M →
      (∀ᵐ x ∂volumeOn E, ∀ v : Vec d,
        (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (a x) v)) →
      (∀ w : H10Function B,
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn E)).toReal ≤
          Λ * (euclideanFieldELpNormOn E 2 w.grad).toReal) →
    ∀ (c x : Vec d) (ℓ D : ℝ), 0 < ℓ → 5 * ℓ ≤ D →
      let G := euclideanClosedBall c ℓ
      let V := euclideanBall x (0.8 * D)
      let T := euclideanBall x (0.2 * D)
      G ⊆ B → V ⊆ B \ G →
      volume T / 2 ≤ volume (T ∩ E) →
      (∀ h : H1Function V, IsWeakDivergenceFormHarmonicOn a V h →
        (∀ᵐ y ∂volumeOn V, 0 < h y) →
        ∃ lo hi, hi - lo ≤ CH ∧ ∀ᵐ y ∂volumeOn T, Real.log (h y) ∈ Icc lo hi) →
    ∀ ξ : Vec d → ℝ, EucLip (((1.12 - 1.03) * ℓ)⁻¹) ξ →
      tsupport ξ ⊆ euclideanBall c (1.14 * ℓ) → tsupport ξ ⊆ B →
      (∀ y ∈ G, ξ y = 1) →
      (∀ y, vecEuclideanNorm (classicalGradient ξ y) ≤ ((1.12 - 1.03) * ℓ)⁻¹) →
      (∀ᵐ y ∂volumeOn B, classicalGradient ξ y ≠ 0 → ∀ v : Vec d,
        (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (a y) v) ∧
        vecEuclideanNorm (matVecMul (a y) v) ≤ 2 * vecEuclideanNorm v) →
    ∃ p : H10Function B,
      (∀ᵐ y ∂volumeOn G, p y = 1) ∧
      (∀ v : H10Function B, (∀ᵐ y ∂volumeOn G, v y = 0) →
        ∫ y in B, vecDot (matVecMul (a y) (p.grad y)) (v.grad y) = 0) ∧
      (∀ᵐ y ∂volumeOn B, p y ∈ Icc (0 : ℝ) 1) ∧
      essSup p.toFun (volumeOn T) ≤ C * (ℓ / D) ^ (d - 2) := by
  let ω := (volume (euclideanBall (0 : Vec d) 1)).toReal
  let K := 8 * (ω * (1.14 : ℝ) ^ d / (1.12 - 1.03) ^ 2)
  let b := ω * (0.2 : ℝ) ^ d / 2
  let C := Real.exp CH * (2 * Λ ^ 2 * K / b ^ (2 / (sobolevTwoStar d : ℝ≥0∞).toReal))
  have hω : 0 < ω := volume_euclideanBall_toReal_pos _ (by norm_num)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨C, by dsimp [C, K]; positivity, ?_⟩
  intro B E hB hBb hEm hEB a κ M hκ ha hEll hSob c x ℓ D hℓ hℓD G V T hGB hVBG hvol
    hH ξ hLip hs hξB hξG hgrad hsharp
  have hD : 0 < D := (mul_pos (by norm_num : (0 : ℝ) < 5) hℓ).trans_le hℓD
  have hL : 0 ≤ (((1.12 - 1.03) : ℝ) * ℓ)⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) hℓ.le)
  have hξc : HasCompactSupport ξ := hBb.isCompact_closure.of_isClosed_subset isClosed_closure
    (hξB.trans subset_closure)
  have hGm : MeasurableSet G := (isClosed_euclideanClosedBall c ℓ).measurableSet
  let ζ := lipH10 hB hLip hL hξc hξB
  have hζ : ∀ᵐ y ∂volumeOn G, ζ y = 1 := by
    apply ae_restrict_of_forall_mem hGm
    intro y hy
    rw [show ζ.toH1Function = lipH1 hB hLip hL hξc from lipH10_toH1Function hB hLip hL hξc hξB,
      lipH1_toFun]
    exact hξG y hy
  obtain ⟨p, hpG, hp, hpRange⟩ := exists_conductor_potential hd hB hBb hGB hκ ha ζ hζ
  refine ⟨p, hpG, hp, hpRange, ?_⟩
  have hK : (∫ y in B, vecDot (matVecMul (a y) (p.grad y)) (p.grad y)) ≤ K * ℓ ^ (d - 2) :=
    potential_energy_le_of_lipschitz_cutoff hB ha hκ.le p hpG hp hL hLip hξc hξB
      (ae_restrict_of_forall_mem hGm hξG) hsharp (cutoff_energy_scale hd c hℓ hs hgrad)
  have hTV : T ⊆ V := by
    intro y hy
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) hD)] at hy ⊢
    exact hy.trans (mul_lt_mul_of_pos_right (by norm_num) hD)
  have hVB : V ⊆ B := hVBG.trans sdiff_subset
  have hTB := hTV.trans hVB
  have hV : IsOpen V := isOpen_euclideanBall _ _
  have hvolT : volume T ≠ 0 := (volume_euclideanBall_pos _ (mul_pos (by norm_num) hD)).ne'
  let : NeBot (ae (volumeOn T)) := ae_neBot.mpr fun h => hvolT (Measure.restrict_eq_zero.mp h)
  have hv : b * D ^ d ≤ (volume (T ∩ E)).toReal := by
    have ht := ENNReal.toReal_mono ((measure_mono (inter_subset_left : T ∩ E ⊆ T)).trans_lt
      (volume_euclideanBall_ne_top x (mul_nonneg (by norm_num) hD.le)).lt_top).ne hvol
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat,
      volume_euclideanBall_toReal_eq_unit_mul_of_pos x (mul_pos (by norm_num) hD), mul_pow] at ht
    exact (show b * D ^ d = ((0.2 : ℝ) ^ d * D ^ d) * ω / 2 by dsimp [b]; ring).trans_le ht
  apply potential_essSup_le_of_shifted_harnack hd hB hBb.measure_lt_top.ne ha hκ
    inter_subset_left hTB inter_subset_right hEB hEll hSob p hpG hp (Real.exp_pos CH).le hb hD hv hK
  intro ε hε
  let : IsFiniteMeasure (volumeOn V) := isFiniteMeasure_restrict.mpr (hBb.subset hVB).measure_lt_top.ne
  let q := p.toH1Function.restrict hV hVB
  let w := q + (H1Function.const ε : H1Function V)
  have hw : IsWeakDivergenceFormHarmonicOn a V w := by
    have hq := harmonic_restrict_outside_conductor hB hGm hV hVBG ha p hp
    have hgw : w.grad = q.grad := by
      funext y
      change q.grad y + 0 = q.grad y
      rw [add_zero]
    intro φ
    obtain ⟨hi, he⟩ := hq φ
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa only [hgw] using hi.flux_integrable
    · simp only [Pi.zero_apply, zero_mul, integrableOn_zero]
    · simp only [Pi.zero_apply, DGNM.vecDot_zero_left, integrableOn_zero]
    · simp only [hgw, Pi.zero_apply, zero_mul, DGNM.vecDot_zero_left, integral_zero, sub_zero] at he ⊢
      exact he
  have hpos : ∀ᵐ y ∂volumeOn V, 0 < w y := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hVB) hpRange] with y hy
    exact add_pos_of_nonneg_of_pos hy.1 hε
  obtain ⟨l, k, hwidth, hband⟩ := hH w hw hpos
  exact essSup_le_of_log_band (ae_mono (Measure.restrict_mono_set volume hTV) hpos) hwidth hband

end IsotropicDrift.Foundations.UnitCore
