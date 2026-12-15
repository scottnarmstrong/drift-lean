/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Foundations.DeRham.WeakDivergence
public import IsotropicDrift.Foundations.SweepCore.Collar
public import IsotropicDrift.Foundations.SweepCore.OneBallOperator
import IsotropicDrift.Foundations.SweepCore.CollarData
import IsotropicDrift.Foundations.SweepCore.NeumannFlux
import IsotropicDrift.Foundations.SweepCore.ParentCurrent
import IsotropicDrift.Foundations.SweepCore.OneBallIdentity
import IsotropicDrift.Foundations.Gluing.LevelInterface

/-!
# The one-ball solenoidal correction

The supported current of Section 8 is formed by adding the Neumann
current and subtracting the segment current from the cutoff field.
The estimate of Section 8 uses the original field only off the original
ball and the larger-generation parent region.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem memLp_indicator_coordinate {U : Set (Vec d)} (hU : MeasurableSet U)
    {p : ℝ≥0∞} {F : Vec d → Vec d} (hF : VecMemLp p U F) (i : Fin d) :
    MemLp (fun x => U.indicator F x i) p volume := by
  have he : (fun x => U.indicator F x i) = U.indicator (fun x => F x i) := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      rfl
  rw [he, memLp_indicator_iff_restrict hU]
  exact hF i

private theorem ae_eq_indicator_of_zero_off_closure {c : Vec d} {R : ℝ} (hR : 0 < R)
    {F : Vec d → Vec d} (hF : ∀ x ∉ euclideanClosedBall c R, F x = 0) :
    (euclideanBall c R).indicator F =ᵐ[volume] F := by
  have ha : ∀ᵐ x ∂volume, x ∉ euclideanSphere c R := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using (Gluing.volume_euclideanSphere c hR)
  filter_upwards [ha] with x hx
  by_cases hxU : x ∈ euclideanBall c R
  · exact indicator_of_mem hxU F
  · have hxK : x ∉ euclideanClosedBall c R := by
      intro h
      apply hx
      change euclideanSqDist x c = R ^ 2
      exact le_antisymm h (le_of_not_gt hxU)
    rw [indicator_of_notMem hxU, hF x hxK]

private theorem ball_neumann_coeff_le {K A b R μ : ℝ}
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hb : 0 < b) (hμ : 0 < μ)
    (hR : R ≤ 2 * b) (hδ : μ * b / 4 ≤ R - b) :
    (K * R) * ((1 + A) * (64 / (R - b))) ≤ (512 * K * (1 + A)) * μ⁻¹ := by
  have hs : 0 < μ * b / 4 := by positivity
  have h1 : 64 / (R - b) ≤ 64 / (μ * b / 4) :=
    div_le_div_of_nonneg_left (by norm_num) hs hδ
  have h2 : K * R ≤ K * (2 * b) := mul_le_mul_of_nonneg_left hR hK
  calc
    _ ≤ (K * (2 * b)) * ((1 + A) * (64 / (μ * b / 4))) :=
      mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
        (mul_nonneg (by linarith only [hA]) (div_nonneg (by norm_num) (hs.trans_le hδ).le))
        (mul_nonneg hK (by positivity))
    _ = _ := by field_simp [hμ.ne', hb.ne']; ring

/-- One correction of Section 8, with the estimate on the
zero-extended Neumann term of Section 8. The parent alternative and its
volume ratio are supplied by the geometry at Section 7. -/
theorem exists_sweep_oneBall (hd : 2 ≤ d) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {b R μ : ℝ}, 0 < b → b < R → 0 < μ → R ≤ 2 * b →
      μ * b / 4 ≤ R - b →
      let U := euclideanBall c R
      ∀ (Ω Z : Set (Vec d)), MeasurableSet Ω → Ω ⊆ U →
        (Ω = ∅ ∨ (Ω.Nonempty ∧ MeasurableSet Z ∧ Z ⊆ U ∧
          0 < volume Z ∧ Z ⊆ sweepCenters Ω ∧ (volume U).toReal / (volume Z).toReal ≤ A)) →
        ∀ {F : Vec d → Vec d}, Measurable F → VecMemLp (2 * d : ℕ) U F → IsDivFreeOn U F →
        let H := sweepBallCurrent c b R Ω Z F
        let w := sweepBallGradient c b R Ω Z F
        VecMemLp (2 * d : ℕ) univ H ∧
          VecMemLp (2 * d : ℕ) univ w ∧ is_solenoidal H ∧
          (∀ x ∉ U, H x = 0 ∧ w x = 0) ∧
          (∀ x ∈ U \ closure Ω, F x - H x = (1 - sweepCollar c b R x) • F x - w x) ∧
          (∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            vecLpNorm p U w ≤ ENNReal.ofReal (C * μ⁻¹) *
              vecLpNorm p ((U \ Ω) \ euclideanBall c b) F) := by
  obtain ⟨K, hK, hN⟩ := exists_sweepNeumann hd
  refine ⟨512 * K * (1 + A), by positivity, ?_⟩
  intro c b R μ hb hbR hμ hR hgap U Ω Z hΩm hΩU hgeom F hFm hF hsol H w
  have hR₀ := hb.trans hbR
  have hU : MeasurableSet U := measurableSet_euclideanBall c R
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_volumeOn_euclideanBall c hR₀.le
  let P : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)
  have hP : (2 : ℝ≥0∞) ≤ P := by
    dsimp [P]
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hp₀ : 1 ≤ P := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hP
  have hp_range {p : ℝ≥0∞} (hp : p ∈ ({2, P} : Set ℝ≥0∞)) : 1 ≤ p ∧ p ≤ P := by
    rcases hp with (h | h)
    · rw [h]
      exact ⟨by norm_num, hP⟩
    · rw [mem_singleton_iff] at h
      rw [h]
      exact ⟨hp₀, le_rfl⟩
  let η := sweepCollar c b R
  let s := cutoffDivergence η F
  obtain ⟨hη, _, hηs, hη₀, _, _⟩ := sweepCollar_spec c hb hbR
  obtain ⟨hsm, hsU, _, hs₀⟩ := sweepCollar_data c hb hbR hFm hsol
  have hFs (p : ℝ≥0∞) (hp : p ≤ P) : VecMemLp p U F :=
    fun i => (hF i).mono_exponent hp
  have hSn (p : ℝ≥0∞) (hp : p ≤ P) := sweepCollar_data_bound c hb hbR hFm hsol (U \ Ω) p (hFs p hp)
  have hsLp : MemLp s P volume := (hSn P le_rfl).1
  have hsplit : ∃ (g : Vec d → ℝ) (v : Vec d → Vec d),
      g = sweepBallSource U Ω Z s ∧ v = sweepParentResponse U Ω Z s ∧
      MeanZeroOn U g ∧ MemLp g P volume ∧ (∀ x ∉ U, g x = 0) ∧
      VecMemLp P univ v ∧ has_divergence v (s - g) ∧ (∀ x ∉ closure Ω, v x = 0) ∧
      (∀ p ∈ ({2, P} : Set ℝ≥0∞),
        eLpNorm g p (volumeOn U) ≤ (1 + ENNReal.ofReal A) * eLpNorm s p (volumeOn (U \ Ω))) := by
    rcases hgeom with hΩ | ⟨hΩn, hZm, hZU, hZp, hZ, hratio⟩
    · have hh : MeanZeroOn U s := by
        unfold MeanZeroOn
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsU]
        exact hs₀
      refine ⟨s, 0, ?_, ?_, hh, hsLp, hsU, ?_, ?_, fun _ _ => rfl, fun p _ => ?_⟩
      · rw [sweepBallSource, ite_eq_left hΩ]
      · rw [sweepParentResponse, ite_eq_left hΩ]
      · intro i
        exact MemLp.zero
      · intro φ
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero,
          sub_self, neg_zero]
      · rw [hΩ, sdiff_empty]
        exact le_mul_of_one_le_left' (by simp)
    · obtain ⟨hz, hgp, hvp, hvd, hvS, hgn⟩ :=
        parentCurrent_spec hd hR₀ hΩm hΩU hΩn hZm hZU hZp hZ hsm hsU hsLp hs₀
      refine ⟨_, _, ?_, ?_, hz, hgp, ?_, hvp, hvd, hvS, ?_⟩
      · rw [sweepBallSource, ite_eq_right hΩn.ne_empty]
      · rw [sweepParentResponse, ite_eq_right hΩn.ne_empty, sweepBallSource,
          ite_eq_right hΩn.ne_empty]
      · intro x hx
        unfold balanceSweepSource sweepCenterDensity
        rw [indicator_of_notMem (fun h => hx h.1), indicator_of_notMem (fun h => hx (hZU h)),
          mul_zero, sub_zero]
      · intro p hp
        obtain ⟨h1, h2⟩ := hp_range hp
        exact (hgn p h1 (hSn p h2).1).trans
          (mul_le_mul_left (add_le_add_right (ENNReal.ofReal_le_ofReal hratio) _) _)
  obtain ⟨g, v, hge, hve, hg₀, hg, hgU, hv, hvd, hvS, hgn⟩ := hsplit
  obtain ⟨u, hu, huw, hun⟩ := hN c hR₀ (hg.restrict U) hg₀
  have hwe : w =ᵐ[volume] U.indicator u.grad := by
    change sweepNeumannResponse c R (sweepBallSource U Ω Z s) =ᵐ[volume] U.indicator u.grad
    rw [← hge]
    exact sweepNeumannResponse_eq_grad hR₀ hu
  have hwOutside (x : Vec d) (hx : x ∉ U) : w x = 0 := by
    classical
    change sweepNeumannResponse c R (sweepBallSource U Ω Z s) x = 0
    unfold sweepNeumannResponse
    rw [ite_eq_left hR₀, dite_eq_left (memLp_sweepPullback hR₀ (hge ▸ hu.1)),
      indicator_of_notMem hx]
  have hw (i : Fin d) : MemLp (fun x => w x i) P volume :=
    (memLp_congr_ae (hwe.mono fun x hx => congrFun hx i)).mpr
      (memLp_indicator_coordinate hU huw i)
  have hηF (i : Fin d) : MemLp (fun x => (η x • F x) i) P volume := by
    have hηtop : MemLp η ∞ volume := memLp_top_of_bound hη.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hη₀ x).1]
        exact (hη₀ x).2)
    have hprod : MemLp (fun x => η x * U.indicator F x i) P volume :=
      hηtop.fun_mul (memLp_indicator_coordinate hU hF i)
    refine (memLp_congr_ae ?_).mp hprod
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx, Pi.smul_apply, smul_eq_mul]
      · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hηs h))
        simp only [h0, zero_mul, zero_smul, Pi.zero_apply]
  have hwd : has_divergence w (-g) := by
    intro φ
    have he := sweepNeumann_zeroExtension_identity hu φ.contDiff φ.hasCompactSupport
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hgU x hx,
        zero_mul])] at he
    have he' : (∫ x, vecDot (w x) (classicalGradient φ x)) =
        ∫ x, g x * φ x := by
      exact (integral_congr_ae (hwe.mono fun x hx => by rw [hx])).trans he
    simpa only [vecDot, classicalGradient_apply, WeakTestFunction.partialDeriv, Pi.neg_apply,
      neg_mul, integral_neg, neg_neg] using he'
  let H₀ := fun x => η x • F x + w x - v x
  have hHe : H = U.indicator H₀ := by
    unfold H sweepBallCurrent
    change U.indicator (fun x => η x • F x + w x - sweepParentResponse U Ω Z s x) = _
    rw [← hve]
  have hv' (i : Fin d) : MemLp (fun x => v x i) P volume := by
    simpa only [Measure.restrict_univ] using hv i
  have hc (i : Fin d) : MemLp (fun x => H₀ x i) P volume :=
    ((hηF i).add (hw i)).sub (hv' i)
  have hHs : is_solenoidal H₀ :=
    oneBall_solenoidal hη hηs (fun i => (hF i).locallyIntegrable hp₀)
      (fun i => (hηF i).locallyIntegrable hp₀) (fun i => (hw i).locallyIntegrable hp₀)
      (fun i => (hv' i).locallyIntegrable hp₀) (hg.locallyIntegrable hp₀)
      (hsLp.locallyIntegrable hp₀) hsol hwd hvd
  have hHae : H =ᵐ[volume] H₀ := by
    rw [hHe]
    apply ae_eq_indicator_of_zero_off_closure hR₀
    intro x hx
    have hUx : x ∉ U := fun h => hx (euclideanBall_subset_euclideanClosedBall c R h)
    have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hUx (hηs h))
    have hVx : v x = 0 := hvS x (fun h => hx
      (closure_minimal (hΩU.trans (euclideanBall_subset_euclideanClosedBall c R))
        (isCompact_euclideanClosedBall c hR₀.le).isClosed h))
    simp only [H₀, hηx, zero_smul, hwOutside x hUx, hVx, add_zero, sub_zero]
  refine ⟨?_, ?_, ?_, fun x hx => ⟨by rw [hHe, indicator_of_notMem hx], hwOutside x hx⟩, ?_, ?_⟩
  · intro i
    rw [Measure.restrict_univ]
    exact (memLp_congr_ae (hHae.mono (fun _ h => congrFun h i))).mpr (hc i)
  · intro i
    rw [Measure.restrict_univ]
    exact hw i
  · intro φ
    refine (integral_congr_ae (hHae.mono fun x h => ?_)).trans (hHs φ)
    change ∑ i, H x i * φ.partialDeriv i x = ∑ i, H₀ x i * φ.partialDeriv i x
    rw [h]
  · intro x hx
    rw [hHe, indicator_of_mem hx.1]
    simp only [H₀, hvS x hx.2, sub_zero, sub_smul, one_smul, η]
    abel
  · intro p hp
    have hwe : vecLpNorm p U w = vecLpNorm p U u.grad := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hwe] with x hx he
      rw [he, indicator_of_mem hx]
    rw [hwe]
    calc
      _ ≤ ENNReal.ofReal (K * R) * eLpNorm g p (volumeOn U) := hun p hp
      _ ≤ ENNReal.ofReal (K * R) * ((1 + ENNReal.ofReal A) * eLpNorm s p (volumeOn (U \ Ω))) :=
        mul_le_mul_right (hgn p hp) _
      _ ≤ ENNReal.ofReal (K * R) * ((1 + ENNReal.ofReal A) * (ENNReal.ofReal (64 / (R - b)) *
          vecLpNorm p ((U \ Ω) \ euclideanBall c b) F)) :=
        mul_le_mul_right (mul_le_mul_right (hSn p (hp_range hp).2).2 _) _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hA,
          ← mul_assoc (ENNReal.ofReal (1 + A)), ← ENNReal.ofReal_mul (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (ball_neumann_coeff_le hK hA hb hμ hR hgap))
            _

end IsotropicDrift.Foundations.SweepCore
