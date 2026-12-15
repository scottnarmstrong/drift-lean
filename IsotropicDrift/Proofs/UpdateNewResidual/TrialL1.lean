/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.AnnularVolume
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.TrialNorm
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateNewResidual.GenL1
import IsotropicDrift.Proofs.UpdateNewResidual.Norms

/-!
# The `L¹` norms of an uncapped trial's annular lifts, and of `𝒥𝐪_z` (Section 11)

For a trial `z` with `S ‖1_{V_ext} 𝐪_z‖_{L̲^{2d}(B_{4S}(z))} ≤ b₀`: `𝒥𝐪_z ∈ L^{2d}(B_{2S}(z))` and
`Σ_i ‖𝐰_{zi}‖_{L¹} ≤ (n+1) D |B_{4S}| b₀ / S` (Proposition p.clearing(i), `|∇λ_i| ≤ 5/b_i`, the
annuli of one generation being disjoint).
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- **The annular lifts of an uncapped trial** (Section 11). -/
theorem newres_trial_L1 (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ D : ℝ, 0 ≤ D ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ)
        (z : Fin d → ℤ) (b₀ : ℝ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) →
      IsDirichletSolution (eBall (latticePoint z) (6 * S))
        (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (jQ p kit dat n σ Pm st ω ν z) ∧
      (∀ i ∈ annIndex p st S z,
        (∀ᵐ x ∂volume, x ∉ clearAplus i.center i.radius →
          liftZI p kit dat n σ Pm st ω ν z i x = 0) ∧
        AEStronglyMeasurable (liftZI p kit dat n σ Pm st ω ν z i) volume) ∧
      (0 ≤ b₀ →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
        (vecIndicator (Vext p st.labels) (trialQ p dat n σ Pm st ω ν z)) ≤ ENNReal.ofReal b₀ →
      (∑ᶠ i ∈ annIndex p st S z, ∫⁻ x, ENNReal.ofReal
          (vecEuclideanNorm (liftZI p kit dat n σ Pm st ω ν z i x))) ≤
        ENNReal.ofReal (D * (1 + (n : ℝ)) * b₀ / S) * volume (eBall (latticePoint z) (4 * S)) ∧
      (∫⁻ x in eBall (latticePoint z) (4 * S), ENNReal.ofReal
          (vecEuclideanNorm (jQ p kit dat n σ Pm st ω ν z x))) ≤
        ENNReal.ofReal ((1 + D * (1 + (n : ℝ))) * b₀ / S) * volume (eBall (latticePoint z) (4 * S))) := by
  obtain ⟨V, hV, hConvert⟩ := exists_clearAnnulus_lp_conversion (d := d) (by omega)
  let e : ℝ≥0∞ := (2 * d : ℕ)
  let L := V * ENNReal.ofReal (5 * κ.C)
  have hLtop : L ≠ ∞ := ENNReal.mul_ne_top hV.ne ENNReal.ofReal_ne_top
  refine ⟨L.toReal, ENNReal.toReal_nonneg, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (annIndex_finite hd)
    (ForHierarchyScales.and (oldRoots_clearAplus_disjoint hd)
    (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (piAnn_continuous_and_bounds hd) (update_lift_clearDomain hd)))))))
  intro K α T ⟨hscale, hfinite, hdisj, hclear, hRamp, hPi, hDomain⟩ E η Λ kit dat n σ Pm st ω ν
    z b₀
  dsimp only
  intro hKit hstand hH hD hq htrial
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  let q := trialQ p dat n σ Pm st ω ν z
  let Q := jQ p kit dat n σ Pm st ω ν z
  let F := vecIndicator (Vext p st.labels) q
  let U := eBall (latticePoint z) (4 * S)
  let B := eBall (latticePoint z) (2 * S)
  let I := annIndex p st S z
  let w (i : Label d) := liftZI p kit dat n σ Pm st ω ν z i
  obtain ⟨hs, _, _, hroot⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hSB : 0 < 2 * S := by positivity
  have hS4 : 0 < 4 * S := by positivity
  obtain ⟨hPiC, hPiRange, hPiZero⟩ := hPi n st hH p
  have hFixed := oldBalls_isFixedObstacleBalls p n st hH
  have hVm : MeasurableSet (Vext p st.labels) := isClosed_closure.isOpen_compl.measurableSet
  have hFm : AEStronglyMeasurable F (volume.restrict U) :=
    (AEMeasurable.of_eval (fun j => (hq j).aemeasurable)).aestronglyMeasurable.indicator hVm
  have hIF := hfinite n st hH p S z
  have hLift (i : Label d) (hi : i ∈ I) := by
    have hdom := hDomain n st hH p dat σ Pm ω ν z i hi (hroot i hi.1).1
      (hD i hi.1).1 (hD i hi.1).2 hq htrial
    have hgrad := lamAnn_weak_gradient_le_of_ramp_support p st hi.1 (hroot i hi.1).1
      (hRamp n st hH p i hi.1) (hD i hi.1).1 (hD i hi.1).2
    exact liftZI_support_and_avgLpNorm_le κ p kit dat n σ Pm st ω ν z i hKit hstand
      hFixed (hclear E η Λ n st hH i hi.1) hdom
      ((hgrad.mono fun _ hy => hy.1).filter_mono (ae_mono Measure.restrict_le_self))
  have hbound : ∀ i ∈ I, vecLpNorm e (clearAplus i.center i.radius) (w i) ≤
      L * vecLpNorm e (clearA i.center i.radius) F :=
    fun i hi => hConvert i.center (hroot i hi.1).1 _ _ _ (hLift i hi).2.2
  have hAU (i : Label d) (hi : i ∈ I) : clearA i.center i.radius ⊆ U := by
    intro x hx
    have hx' : vecEuclideanNorm (x - i.center) < 1.60 * i.radius := hx.2
    exact hi.2 (subset_closure (hx'.trans (by linarith only [(hroot i hi.1).1])))
  have hApU (i : Label d) (hi : i ∈ I) : clearAplus i.center i.radius ⊆ U := by
    intro x hx
    exact hi.2 (subset_closure hx.2)
  have hUm : MeasurableSet U :=
    (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hwm (i : Label d) (hi : i ∈ I) : AEStronglyMeasurable (w i) volume :=
    (AEMeasurable.of_eval (fun j => by
      simpa only [Measure.restrict_univ] using ((hLift i hi).1 j).aemeasurable)).aestronglyMeasurable
  have hep : ENNReal.ofReal (((2 * d : ℕ) : ℝ)) = e := ENNReal.ofReal_natCast _
  have hjmem : VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
      (jQ p kit dat n σ Pm st ω ν z) := by
    intro j
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top _ _).lt_top⟩
    have hPiTop : MemLp (piAnn p st) ⊤ (volume.restrict U) :=
      memLp_top_of_bound hPiC.aestronglyMeasurable 1 (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hPiRange x).1]
        exact (hPiRange x).2)
    have hw : MemLp (fun x => ∑ i ∈ hIF.toFinset, w i x j) e (volume.restrict U) := by
      refine memLp_finsetSum _ fun i hi => ?_
      apply (((hLift i (hIF.mem_toFinset.mp hi)).1 j).mono_measure
        (Measure.restrict_mono (subset_univ U) le_rfl)).mono_exponent
      change (↑(2 * d) : ℝ≥0∞) ≤ ↑(4 * d)
      exact_mod_cast (show 2 * d ≤ 4 * d by omega)
    have heq : (fun x => Q x j) =
        fun x => piAnn p st x * q x j - ∑ i ∈ hIF.toFinset, w i x j := by
      funext x
      change (piAnn p st x • q x - (∑ᶠ i ∈ I, w i x)) j = _
      rw [finsum_mem_eq_finite_toFinset_sum _ hIF, Pi.sub_apply, Finset.sum_apply]
      rfl
    rw [heq]
    exact (hPiTop.mul (r := e) (hq j)).sub hw
  refine ⟨hjmem, fun i hi => ⟨(hLift i hi).2.1, hwm i hi⟩, fun hb₀ hcap => ?_⟩
  have hmemI : ∀ i ∈ hIF.toFinset, i ∈ I := fun i hi => hIF.mem_toFinset.mp hi
  have hvol0 : volume U ≠ 0 := volume_eBall_pos _ hS4
  have hvolT : volume U ≠ ⊤ := volume_eBall_ne_top _ _
  have havg : vecAvgLpNorm e U F ≤ ENNReal.ofReal (b₀ / S) := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hS).ne' ENNReal.ofReal_ne_top).mp
    rw [← ENNReal.ofReal_mul hS.le, mul_comm S, div_mul_cancel₀ _ hS.ne']
    exact hcap
  have hsumL1 : (∑ᶠ i ∈ I, ∫⁻ x, ENNReal.ofReal (vecEuclideanNorm (w i x))) ≤
      ENNReal.ofReal (L.toReal * (1 + (n : ℝ)) * b₀ / S) * volume U := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hIF]
    have h := newres_gen_L1_le (p := ((2 * d : ℕ) : ℝ))
      (by exact_mod_cast (show 1 ≤ 2 * d by omega)) n (t := hIF.toFinset) (w := w) (U := U)
      (U' := U) (F := F) (C := L)
      (fun i hi => ⟨(hroot i (hmemI i hi).1).1, (hroot i (hmemI i hi).1).2.1⟩)
      (fun i hi j hj => hdisj n st hH p i (hmemI i hi).1 j (hmemI j hj).1)
      (fun i hi => hAU i (hmemI i hi)) (fun i hi => hApU i (hmemI i hi)) hUm hFm
      (fun i hi => hwm i (hmemI i hi)) (fun i hi => (hLift i (hmemI i hi)).2.1)
      (fun i hi => by rw [hep]; exact hbound i (hmemI i hi))
    rw [hep] at h
    refine h.trans ?_
    have hnorm : vecLpNorm e U F = volume U ^ (1 / e).toReal * vecAvgLpNorm e U F :=
      to_normed_update_ball hS4 F
    have hexp : (1 / e).toReal = 1 / ((2 * d : ℕ) : ℝ) := by
      change (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = _
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
    have hpow : volume U ^ (1 / ((2 * d : ℕ) : ℝ)) * volume U ^ (1 - 1 / ((2 * d : ℕ) : ℝ)) =
        volume U := by
      rw [← ENNReal.rpow_add _ _ hvol0 hvolT]
      simp
    have hb : 0 ≤ b₀ / S := div_nonneg hb₀ hS.le
    have hLe : ENNReal.ofReal (L.toReal * (1 + (n : ℝ)) * b₀ / S) =
        L * ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (b₀ / S) := by
      rw [mul_div_assoc, ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (by positivity)),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hLtop,
        ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _)]
      simp [add_comm]
    rw [hLe, hnorm, hexp]
    calc ((n : ℝ≥0∞) + 1) * (L * (volume U ^ (1 / ((2 * d : ℕ) : ℝ)) * vecAvgLpNorm e U F)) *
          volume U ^ (1 - 1 / ((2 * d : ℕ) : ℝ))
        ≤ ((n : ℝ≥0∞) + 1) * (L * (volume U ^ (1 / ((2 * d : ℕ) : ℝ)) * ENNReal.ofReal (b₀ / S))) *
          volume U ^ (1 - 1 / ((2 * d : ℕ) : ℝ)) := by gcongr
      _ = L * ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (b₀ / S) *
          (volume U ^ (1 / ((2 * d : ℕ) : ℝ)) * volume U ^ (1 - 1 / ((2 * d : ℕ) : ℝ))) := by
        ring
      _ = _ := by rw [hpow]
  refine ⟨hsumL1, ?_⟩
  · have hpt : ∀ x, ENNReal.ofReal (vecEuclideanNorm (Q x)) ≤
        ENNReal.ofReal (vecEuclideanNorm (F x)) +
          ∑ i ∈ hIF.toFinset, ENNReal.ofReal (vecEuclideanNorm (w i x)) := by
      intro x
      have h1 : vecEuclideanNorm (piAnn p st x • q x) ≤ vecEuclideanNorm (F x) := by
        by_cases hxV : x ∈ Vext p st.labels
        · simp only [F, vecIndicator, hxV, ite_true, vecEuclideanNorm_smul]
          rw [abs_of_nonneg (hPiRange x).1]
          exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hPiRange x).2
        · rw [hPiZero x hxV, zero_smul, vecEuclideanNorm_eq_zero_iff.mpr rfl]
          exact vecEuclideanNorm_nonneg _
      have h2 : vecEuclideanNorm (Q x) ≤ vecEuclideanNorm (F x) +
          ∑ i ∈ hIF.toFinset, vecEuclideanNorm (w i x) := by
        change vecEuclideanNorm (piAnn p st x • q x - ∑ᶠ i ∈ I, w i x) ≤ _
        rw [finsum_mem_eq_finite_toFinset_sum _ hIF, sub_eq_add_neg]
        refine (vecEuclideanNorm_add_le _ _).trans (add_le_add h1 ?_)
        rw [vecEuclideanNorm_neg]
        exact newres_norm_sum_le _ _
      calc ENNReal.ofReal (vecEuclideanNorm (Q x)) ≤ ENNReal.ofReal (vecEuclideanNorm (F x) +
            ∑ i ∈ hIF.toFinset, vecEuclideanNorm (w i x)) := ENNReal.ofReal_le_ofReal h2
        _ = _ := by
          rw [ENNReal.ofReal_add (vecEuclideanNorm_nonneg _)
            (Finset.sum_nonneg fun _ _ => vecEuclideanNorm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg fun _ _ => vecEuclideanNorm_nonneg _]
    have he1 : (1 : ℝ≥0∞) ≤ e := by
      change (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞)
      exact_mod_cast (show 1 ≤ 2 * d by omega)
    have hFm' : AEStronglyMeasurable (fun x => vecEuclideanNorm (F x)) (volume.restrict U) :=
      continuous_vecEuclideanNorm.comp_aestronglyMeasurable hFm
    have hFL1 : ∫⁻ x in U, ENNReal.ofReal (vecEuclideanNorm (F x)) ≤
        ENNReal.ofReal (b₀ / S) * volume U := by
      have h1 : ∫⁻ x in U, ENNReal.ofReal (vecEuclideanNorm (F x)) =
          eLpNorm (fun x => vecEuclideanNorm (F x)) 1 (volume.restrict U) := by
        rw [eLpNorm_one_eq_lintegral_enorm hFm']
        simp only [Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)]
      rw [h1]
      have hhol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U)
        (p := 1) (q := e) he1 hFm'
      have hep' : e.toReal = ((2 * d : ℕ) : ℝ) := ENNReal.toReal_natCast _
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, hep'] at hhol
      refine hhol.trans ?_
      have hnorm : vecLpNorm e U F = volume U ^ (1 / e).toReal * vecAvgLpNorm e U F :=
        to_normed_update_ball hS4 F
      have hexp : (1 / e).toReal = 1 / ((2 * d : ℕ) : ℝ) := by
        change (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = _
        rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
      have hpow : volume U ^ (1 / ((2 * d : ℕ) : ℝ)) * volume U ^ (1 - 1 / ((2 * d : ℕ) : ℝ)) =
          volume U := by
        rw [← ENNReal.rpow_add _ _ hvol0 hvolT]
        simp
      change vecLpNorm e U F * volume U ^ (1 - 1 / ((2 * d : ℕ) : ℝ)) ≤ _
      rw [hnorm, hexp]
      calc volume U ^ (1 / ((2 * d : ℕ) : ℝ)) * vecAvgLpNorm e U F *
            volume U ^ (1 - 1 / ((2 * d : ℕ) : ℝ))
          ≤ volume U ^ (1 / ((2 * d : ℕ) : ℝ)) * ENNReal.ofReal (b₀ / S) *
            volume U ^ (1 - 1 / ((2 * d : ℕ) : ℝ)) := by gcongr
        _ = ENNReal.ofReal (b₀ / S) * (volume U ^ (1 / ((2 * d : ℕ) : ℝ)) *
            volume U ^ (1 - 1 / ((2 * d : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hpow]
    have hb : 0 ≤ b₀ / S := div_nonneg hb₀ hS.le
    calc ∫⁻ x in U, ENNReal.ofReal (vecEuclideanNorm (Q x)) ≤
          ∫⁻ x in U, (ENNReal.ofReal (vecEuclideanNorm (F x)) +
            ∑ i ∈ hIF.toFinset, ENNReal.ofReal (vecEuclideanNorm (w i x))) :=
          lintegral_mono hpt
      _ = (∫⁻ x in U, ENNReal.ofReal (vecEuclideanNorm (F x))) +
          ∑ i ∈ hIF.toFinset, ∫⁻ x in U, ENNReal.ofReal (vecEuclideanNorm (w i x)) := by
          rw [lintegral_add_left' hFm'.aemeasurable.ennreal_ofReal,
            lintegral_finsetSum' _ (fun i hi => (continuous_vecEuclideanNorm.comp_aestronglyMeasurable
              (hwm i (hmemI i hi))).aemeasurable.ennreal_ofReal.restrict)]
      _ ≤ ENNReal.ofReal (b₀ / S) * volume U +
          ∑ i ∈ hIF.toFinset, ∫⁻ x, ENNReal.ofReal (vecEuclideanNorm (w i x)) :=
          add_le_add hFL1 (Finset.sum_le_sum fun i _ => setLIntegral_le_lintegral _ _)
      _ ≤ ENNReal.ofReal (b₀ / S) * volume U +
          ENNReal.ofReal (L.toReal * (1 + (n : ℝ)) * b₀ / S) * volume U := by
          refine add_le_add le_rfl ?_
          rw [← finsum_mem_eq_finite_toFinset_sum _ hIF]
          exact hsumL1
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add hb (by positivity)]
          congr 2
          ring

end IsotropicDrift.Construction

end
