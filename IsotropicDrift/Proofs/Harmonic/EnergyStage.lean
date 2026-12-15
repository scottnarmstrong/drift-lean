/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Harmonic.EnergyCutoff
public import IsotropicDrift.Proofs.Harmonic.EnergyCore
public import IsotropicDrift.Proofs.Harmonic.FluxTests
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.Harmonic.Pairing
import IsotropicDrift.Proofs.Harmonic.FieldFacts
import PDEFoundation.Sobolev.H1.MeanEnergyOperator
import PDEFoundation.PDE.HarmonicMeanValueLocal
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import PDEFoundation.Ambient.EllipticNormalization

/-!
# The energy estimate for the harmonic comparison

Section 8 in unnormalized form: with the two flattened cutoffs of `EnergyCutoff` the equations
of `h` and of the harmonic function `g` are subtracted, and `harmonic_energy_core` bounds
the result.
-/

public section

open PDE PDE.Ch4Infra Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening Foundations.HarnackCore

variable {d : ℕ}

/-- The energy estimate of Section 8 in unnormalized form. `T` is the contrast, `M` the
sup bound of `∇g`, `ε` the `L²` distance of the fill and `g`, `V` the union of the
sampling balls. -/
theorem exists_harmonic_energy_estimate (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) {s : ℝ}, 0 < s → ∀ {K : Set (Vec d)}, IsClosed K →
      ∀ {ι : Type*} [Fintype ι] (A : SamplingFamily d ι (eBall x (1.6 * s)) 4.5),
      K ∩ eBall x (1.58 * s) ⊆ A.coreUnion → (∀ i, A.radius i ≤ 0.0015 * s) →
      ∀ (h : H1Function (eBall x (4 * s))) (a : Vec d → Mat d),
      (∀ ψ : H10Function (eBall x (4 * s)),
        ∫ y in eBall x (4 * s), vecDot (matVecMul (a y) (h.grad y)) (ψ.grad y) = 0) →
      AEStronglyMeasurable a (volume.restrict (eBall x (4 * s))) →
      (∃ Ma : ℝ, ∀ᵐ y ∂volume.restrict (eBall x (4 * s)), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (a y) ξ) ≤ Ma * vecEuclideanNorm ξ) →
      (∀ᵐ y ∂volume.restrict (eBall x (4 * s)), ∀ ξ : Vec d,
        0 ≤ vecDot ξ (matVecMul (symmPart (a y)) ξ)) →
      ∀ {T : ℝ}, 0 ≤ T → T ≤ 1 / 2 →
      (∀ᵐ y ∂volume.restrict (eBall x (4 * s) \ K), OpNormLe (a y - 1) T) →
      ∀ (H : H1Function (eBall x (1.6 * s))),
      EqOn H.toFun h.toFun (eBall x (1.6 * s) \ K) →
      ∀ {g : Vec d → ℝ} {M ε : ℝ}, 0 ≤ M → 0 ≤ ε →
      ContDiffOn ℝ (⊤ : ℕ∞) g (eBall x (1.55 * s)) →
      (∀ y ∈ eBall x (1.55 * s), euclideanCoordLaplacian g y = 0) →
      (∀ y ∈ eBall x (1.51 * s), vecEuclideanNorm (classicalGradient g y) ≤ M) →
      eLpNorm (fun y => H y - g y) 2 (volumeOn (eBall x (1.55 * s))) ≤ ENNReal.ofReal ε →
      Real.sqrt (∫ y in eBall x (1.45 * s),
          (Kᶜ.indicator (fun y => vecNormSq (h.grad y - classicalGradient g y)) y +
            K.indicator (fun y => vecDot (h.grad y)
              (matVecMul (symmPart (a y)) (h.grad y))) y)) ≤
        C * (T * M * Real.sqrt (volume (eBall x (1.6 * s))).toReal +
          M * (volume (⋃ i, A.ball i)).toReal ^ (1 / 2 : ℝ) + ε / s +
          Real.sqrt (M * (volume (⋃ i, A.ball i)).toReal ^ (1 / 2 : ℝ) *
            (vecLpNorm 2 (eBall x (1.6 * s)) H.grad).toReal)) := by
  obtain ⟨Cc, hCc, hcut⟩ := exists_harmonic_energy_cutoffs hd
  refine ⟨5 + 6 * (1 + Cc + 0.006 * Real.sqrt d * Cc) + 12 * Cc, by positivity, ?_⟩
  intro x s hs K hK ι _ A hcore hrad h a hweakB4 haM ⟨Ma, hMa⟩ hpos T hT0 hT hnear H hHeq g M ε hM
    hε0 hg hh hgrad hl2
  have hs16 : 0 < 1.6 * s := by positivity
  have hs4 : 0 < 4 * s := by positivity
  have hΩ : IsOpen (eBall x (1.6 * s)) := isOpen_eBall x hs16
  have hΩ4 : eBall x (1.6 * s) ⊆ eBall x (4 * s) :=
    eBall_mono_radius x (by linarith only [hs])
  have hfin : IsFiniteMeasure (volumeOn (eBall x (1.6 * s))) := ⟨by
    rw [volumeOn, Measure.restrict_apply_univ]
    exact (volume_eBall_ne_top x hs16).lt_top⟩
  obtain ⟨χ, v, ⟨Lχ, hLχ, hlip⟩, hχ01, hχ1, hχ0, hgv, hχae, hbounds⟩ :=
    hcut x hs A hrad g hg hM hgrad
  have hW : IsOpen (eBall x (1.55 * s)) := isOpen_eBall x (by positivity)
  have hU1 : IsOpen (eBall x (1.51 * s)) := isOpen_eBall x (by positivity)
  have hbb : ∀ {r R : ℝ}, r ≤ R → eBall x (r * s) ⊆ eBall x (R * s) := fun hrR =>
    eBall_mono_radius x (mul_le_mul_of_nonneg_right hrR hs.le)
  have hVm : MeasurableSet (⋃ i, A.ball i) :=
    (isOpen_iUnion fun i => isOpen_euclideanBall _ _).measurableSet
  have hVsub : (⋃ i, A.ball i) ⊆ eBall x (1.6 * s) :=
    iUnion_subset fun i => subset_closure.trans (A.closure_subset i)
  have hVfin : volumeOn (eBall x (1.6 * s)) (⋃ i, A.ball i) ≠ ⊤ :=
    measure_ne_top _ _
  have hres : volumeOn (eBall x (1.6 * s)) = volume.restrict (eBall x (1.6 * s)) := rfl
  have hμ4 : volumeOn (eBall x (1.6 * s)) ≤ volumeOn (eBall x (4 * s)) :=
    Measure.restrict_mono hΩ4 le_rfl
  -- derivative of `g` and the fields
  have hcg : ContinuousOn (classicalGradient g) (eBall x (1.55 * s)) :=
    continuousOn_pi.mpr fun i =>
      (contDiffOn_euclideanCoordDeriv_and_harmonic hW hg hh i).1.continuousOn
  have hU1W : eBall x (1.51 * s) ⊆ eBall x (1.55 * s) := hbb (by norm_num)
  have hWΩ : eBall x (1.55 * s) ⊆ eBall x (1.6 * s) := hbb (by norm_num)
  obtain ⟨q, hqdef⟩ : ∃ q : Vec d → Vec d,
      q = (eBall x (1.51 * s)).indicator (classicalGradient g) := ⟨_, rfl⟩
  obtain ⟨gg, hggdef⟩ : ∃ gg : Vec d → ℝ, gg = (eBall x (1.55 * s)).indicator g := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : Vec d → Vec d, J = fun y => matVecMul (a y) (h.grad y) := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e : Vec d → ℝ,
      e = (eBall x (1.55 * s)).indicator (fun y => |H y - g y|) := ⟨_, rfl⟩
  have hmA : AEMeasurable a (volumeOn (eBall x (1.6 * s))) :=
    (aemeasurable_mat_of_aestronglyMeasurable haM).mono_measure hμ4
  have hpm : AEMeasurable h.grad (volumeOn (eBall x (1.6 * s))) :=
    (aemeasurable_of_gradMemL2On h.gradMemL2).mono_measure hμ4
  have hJm : AEMeasurable J (volumeOn (eBall x (1.6 * s))) := by
    rw [hJdef]; exact aemeasurable_matVecMul hmA hpm
  have hPm : AEMeasurable H.grad (volumeOn (eBall x (1.6 * s))) :=
    aemeasurable_of_gradMemL2On H.gradMemL2
  have hqm : AEMeasurable q (volumeOn (eBall x (1.6 * s))) := by
    rw [hqdef]
    refine (aemeasurable_indicator_iff hU1.measurableSet).mpr ?_
    refine (((hcg.mono hU1W).aemeasurable (μ := volume) hU1.measurableSet)).mono_measure ?_
    rw [hres, Measure.restrict_restrict hU1.measurableSet]
    exact Measure.restrict_mono inter_subset_left le_rfl
  have hrm : AEMeasurable v.grad (volumeOn (eBall x (1.6 * s))) :=
    aemeasurable_of_gradMemL2On v.gradMemL2
  have htm : AEMeasurable (classicalGradient χ.toFun) (volumeOn (eBall x (1.6 * s))) :=
    (aemeasurable_of_gradMemL2On χ.gradMemL2).congr hχae
  have hχm : AEMeasurable χ.toFun (volumeOn (eBall x (1.6 * s))) :=
    (hlip.continuous hLχ).measurable.aemeasurable
  have hum : AEMeasurable h.toFun (volumeOn (eBall x (1.6 * s))) :=
    h.memL2.aestronglyMeasurable.aemeasurable.mono_measure hμ4
  have hHm : AEMeasurable H.toFun (volumeOn (eBall x (1.6 * s))) :=
    H.memL2.aestronglyMeasurable.aemeasurable
  have hgm : AEMeasurable gg (volumeOn (eBall x (1.6 * s))) := by
    rw [hggdef]
    refine (aemeasurable_indicator_iff hW.measurableSet).mpr ?_
    refine ((hg.continuousOn.aemeasurable (μ := volume) hW.measurableSet)).mono_measure ?_
    rw [hres, Measure.restrict_restrict hW.measurableSet]
    exact Measure.restrict_mono inter_subset_left le_rfl
  have hvm : AEMeasurable v.toFun (volumeOn (eBall x (1.6 * s))) :=
    v.memL2.aestronglyMeasurable.aemeasurable
  have hpL : MemLp (fun y => vecEuclideanNorm (h.grad y)) 2 (volumeOn (eBall x (1.6 * s))) :=
    ((h.gradMemL2).memLp_vecEuclideanNorm).mono_measure hμ4
  have hJG : GradMemL2On (eBall x (1.6 * s)) J := by
    have := memVectorL2On_matVecMul_of_ae_operator_bound (U := eBall x (4 * s))
      (a := a) (G := h.grad) (delta := max Ma 0) h.gradMemL2
      (aestronglyMeasurable_entry haM) (le_max_right _ _)
      (hMa.mono fun y hy ξ => (hy ξ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _)))
    rw [hJdef]
    exact gradMemL2On_mono hΩ4 this
  have hJL := hJG.memLp_vecEuclideanNorm
  have hrL := v.gradMemL2.memLp_vecEuclideanNorm
  have huvL : MemLp (fun y => h.toFun y - v.toFun y) 2 (volumeOn (eBall x (1.6 * s))) :=
    (h.memL2.mono_measure hμ4).sub v.memL2
  have hHvL : MemLp (fun y => H.toFun y - v.toFun y) 2 (volumeOn (eBall x (1.6 * s))) :=
    H.memL2.sub v.memL2
  have hPL := H.gradMemL2.memLp_vecEuclideanNorm
  -- the cutoff `χ`
  have hχsupp : tsupport χ.toFun ⊆ closure (eBall x (1.49 * s)) := by
    unfold tsupport
    refine closure_minimal (fun y hy => subset_closure ?_) isClosed_closure
    by_contra hn
    exact hy (hχ0 y hn)
  have hχc : HasCompactSupport χ.toFun :=
    (eBall_closure_compact x (by positivity : 0 < 1.49 * s)).of_isClosed_subset
      (isClosed_tsupport _) hχsupp
  have hχΩ : tsupport χ.toFun ⊆ eBall x (1.6 * s) :=
    hχsupp.trans (eBall_closure_subset x (by positivity) (by linarith only [hs]))
  have hχU1 : tsupport χ.toFun ⊆ eBall x (1.51 * s) :=
    hχsupp.trans (eBall_closure_subset x (by positivity) (by linarith only [hs]))
  have hχb : ∀ y, |χ.toFun y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hχ01 y).1]; exact (hχ01 y).2
  have hχ149 : ∀ y, χ.toFun y ≠ 0 → y ∈ eBall x (1.49 * s) := fun y hy => by
    by_contra hn; exact hy (hχ0 y hn)
  -- the two test equations
  have hweakΩ : ∀ ψ : H10Function (eBall x (1.6 * s)),
      ∫ y in eBall x (1.6 * s), vecDot (J y) (ψ.grad y) = 0 := by
    rw [hJdef]; exact harmonic_weak_flux_restrict (isOpen_eBall x hs4) hΩ hΩ4 hweakB4
  have hFh0 : ∫ y, vecDot (J y) (χ.toFun y ^ 2 • (h.grad y - v.grad y) +
      (2 * χ.toFun y * (h.toFun y - v.toFun y)) • classicalGradient χ.toFun y)
        ∂(volumeOn (eBall x (1.6 * s))) = 0 :=
    harmonic_flux_test_h hΩ hJG hweakΩ (h.restrict hΩ hΩ4 - v) hlip hLχ hχb hχc hχΩ
  have hFgU : ∫ y in eBall x (1.51 * s), vecDot (classicalGradient g y)
      (χ.toFun y ^ 2 • (H.grad y - v.grad y) +
        (2 * χ.toFun y * (H.toFun y - v.toFun y)) • classicalGradient χ.toFun y) = 0 := by
    have : IsFiniteMeasure (volume.restrict (eBall x (1.51 * s))) := ⟨by
      rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top x (by positivity)).lt_top⟩
    have hF : GradMemL2On (eBall x (1.51 * s)) (classicalGradient g) := fun i => by
      refine MemLp.of_bound (C := M) ?_ ?_
      · exact ((contDiffOn_euclideanCoordDeriv_and_harmonic hW hg hh i).1.continuousOn.mono
          hU1W).aestronglyMeasurable hU1.measurableSet
      · refine (ae_restrict_iff' hU1.measurableSet).mpr (ae_of_all _ fun y hy => ?_)
        rw [Real.norm_eq_abs]
        exact (abs_apply_le_vecEuclideanNorm (classicalGradient g y) i).trans (hgrad y hy)
    exact harmonic_flux_test_g hU1 (hg.mono hU1W) (fun y hy => hh y (hU1W hy)) hF
      (H.restrict hU1 (hbb (by norm_num)) - v.restrict hU1 (hbb (by norm_num)))
      hlip hLχ hχb hχc hχU1
  have hFg0 : ∫ y, vecDot (q y) (χ.toFun y ^ 2 • (H.grad y - v.grad y) +
      (2 * χ.toFun y * (H.toFun y - v.toFun y)) • classicalGradient χ.toFun y)
        ∂(volumeOn (eBall x (1.6 * s))) = 0 := by
    have hpt : ∀ y, vecDot (q y) (χ.toFun y ^ 2 • (H.grad y - v.grad y) +
        (2 * χ.toFun y * (H.toFun y - v.toFun y)) • classicalGradient χ.toFun y) =
        (eBall x (1.51 * s)).indicator (fun y => vecDot (classicalGradient g y)
          (χ.toFun y ^ 2 • (H.grad y - v.grad y) +
            (2 * χ.toFun y * (H.toFun y - v.toFun y)) • classicalGradient χ.toFun y)) y := by
      intro y
      rw [hqdef]
      by_cases hy : y ∈ eBall x (1.51 * s)
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
        simp [vecDot]
    simp only [hpt]
    rw [integral_indicator hU1.measurableSet, volumeOn, Measure.restrict_restrict hU1.measurableSet,
      inter_eq_left.mpr (hbb (by norm_num))]
    exact hFgU
  -- almost-everywhere facts
  have hEu : ∀ᵐ y ∂volumeOn (eBall x (1.6 * s)), y ∉ K →
      h.toFun y = H.toFun y ∧ H.grad y = h.grad y := by
    have hae := harmonic_grad_ae_eq_on (hΩ.sdiff hK) (sdiff_subset) ((sdiff_subset).trans hΩ4)
      H h hHeq
    have hae' : ∀ᵐ y ∂volume.restrict (eBall x (1.6 * s) \ K), H.grad y = h.grad y := hae
    rw [(ae_restrict_iff' (hΩ.sdiff hK).measurableSet)] at hae'
    rw [hres, ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hae'] with y hy hyΩ hyK
    exact ⟨(hHeq ⟨hyΩ, hyK⟩).symm, hy ⟨hyΩ, hyK⟩⟩
  have hKr : ∀ᵐ y ∂volumeOn (eBall x (1.6 * s)), y ∈ K → χ.toFun y ≠ 0 →
      v.grad y = 0 ∧ classicalGradient χ.toFun y = 0 := by
    filter_upwards [hbounds, hχae] with y hb hca hyK hne
    have hy58 : y ∈ eBall x (1.58 * s) := hbb (by norm_num) (hχ149 y hne)
    obtain ⟨hχg, hvg⟩ := hb.2.2.1 (hcore ⟨hyK, hy58⟩)
    exact ⟨hvg, by rw [← hca, hχg]⟩
  have hJp : ∀ᵐ y ∂volumeOn (eBall x (1.6 * s)), y ∉ K →
      vecEuclideanNorm (J y - h.grad y) ≤ T * vecEuclideanNorm (h.grad y) := by
    have hn := (ae_restrict_iff' ((isOpen_eBall x hs4).measurableSet.diff hK.measurableSet)).mp
      hnear
    rw [volumeOn, ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hn] with y hy hyΩ hyK
    rw [hJdef]
    change vecEuclideanNorm (matVecMul (a y) (h.grad y) - h.grad y) ≤ _
    rw [matVecMul_sub_one]
    exact hy ⟨hΩ4 hyΩ, hyK⟩ _
  have ht : ∀ᵐ y ∂volumeOn (eBall x (1.6 * s)),
      vecEuclideanNorm (classicalGradient χ.toFun y) ≤ Cc * s⁻¹ := by
    filter_upwards [hbounds, hχae] with y hb hca
    rw [← hca]; exact hb.1
  have hq : ∀ y, χ.toFun y ≠ 0 → vecEuclideanNorm (q y) ≤ M := fun y hne => by
    rw [hqdef, indicator_of_mem (hbb (by norm_num) (hχ149 y hne))]
    exact hgrad y (hbb (by norm_num) (hχ149 y hne))
  have hKV : ∀ y, y ∈ K → χ.toFun y ≠ 0 → y ∈ ⋃ i, A.ball i := fun y hyK hne => by
    have hy58 : y ∈ eBall x (1.58 * s) := hbb (by norm_num) (hχ149 y hne)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcore ⟨hyK, hy58⟩)
    exact mem_iUnion.mpr ⟨i, A.core_subset i hi⟩
  have heu : ∀ y, χ.toFun y ≠ 0 → y ∉ K → |h.toFun y - gg y| ≤ e y := fun y hne hyK => by
    have hyW : y ∈ eBall x (1.55 * s) := hbb (by norm_num) (hχ149 y hne)
    have hyΩ : y ∈ eBall x (1.6 * s) := hbb (by norm_num) (hχ149 y hne)
    rw [hggdef, hedef, indicator_of_mem hyW, indicator_of_mem hyW, ← hHeq ⟨hyΩ, hyK⟩]
  have hpos' : ∀ᵐ y ∂volumeOn (eBall x (1.6 * s)), y ∈ K → 0 ≤ vecDot (J y) (h.grad y) := by
    rw [hres, ae_restrict_iff' hΩ.measurableSet]
    have := (ae_restrict_iff' (isOpen_eBall x hs4).measurableSet).mp hpos
    filter_upwards [this] with y hy hyΩ _
    rw [hJdef, vecDot_comm]
    have h1 := hy (hΩ4 hyΩ) (h.grad y)
    rwa [vecDot_symmPart_matVecMul] at h1
  -- the `L²` data of the comparison
  have hμW : (volumeOn (eBall x (1.6 * s))).restrict (eBall x (1.55 * s)) =
      volumeOn (eBall x (1.55 * s)) := by
    rw [volumeOn, volumeOn, Measure.restrict_restrict hW.measurableSet,
      inter_eq_left.mpr hWΩ]
  have hHgm : AEStronglyMeasurable (fun y => H y - g y) (volumeOn (eBall x (1.55 * s))) :=
    (H.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hWΩ le_rfl)).sub
      (hg.continuousOn.aestronglyMeasurable (μ := volume) hW.measurableSet)
  have hnrm : eLpNorm (fun y => |H y - g y|) 2 (volumeOn (eBall x (1.55 * s))) =
      eLpNorm (fun y => H y - g y) 2 (volumeOn (eBall x (1.55 * s))) :=
    eLpNorm_norm _ hHgm
  have hfmem : MemLp (fun y => |H y - g y|) 2 (volumeOn (eBall x (1.55 * s))) := by
    have hlt : eLpNorm (fun y => |H y - g y|) 2 (volumeOn (eBall x (1.55 * s))) < ⊤ := by
      rw [hnrm]; exact lt_of_le_of_lt hl2 ENNReal.ofReal_lt_top
    exact hlt
  have he : MemLp e 2 (volumeOn (eBall x (1.6 * s))) := by
    rw [hedef, memLp_indicator_iff_restrict hW.measurableSet, hμW]
    exact hfmem
  have he0 : ∀ y, 0 ≤ e y := fun y => by
    rw [hedef]; exact indicator_nonneg (fun z _ => abs_nonneg _) y
  have hεe : l2n (volumeOn (eBall x (1.6 * s))) e ≤ ε := by
    unfold l2n
    rw [hedef, eLpNorm_indicator_eq_eLpNorm_restrict hW.measurableSet, hμW]
    refine ENNReal.toReal_le_of_le_ofReal hε0 ?_
    rw [hnrm]
    exact hl2
  have hf : ∀ᵐ y ∂volumeOn (eBall x (1.6 * s)),
      vecEuclideanNorm (χ.toFun y ^ 2 • (q y - v.grad y) +
        (2 * χ.toFun y * (gg y - v.toFun y)) • classicalGradient χ.toFun y) ≤
      χ.toFun y * (⋃ i, A.ball i).indicator
        (fun _ => (1 + Cc + 0.006 * Real.sqrt d * Cc) * M) y := by
    filter_upwards [hbounds, hχae] with y hb hca
    obtain ⟨hb1, hb2, -, hb4⟩ := hb
    have hχy := hχ01 y
    have hz : vecEuclideanNorm (0 : Vec d) = 0 := vecEuclideanNorm_eq_zero_iff.mpr rfl
    by_cases hχ0' : χ.toFun y = 0
    · simp [hχ0', hz]
    have hy149 := hχ149 y hχ0'
    have hy15 : y ∈ eBall x (1.5 * s) := hbb (by norm_num) hy149
    have hyW : y ∈ eBall x (1.55 * s) := hbb (by norm_num) hy149
    have hy151 : y ∈ eBall x (1.51 * s) := hbb (by norm_num) hy149
    have hqy : q y = classicalGradient g y := by rw [hqdef, indicator_of_mem hy151]
    have hgy : gg y = g y := by rw [hggdef, indicator_of_mem hyW]
    rw [hqy, hgy]
    by_cases hyV : y ∈ ⋃ i, A.ball i
    · rw [indicator_of_mem hyV]
      have hgvy := hgv y hy15
      rw [indicator_of_mem hyV] at hgvy
      refine (vecEuclideanNorm_add_le _ _).trans ?_
      rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg (sq_nonneg _), abs_mul,
        abs_mul, abs_two, abs_of_nonneg hχy.1]
      have h3 := vec_norm_sub_le_add (classicalGradient g y) (v.grad y)
      have h4 : χ.toFun y ^ 2 ≤ χ.toFun y := by nlinarith only [hχy.1, hχy.2]
      have hqM := hgrad y hy151
      have h5 : vecEuclideanNorm (classicalGradient g y - v.grad y) ≤ M + Cc * M := by
        linarith only [h3, hqM, hb2]
      have h6 : χ.toFun y ^ 2 * vecEuclideanNorm (classicalGradient g y - v.grad y) ≤
          χ.toFun y * (M + Cc * M) :=
        calc _ ≤ χ.toFun y * vecEuclideanNorm (classicalGradient g y - v.grad y) :=
              mul_le_mul_of_nonneg_right h4 (vecEuclideanNorm_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 hχy.1
      have h7 : 2 * χ.toFun y * |g y - v.toFun y| *
          vecEuclideanNorm (classicalGradient χ.toFun y) ≤
          2 * χ.toFun y * (0.003 * s * (M * Real.sqrt d)) * (Cc * s⁻¹) := by
        rw [← hca] at *
        refine mul_le_mul (mul_le_mul_of_nonneg_left hgvy (by linarith only [hχy.1])) ?_
          (vecEuclideanNorm_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hχy.1) (by positivity))
        exact hb1
      have h8 : 2 * χ.toFun y * (0.003 * s * (M * Real.sqrt d)) * (Cc * s⁻¹) =
          χ.toFun y * (0.006 * Real.sqrt d * Cc * M) := by
        field_simp
        ring
      nlinarith only [h6, h7, h8]
    · rw [indicator_of_notMem hyV]
      have hgvy := hgv y hy15
      rw [indicator_of_notMem hyV] at hgvy
      have hg0 : g y - v.toFun y = 0 := abs_nonpos_iff.mp hgvy
      rw [hb4 ⟨hy15, hyV⟩, hg0]
      simp [hz]
  have hfq : MemLp (Kᶜ.indicator fun y => χ.toFun y * vecEuclideanNorm (q y)) 2
      (volumeOn (eBall x (1.6 * s))) := by
    refine MemLp.of_bound (C := M) ?_ (ae_of_all _ fun y => ?_)
    · exact ((hχm.mul (aem_norm hqm)).indicator hK.measurableSet.compl).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      by_cases hy : y ∈ Kᶜ
      · rw [indicator_of_mem hy]
        by_cases hχ0' : χ.toFun y = 0
        · rw [hχ0']; simpa using hM
        · rw [abs_of_nonneg (mul_nonneg (hχ01 y).1 (vecEuclideanNorm_nonneg _))]
          exact (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hχ01 y).2).trans
            (hq y hχ0')
      · rw [indicator_of_notMem hy]; simpa using hM
  have hQ : l2n (volumeOn (eBall x (1.6 * s)))
      (Kᶜ.indicator fun y => χ.toFun y * vecEuclideanNorm (q y)) ≤
        M * Real.sqrt (volume (eBall x (1.6 * s))).toReal := by
    have h1 : l2n (volumeOn (eBall x (1.6 * s)))
        (Kᶜ.indicator fun y => χ.toFun y * vecEuclideanNorm (q y)) ≤
        l2n (volumeOn (eBall x (1.6 * s))) (univ.indicator fun _ => M) := by
      refine l2n_mono hfq.aestronglyMeasurable ?_ (ae_of_all _ fun y => ?_)
      · rw [indicator_univ]; exact memLp_const M
      · rw [indicator_univ]
        by_cases hy : y ∈ Kᶜ
        · rw [indicator_of_mem hy]
          by_cases hχ0' : χ.toFun y = 0
          · rw [hχ0']; simpa using hM
          · rw [abs_of_nonneg (mul_nonneg (hχ01 y).1 (vecEuclideanNorm_nonneg _))]
            exact (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hχ01 y).2).trans
              (hq y hχ0')
        · rw [indicator_of_notMem hy]; simpa using hM
    refine h1.trans (le_of_eq ?_)
    rw [l2n_indicator_const univ MeasurableSet.univ hM, volumeOn, Measure.restrict_apply_univ,
      Real.sqrt_eq_rpow]
  have hPn : l2n (volumeOn (eBall x (1.6 * s))) (fun y => vecEuclideanNorm (H.grad y)) ≤
      (vecLpNorm 2 (eBall x (1.6 * s)) H.grad).toReal := le_rfl
  obtain ⟨hint, hsq⟩ := harmonic_energy_core (μ := volumeOn (eBall x (1.6 * s))) (K := K)
    (V := ⋃ i, A.ball i) hK.measurableSet hVm hVfin (p := h.grad) (J := J) (P := H.grad)
    (q := q) (r := v.grad) (t := classicalGradient χ.toFun) (χ := χ.toFun) (u := h.toFun)
    (Hs := H.toFun) (gg := gg) (v := v.toFun) (e := e) hpm hJm hPm hqm hrm htm hχm hum hHm hgm
    hvm hpL hJL hrL huvL hHvL hPL he he0 (T := T) (Lt := Cc * s⁻¹) (M := M)
    (Cf := 1 + Cc + 0.006 * Real.sqrt d * Cc) (ε := ε)
    (Q := M * Real.sqrt (volume (eBall x (1.6 * s))).toReal)
    (Pn := (vecLpNorm 2 (eBall x (1.6 * s)) H.grad).toReal) hT0 hT (by positivity) hM
    (by positivity) hχ01 hFh0 hFg0 hEu hKr hJp ht (ae_of_all _ hq) hf
    (ae_of_all _ fun y hne hyK => heu y hne hyK) (ae_of_all _ hKV) hpos' hfq hQ hεe hPn
  -- from the cutoff integral to the integral on `B_{1.45 s}`
  have hB145 : eBall x (1.45 * s) ⊆ eBall x (1.6 * s) := hbb (by norm_num)
  have hZnn : 0 ≤ᵐ[volumeOn (eBall x (1.6 * s))] fun y =>
      Kᶜ.indicator (fun y => χ.toFun y ^ 2 * vecNormSq (h.grad y - q y)) y +
        K.indicator (fun y => χ.toFun y ^ 2 * vecDot (J y) (h.grad y)) y := by
    filter_upwards [hpos'] with y hy
    refine add_nonneg (indicator_nonneg (fun z _ => mul_nonneg (sq_nonneg _)
      (vecNormSq_nonneg _)) y) ?_
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK]; exact mul_nonneg (sq_nonneg _) (hy hyK)
    · rw [indicator_of_notMem hyK]
  have hW145 : ∫ y in eBall x (1.45 * s),
      (Kᶜ.indicator (fun y => vecNormSq (h.grad y - classicalGradient g y)) y +
        K.indicator (fun y => vecDot (h.grad y)
          (matVecMul (symmPart (a y)) (h.grad y))) y) =
      ∫ y in eBall x (1.45 * s), (Kᶜ.indicator
        (fun y => χ.toFun y ^ 2 * vecNormSq (h.grad y - q y)) y +
        K.indicator (fun y => χ.toFun y ^ 2 * vecDot (J y) (h.grad y)) y) ∂(volumeOn (eBall x (1.6 * s))) := by
    rw [volumeOn, Measure.restrict_restrict (isOpen_eBall x (by positivity)).measurableSet,
      inter_eq_left.mpr hB145]
    refine setIntegral_congr_fun (isOpen_eBall x (by positivity)).measurableSet fun y hy => ?_
    have hy151 : y ∈ eBall x (1.51 * s) := hbb (by norm_num) hy
    by_cases hyK : y ∈ K
    · have hyE : y ∉ Kᶜ := fun h => h hyK
      simp only [indicator_of_notMem hyE, indicator_of_mem hyK, zero_add]
      rw [hχ1 y hy, hJdef, vecDot_comm (matVecMul (a y) (h.grad y)), vecDot_symmPart_matVecMul]
      simp
    · have hyE : y ∈ Kᶜ := hyK
      simp only [indicator_of_mem hyE, indicator_of_notMem hyK, add_zero]
      rw [hχ1 y hy, hqdef, indicator_of_mem hy151]
      simp
  have hle : ∫ y in eBall x (1.45 * s),
      (Kᶜ.indicator (fun y => vecNormSq (h.grad y - classicalGradient g y)) y +
        K.indicator (fun y => vecDot (h.grad y)
          (matVecMul (symmPart (a y)) (h.grad y))) y) ≤
      ∫ y, (Kᶜ.indicator (fun y => χ.toFun y ^ 2 * vecNormSq (h.grad y - q y)) y +
        K.indicator (fun y => χ.toFun y ^ 2 * vecDot (J y) (h.grad y)) y)
          ∂(volumeOn (eBall x (1.6 * s))) :=
    hW145 ▸ setIntegral_le_integral hint hZnn
  refine (Real.sqrt_le_sqrt hle).trans (hsq.trans ?_)
  have hCf0 : 0 ≤ 1 + Cc + 0.006 * Real.sqrt d * Cc := by positivity
  have hR0 : 0 ≤ Real.sqrt (volume (eBall x (1.6 * s))).toReal := Real.sqrt_nonneg _
  have hVm0 : 0 ≤ (volume (⋃ i, A.ball i)).toReal ^ (1 / 2 : ℝ) := by positivity
  have hsq0 : 0 ≤ Real.sqrt (M * (volume (⋃ i, A.ball i)).toReal ^ (1 / 2 : ℝ) *
      (vecLpNorm 2 (eBall x (1.6 * s)) H.grad).toReal) := Real.sqrt_nonneg _
  have hμV : (volumeOn (eBall x (1.6 * s))) (⋃ i, A.ball i) = volume (⋃ i, A.ball i) := by
    rw [volumeOn, Measure.restrict_apply hVm, inter_eq_left.mpr hVsub]
  rw [hμV]
  have e1 : 0 ≤ T * M * Real.sqrt (volume (eBall x (1.6 * s))).toReal := by positivity
  have e2 : 0 ≤ M * (volume (⋃ i, A.ball i)).toReal ^ (1 / 2 : ℝ) := by positivity
  have e3 : 0 ≤ ε / s := by positivity
  have e4 : Cc * s⁻¹ * ε = Cc * (ε / s) := by ring
  nlinarith only [e1, e2, e3, hsq0, hCf0, hCc, e4, mul_nonneg hCf0 e2, mul_nonneg hCc.le e3,
    mul_nonneg hCf0 e1]

end IsotropicDrift.Construction

end
