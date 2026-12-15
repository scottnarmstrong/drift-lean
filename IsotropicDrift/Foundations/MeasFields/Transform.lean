/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Field
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Affine pullbacks and convolutions of measurable random fields

Pullbacks by measurably varying affine maps `x ↦ v ω + r ω • x` (translations and the rescaling
of a problem to a fixed ball or cube), and convolution with a fixed kernel.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Convolution

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The affine map `x ↦ v + r • x` as a homeomorphism. -/
private noncomputable def affineHomeo (v : PDE.Vec d) {r : ℝ} (hr : r ≠ 0) :
    PDE.Vec d ≃ₜ PDE.Vec d :=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft v)

private theorem map_affine_volume (v : PDE.Vec d) {r : ℝ} (hr : r ≠ 0) :
    Measure.map (fun x : PDE.Vec d => v + r • x) volume =
      ENNReal.ofReal |(r ^ Module.finrank ℝ (PDE.Vec d))⁻¹| • volume := by
  have hcomp : (fun x : PDE.Vec d => v + r • x) = (fun y => v + y) ∘ fun x => r • x := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add v) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr, Measure.map_smul,
    (measurePreserving_add_left volume v).map_eq]
  exact (measurable_const_add v).aemeasurable

/-- A nondegenerate affine map is non-singular for Lebesgue measure. -/
theorem quasiMeasurePreserving_affine (v : PDE.Vec d) {r : ℝ} (hr : r ≠ 0) :
    Measure.QuasiMeasurePreserving (fun x : PDE.Vec d => v + r • x) volume volume := by
  refine ⟨(measurable_const_add v).comp (measurable_const_smul r), ?_⟩
  rw [map_affine_volume v hr]
  exact Measure.smul_absolutelyContinuous

/-- Local integrability is preserved by nondegenerate affine pullback. -/
theorem locallyIntegrable_comp_affine {E : Type*} [NormedAddCommGroup E] {f : PDE.Vec d → E}
    (hf : LocallyIntegrable f volume) (v : PDE.Vec d) {r : ℝ} (hr : r ≠ 0) :
    LocallyIntegrable (fun x => f (v + r • x)) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  let e := affineHomeo v hr
  have he : (e : PDE.Vec d → PDE.Vec d) = fun x => v + r • x := rfl
  have hint : IntegrableOn f (e '' K) (Measure.map e volume) := by
    rw [he, map_affine_volume v hr]
    have : IntegrableOn f (e '' K) volume := hf.integrableOn_isCompact (hK.image e.continuous)
    rw [IntegrableOn, Measure.restrict_smul]
    exact Integrable.smul_measure this ENNReal.ofReal_ne_top
  have := (e.measurableEmbedding.integrableOn_map_iff).1 hint
  rwa [e.injective.preimage_image] at this

namespace HasMeasVersion

variable {β : Type*} [MeasurableSpace β] {F : Ω → PDE.Vec d → β}

/-- Pullback by a measurably varying nondegenerate affine map. -/
theorem comp_affine (hF : HasMeasVersion volume F) {v : Ω → PDE.Vec d} (hv : Measurable v)
    {r : Ω → ℝ} (hr : Measurable r) (hr0 : ∀ ω, r ω ≠ 0) :
    HasMeasVersion volume (fun ω x => F ω (v ω + r ω • x)) :=
  hF.comp_quasiMeasurePreserving (T := fun ω x => v ω + r ω • x)
    ((hv.comp measurable_fst).add ((hr.comp measurable_fst).smul measurable_snd))
    fun ω => quasiMeasurePreserving_affine (v ω) (hr0 ω)

/-- Translation by a measurably varying vector. -/
theorem comp_add (hF : HasMeasVersion volume F) {v : Ω → PDE.Vec d} (hv : Measurable v) :
    HasMeasVersion volume (fun ω x => F ω (x + v ω)) := by
  have h := hF.comp_affine hv (r := fun _ => 1) measurable_const fun _ => one_ne_zero
  refine h.congr fun ω => Eventually.of_forall fun x => ?_
  simp only [one_smul, add_comm]

/-- The convolution of a field with a fixed a.e. measurable kernel is jointly measurable
everywhere (no integrability is needed). -/
theorem measurable_convolution {F : Ω → PDE.Vec d → ℝ} (hF : HasMeasVersion volume F)
    {k : PDE.Vec d → ℝ} (hk : AEStronglyMeasurable k volume) :
    Measurable fun p : Ω × PDE.Vec d =>
      (F p.1 ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) p.2 := by
  obtain ⟨G, hG, hGF⟩ := hF
  have hk' : Measurable (hk.mk k) := hk.stronglyMeasurable_mk.measurable
  have hm : Measurable fun q : (Ω × PDE.Vec d) × PDE.Vec d =>
      G (q.1.1, q.2) * hk.mk k (q.1.2 - q.2) :=
    (hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hk'.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  have hint : StronglyMeasurable fun p : Ω × PDE.Vec d =>
      ∫ t, G (p.1, t) * hk.mk k (p.2 - t) :=
    hm.stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hint.measurable using 1
  funext p
  rw [convolution_def]
  refine integral_congr_ae ?_
  have hkx : (fun t => k (p.2 - t)) =ᵐ[volume] fun t => hk.mk k (p.2 - t) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume p.2).ae_eq_comp hk.ae_eq_mk
  filter_upwards [hGF p.1, hkx] with t h1 h2
  rw [ContinuousLinearMap.mul_apply', h1, h2]

/-- The convolution with a fixed kernel has a measurable version. -/
theorem convolution {F : Ω → PDE.Vec d → ℝ} (hF : HasMeasVersion volume F)
    {k : PDE.Vec d → ℝ} (hk : AEStronglyMeasurable k volume) :
    HasMeasVersion volume (fun ω => F ω ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) :=
  of_measurable (hF.measurable_convolution hk)

end HasMeasVersion

namespace MeasField

variable {F : Ω → PDE.Vec d → ℝ}

/-- Pullback by a measurably varying nondegenerate affine map. -/
theorem comp_affine (hF : MeasField F) {v : Ω → PDE.Vec d} (hv : Measurable v)
    {r : Ω → ℝ} (hr : Measurable r) (hr0 : ∀ ω, r ω ≠ 0) :
    MeasField (fun ω x => F ω (v ω + r ω • x)) :=
  of_hasMeasVersion (hF.hasMeasVersion.comp_affine hv hr hr0) fun ω =>
    locallyIntegrable_comp_affine (hF.locallyIntegrable ω) (v ω) (hr0 ω)

/-- Translation by a measurably varying vector. -/
theorem comp_add (hF : MeasField F) {v : Ω → PDE.Vec d} (hv : Measurable v) :
    MeasField (fun ω x => F ω (x + v ω)) := by
  have h := hF.comp_affine hv (r := fun _ => 1) measurable_const fun _ => one_ne_zero
  refine h.congr fun ω => Eventually.of_forall fun x => ?_
  simp only [one_smul, add_comm]

/-- Convolution with a continuous compactly supported kernel. -/
theorem convolution_continuous (hF : MeasField F) {k : PDE.Vec d → ℝ} (hk : Continuous k)
    (hkc : HasCompactSupport k) :
    MeasField (fun ω => F ω ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) :=
  of_hasMeasVersion (hF.hasMeasVersion.convolution hk.aestronglyMeasurable) fun ω =>
    (hkc.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (hF.locallyIntegrable ω) hk).locallyIntegrable

/-- Convolution with an integrable compactly supported kernel. -/
theorem convolution_integrable (hF : MeasField F) {k : PDE.Vec d → ℝ}
    (hk : Integrable k volume) (hkc : HasCompactSupport k) :
    MeasField (fun ω => F ω ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) := by
  have hv := hF.hasMeasVersion.convolution hk.aestronglyMeasurable
  refine of_hasMeasVersion hv fun ω => locallyIntegrable_iff.2 fun K hK => ?_
  set K' := (fun q : PDE.Vec d × PDE.Vec d => q.1 - q.2) '' (K ×ˢ tsupport k) with hK'
  have hK'c : IsCompact K' := (hK.prod hkc).image continuous_sub
  set g := K'.indicator (F ω) with hg
  have hgi : Integrable g volume :=
    ((hF.locallyIntegrable ω).integrableOn_isCompact hK'c).integrable_indicator
      hK'c.measurableSet
  have hconv := hgi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk
  refine hconv.integrableOn.congr_fun (fun x hx => ?_) hK.measurableSet
  rw [convolution_def, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change (ContinuousLinearMap.mul ℝ ℝ) (g t) (k (x - t)) =
    (ContinuousLinearMap.mul ℝ ℝ) (F ω t) (k (x - t))
  by_cases hkt : k (x - t) = 0
  · simp only [hkt, map_zero]
  · have ht : t ∈ K' :=
      ⟨(x, x - t), ⟨hx, subset_tsupport k hkt⟩, sub_sub_cancel x t⟩
    rw [hg, indicator_of_mem ht]

end MeasField

end IsotropicDrift.Foundations.MeasFields
