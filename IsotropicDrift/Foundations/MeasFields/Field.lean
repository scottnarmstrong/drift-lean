/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Integrals
public import IsotropicDrift.Foundations.MeasFields.Boxes
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Measurable random scalar fields on `ℝ^d`

`MeasField F` says that `F : Ω → ℝ^d → ℝ` is a random field with locally integrable realizations
whose integrals over bounded Borel sets are measurable in the parameter.  The parameter space is an
arbitrary measurable space.

The basic equivalences are:

* `measField_iff`: this is the same as local integrability together with the existence of a jointly
  measurable version (the representative is the limit superior of averages over small cubes, from
  `Foundations.recoverScalar`);
* `measField_of_ratBox`: it suffices to test on boxes with rational corners.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A measurable random scalar field: locally integrable realizations whose integrals over
bounded Borel sets depend measurably on the parameter. -/
structure MeasField (F : Ω → PDE.Vec d → ℝ) : Prop where
  /-- Every realization is locally integrable. -/
  locallyIntegrable : ∀ ω, LocallyIntegrable (F ω) volume
  /-- The integrals over bounded Borel sets are measurable. -/
  measurable_setIntegral : ∀ E : Set (PDE.Vec d), MeasurableSet E → Bornology.IsBounded E →
    Measurable fun ω => ∫ x in E, F ω x

/-- A locally integrable function is integrable on bounded sets. -/
theorem integrableOn_bounded {f : PDE.Vec d → ℝ} (hf : LocallyIntegrable f volume)
    {E : Set (PDE.Vec d)} (hE : Bornology.IsBounded E) : IntegrableOn f E volume :=
  (hf.integrableOn_isCompact hE.isCompact_closure).mono_set subset_closure

/-- The norm of a locally integrable function is locally integrable. -/
private theorem locallyIntegrable_norm' {f : PDE.Vec d → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x => ‖f x‖) volume :=
  hf.mono hf.aestronglyMeasurable.norm (Eventually.of_forall fun _ => by rw [norm_norm])

namespace MeasField

variable {F H : Ω → PDE.Vec d → ℝ}

/-- A measurable random field has a jointly measurable version. -/
theorem hasMeasVersion (h : MeasField F) : HasMeasVersion volume F := by
  refine HasMeasVersion.of_cover
    (S := fun n : ℕ => Metric.ball (0 : PDE.Vec d) ((n : ℝ) + 1))
    (fun _ => Metric.isOpen_ball.measurableSet) ?_ fun n => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [mem_ball_zero_iff]
    linarith only [hn]
  · set U := Metric.ball (0 : PDE.Vec d) ((n : ℝ) + 1) with hU
    have hUo : IsOpen U := Metric.isOpen_ball
    let s : Ω → BoundedBorel U → ℝ := fun ω E => ∫ x in E.1, F ω x
    have hs : Measurable s := Measurable.of_eval fun E =>
      h.measurable_setIntegral E.1 E.2.1 E.2.2.1
    refine ⟨fun p => recoverScalar hUo.measurableSet (s p.1) p.2,
      (measurable_recoverScalar hUo.measurableSet).comp
        ((hs.comp measurable_fst).prodMk measurable_snd), fun ω => ?_⟩
    exact recoverScalar_integrals_ae hUo
      (integrableOn_bounded (h.locallyIntegrable ω) Metric.isBounded_ball)

/-- A locally integrable field with a jointly measurable version is a measurable random field. -/
theorem of_hasMeasVersion (h : HasMeasVersion volume F)
    (hF : ∀ ω, LocallyIntegrable (F ω) volume) : MeasField F :=
  ⟨hF, fun E _ _ => (h.restrict E).measurable_integral⟩

/-- A jointly measurable field with locally integrable realizations. -/
theorem of_measurable (h : Measurable (Function.uncurry F))
    (hF : ∀ ω, LocallyIntegrable (F ω) volume) : MeasField F :=
  of_hasMeasVersion (HasMeasVersion.of_measurable h) hF

/-- A deterministic locally integrable function. -/
theorem of_deterministic {f : PDE.Vec d → ℝ} (hf : LocallyIntegrable f volume) :
    MeasField (fun _ : Ω => f) :=
  of_hasMeasVersion (HasMeasVersion.of_deterministic
    hf.aestronglyMeasurable.aemeasurable) fun _ => hf

/-- Invariance under almost-everywhere changes. -/
theorem congr (h : MeasField F) (hFH : ∀ ω, F ω =ᵐ[volume] H ω) : MeasField H :=
  of_hasMeasVersion (h.hasMeasVersion.congr hFH) fun ω =>
    (h.locallyIntegrable ω).congr (hFH ω)

/-! ### Linear operations -/

/-- The zero field. -/
theorem zero : MeasField (fun (_ : Ω) (_ : PDE.Vec d) => (0 : ℝ)) :=
  of_deterministic (locallyIntegrable_const 0)

/-- A measurable function of the parameter, constant in space. -/
theorem const {c : Ω → ℝ} (hc : Measurable c) :
    MeasField (fun ω (_ : PDE.Vec d) => c ω) :=
  of_hasMeasVersion (HasMeasVersion.of_param hc) fun ω => locallyIntegrable_const (c ω)

/-- Sums. -/
theorem add (hF : MeasField F) (hH : MeasField H) : MeasField (fun ω x => F ω x + H ω x) :=
  of_hasMeasVersion (hF.hasMeasVersion.add hH.hasMeasVersion) fun ω =>
    (hF.locallyIntegrable ω).add (hH.locallyIntegrable ω)

/-- Negation. -/
theorem neg (hF : MeasField F) : MeasField (fun ω x => -F ω x) :=
  of_hasMeasVersion hF.hasMeasVersion.neg fun ω => (hF.locallyIntegrable ω).neg

/-- Differences. -/
theorem sub (hF : MeasField F) (hH : MeasField H) : MeasField (fun ω x => F ω x - H ω x) :=
  of_hasMeasVersion (hF.hasMeasVersion.sub hH.hasMeasVersion) fun ω =>
    (hF.locallyIntegrable ω).sub (hH.locallyIntegrable ω)

/-- Multiplication by a measurable scalar of the parameter. -/
theorem param_mul (hF : MeasField F) {c : Ω → ℝ} (hc : Measurable c) :
    MeasField (fun ω x => c ω * F ω x) :=
  of_hasMeasVersion ((HasMeasVersion.of_param hc).mul hF.hasMeasVersion) fun ω =>
    (hF.locallyIntegrable ω).smul (c ω)

/-- Multiplication by a constant. -/
theorem const_mul (hF : MeasField F) (c : ℝ) : MeasField (fun ω x => c * F ω x) :=
  hF.param_mul measurable_const

/-- Finite sums. -/
theorem finsetSum {ι : Type*} (s : Finset ι) {G : ι → Ω → PDE.Vec d → ℝ}
    (hG : ∀ i ∈ s, MeasField (G i)) : MeasField (fun ω x => ∑ i ∈ s, G i ω x) :=
  of_hasMeasVersion
    (HasMeasVersion.finsetSum s fun i hi => (hG i hi).hasMeasVersion) fun ω =>
    locallyIntegrable_finsetSum s fun i hi => (hG i hi).locallyIntegrable ω

/-! ### Limits -/

/-- Convergence of the integrals over every bounded Borel set. -/
theorem of_tendsto_setIntegral {G : ℕ → Ω → PDE.Vec d → ℝ} (hG : ∀ n, MeasField (G n))
    (hF : ∀ ω, LocallyIntegrable (F ω) volume)
    (hlim : ∀ ω, ∀ E : Set (PDE.Vec d), MeasurableSet E → Bornology.IsBounded E →
      Tendsto (fun n => ∫ x in E, G n ω x) atTop (𝓝 (∫ x in E, F ω x))) : MeasField F :=
  ⟨hF, fun E hE hEb => measurable_of_tendsto_metrizable
    (fun n => (hG n).measurable_setIntegral E hE hEb)
    (tendsto_pi_nhds.2 fun ω => hlim ω E hE hEb)⟩

/-- Convergence in `L^p` on every compact set, for some `p ≥ 1` (for instance the `L²` limit of
iterates). -/
theorem of_tendsto_eLpNorm {G : ℕ → Ω → PDE.Vec d → ℝ} (hG : ∀ n, MeasField (G n))
    (hF : ∀ ω, LocallyIntegrable (F ω) volume) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlim : ∀ ω, ∀ K : Set (PDE.Vec d), IsCompact K →
      Tendsto (fun n => eLpNorm (fun x => G n ω x - F ω x) p (volume.restrict K))
        atTop (𝓝 0)) : MeasField F := by
  refine of_tendsto_setIntegral hG hF fun ω E hE hEb => ?_
  set K := closure E with hK
  have hKc : IsCompact K := hEb.isCompact_closure
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
  have h1 : Tendsto (fun n => eLpNorm (fun x => G n ω x - F ω x) 1 (volume.restrict K))
      atTop (𝓝 0) := by
    set C := (volume.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) with hC
    have hCtop : C ≠ ∞ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
      rcases eq_or_ne p ∞ with rfl | hptop
      · simp
      · have h1p : (1 : ℝ) ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hptop hp
        have : 1 / p.toReal ≤ 1 := by
          rw [div_le_one (zero_lt_one.trans_le h1p)]
          exact h1p
        simpa using this
    have h2 : Tendsto (fun n => eLpNorm (fun x => G n ω x - F ω x) p (volume.restrict K) * C)
        atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (hlim ω K hKc) (Or.inr hCtop)
      rwa [zero_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun n => ?_
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      (((hG n).locallyIntegrable ω).aestronglyMeasurable.sub
        (hF ω).aestronglyMeasurable).restrict
  have h := tendsto_setIntegral_of_L1' (μ := volume.restrict K) (F ω) (l := atTop)
    (F := fun n => G n ω) (Eventually.of_forall fun n =>
      ((hG n).locallyIntegrable ω).integrableOn_isCompact hKc) h1 E
  rw [Measure.restrict_restrict_of_subset (show E ⊆ K from subset_closure)] at h
  exact h

/-- An a.e. pointwise limit which is locally integrable. -/
theorem of_tendsto_ae {G : ℕ → Ω → PDE.Vec d → ℝ} (hG : ∀ n, MeasField (G n))
    (hF : ∀ ω, LocallyIntegrable (F ω) volume)
    (hlim : ∀ ω, ∀ᵐ x ∂volume, Tendsto (fun n => G n ω x) atTop (𝓝 (F ω x))) : MeasField F :=
  of_hasMeasVersion (HasMeasVersion.of_tendsto_ae (fun n => (hG n).hasMeasVersion) hlim) hF

/-- A locally dominated a.e. limit: the limit is automatically locally integrable. -/
theorem of_dominated {G : ℕ → Ω → PDE.Vec d → ℝ} (hG : ∀ n, MeasField (G n))
    {g : Ω → PDE.Vec d → ℝ} (hg : ∀ ω, LocallyIntegrable (g ω) volume)
    (hbound : ∀ ω n, ∀ᵐ x ∂volume, ‖G n ω x‖ ≤ g ω x)
    (hlim : ∀ ω, ∀ᵐ x ∂volume, Tendsto (fun n => G n ω x) atTop (𝓝 (F ω x))) : MeasField F := by
  have hv : HasMeasVersion volume F :=
    HasMeasVersion.of_tendsto_ae (fun n => (hG n).hasMeasVersion) hlim
  refine of_hasMeasVersion hv fun ω => (hg ω).mono (hv.aestronglyMeasurable ω) ?_
  filter_upwards [hlim ω, ae_all_iff.2 (hbound ω)] with x hx hb
  exact (le_of_tendsto' hx.norm hb).trans (le_abs_self _)

/-- A series whose terms are absolutely summable in `L¹` of every compact set. -/
theorem tsum {G : ℕ → Ω → PDE.Vec d → ℝ} (hG : ∀ n, MeasField (G n))
    (hsum : ∀ ω, ∀ K : Set (PDE.Vec d), IsCompact K →
      ∑' n, ∫⁻ x in K, ‖G n ω x‖ₑ ≠ ∞) : MeasField (fun ω x => ∑' n, G n ω x) := by
  have hv : HasMeasVersion volume (fun ω x => ∑' n, G n ω x) :=
    HasMeasVersion.tsum fun n => (hG n).hasMeasVersion
  refine of_hasMeasVersion hv fun ω => ?_
  refine locallyIntegrable_iff.2 fun K hK => ⟨(hv.aestronglyMeasurable ω).restrict, ?_⟩
  have haem : ∀ n, AEMeasurable (fun x => ‖G n ω x‖ₑ) (volume.restrict K) := fun n =>
    ((hG n).locallyIntegrable ω).aestronglyMeasurable.restrict.enorm
  have hfin : ∫⁻ x in K, ∑' n, ‖G n ω x‖ₑ ≠ ∞ := by
    rw [lintegral_tsum haem]
    exact hsum ω K hK
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin.lt_top
  exact enorm_tsum_le_tsum_enorm

/-! ### Countable suprema and infima, and Borel operations -/

/-- Countable suprema which are locally integrable. -/
theorem iSup {ι : Type*} [Countable ι] {G : ι → Ω → PDE.Vec d → ℝ} (hG : ∀ i, MeasField (G i))
    (h : ∀ ω, LocallyIntegrable (fun x => ⨆ i, G i ω x) volume) :
    MeasField (fun ω x => ⨆ i, G i ω x) :=
  of_hasMeasVersion (HasMeasVersion.iSup fun i => (hG i).hasMeasVersion) h

/-- Countable infima which are locally integrable. -/
theorem iInf {ι : Type*} [Countable ι] {G : ι → Ω → PDE.Vec d → ℝ} (hG : ∀ i, MeasField (G i))
    (h : ∀ ω, LocallyIntegrable (fun x => ⨅ i, G i ω x) volume) :
    MeasField (fun ω x => ⨅ i, G i ω x) :=
  of_hasMeasVersion (HasMeasVersion.iInf fun i => (hG i).hasMeasVersion) h

/-- Composition of finitely or countably many fields with a Borel map, given local integrability
of the result. -/
theorem comp_pi {ι : Type*} [Countable ι] {G : ι → Ω → PDE.Vec d → ℝ}
    (hG : ∀ i, MeasField (G i)) {φ : (ι → ℝ) → ℝ} (hφ : Measurable φ)
    (h : ∀ ω, LocallyIntegrable (fun x => φ (fun i => G i ω x)) volume) :
    MeasField (fun ω x => φ (fun i => G i ω x)) :=
  of_hasMeasVersion (HasMeasVersion.comp_pi (fun i => (hG i).hasMeasVersion) hφ) h

/-- Composition with a Borel function, given local integrability of the result. -/
theorem comp (hF : MeasField F) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ ω, LocallyIntegrable (fun x => φ (F ω x)) volume) :
    MeasField (fun ω x => φ (F ω x)) :=
  of_hasMeasVersion (hF.hasMeasVersion.comp hφ) h

/-- Composition with a Borel map of at most affine growth needs no further hypothesis. -/
theorem comp_of_growth (hF : MeasField F) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ t, ‖φ t‖ ≤ C * (1 + ‖t‖)) : MeasField (fun ω x => φ (F ω x)) := by
  have hv : HasMeasVersion volume (fun ω x => φ (F ω x)) := hF.hasMeasVersion.comp hφ
  refine of_hasMeasVersion hv fun ω => ?_
  have hg : LocallyIntegrable (fun x => C * (1 + ‖F ω x‖)) volume :=
    ((locallyIntegrable_const (1 : ℝ)).add
      (locallyIntegrable_norm' (hF.locallyIntegrable ω))).smul C
  exact hg.mono (hv.aestronglyMeasurable ω)
    (Eventually.of_forall fun x => (hC _).trans (le_abs_self _))

/-- Absolute values. -/
theorem abs (hF : MeasField F) : MeasField (fun ω x => |F ω x|) :=
  of_hasMeasVersion hF.hasMeasVersion.abs fun ω =>
    locallyIntegrable_norm' (hF.locallyIntegrable ω)

/-- Pointwise maxima. -/
theorem max (hF : MeasField F) (hH : MeasField H) :
    MeasField (fun ω x => Max.max (F ω x) (H ω x)) := by
  have h := ((hF.add hH).add (hF.sub hH).abs).const_mul (1 / 2)
  refine h.congr fun ω => Eventually.of_forall fun x => ?_
  change 1 / 2 * (F ω x + H ω x + |F ω x - H ω x|) = Max.max (F ω x) (H ω x)
  rcases le_total (F ω x) (H ω x) with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.2 hle)]
    ring
  · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.2 hle)]
    ring

/-- Pointwise minima. -/
theorem min (hF : MeasField F) (hH : MeasField H) :
    MeasField (fun ω x => Min.min (F ω x) (H ω x)) := by
  refine (hF.neg.max hH.neg).neg.congr fun ω => Eventually.of_forall fun x => ?_
  change -Max.max (-F ω x) (-H ω x) = Min.min (F ω x) (H ω x)
  rw [max_neg_neg, neg_neg]

/-- A product which is locally integrable. -/
theorem mul (hF : MeasField F) (hH : MeasField H)
    (h : ∀ ω, LocallyIntegrable (fun x => F ω x * H ω x) volume) :
    MeasField (fun ω x => F ω x * H ω x) :=
  of_hasMeasVersion (hF.hasMeasVersion.mul hH.hasMeasVersion) h

/-- A quotient which is locally integrable. -/
theorem div (hF : MeasField F) (hH : MeasField H)
    (h : ∀ ω, LocallyIntegrable (fun x => F ω x / H ω x) volume) :
    MeasField (fun ω x => F ω x / H ω x) :=
  of_hasMeasVersion (hF.hasMeasVersion.div hH.hasMeasVersion) h

/-- Natural powers which are locally integrable. -/
theorem pow (hF : MeasField F) (n : ℕ)
    (h : ∀ ω, LocallyIntegrable (fun x => F ω x ^ n) volume) :
    MeasField (fun ω x => F ω x ^ n) :=
  of_hasMeasVersion (hF.hasMeasVersion.pow n) h

/-- Real powers which are locally integrable. -/
theorem rpow_const (hF : MeasField F) (r : ℝ)
    (h : ∀ ω, LocallyIntegrable (fun x => F ω x ^ r) volume) :
    MeasField (fun ω x => F ω x ^ r) :=
  of_hasMeasVersion (hF.hasMeasVersion.rpow_const r) h

/-- Multiplication by a field with a measurable version which is bounded on every compact set,
with a bound allowed to depend on the parameter. -/
theorem mul_of_locallyBounded (hF : MeasField F) (hH : HasMeasVersion volume H)
    (hb : ∀ ω, ∀ K : Set (PDE.Vec d), IsCompact K →
      ∃ C : ℝ, ∀ᵐ x ∂volume.restrict K, ‖H ω x‖ ≤ C) :
    MeasField (fun ω x => H ω x * F ω x) := by
  refine of_hasMeasVersion (hH.mul hF.hasMeasVersion) fun ω => ?_
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨C, hC⟩ := hb ω K hK
  exact Integrable.bdd_mul (c := C) ((hF.locallyIntegrable ω).integrableOn_isCompact hK)
    ((hH.aestronglyMeasurable ω).restrict) hC

/-- Multiplication by a deterministic continuous (for instance Lipschitz) cutoff. -/
theorem continuous_mul (hF : MeasField F) {η : PDE.Vec d → ℝ} (hη : Continuous η) :
    MeasField (fun ω x => η x * F ω x) := by
  refine hF.mul_of_locallyBounded
    (HasMeasVersion.of_deterministic hη.aemeasurable) fun _ K hK => ?_
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hη.continuousOn
  exact ⟨C, (ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx⟩

/-- Cut-off to a random set with measurable graph. -/
theorem indicator (hF : MeasField F) {A : Ω → Set (PDE.Vec d)}
    (hA : MeasurableSet {p : Ω × PDE.Vec d | p.2 ∈ A p.1}) :
    MeasField (fun ω => (A ω).indicator (F ω)) :=
  of_hasMeasVersion (hF.hasMeasVersion.indicator hA) fun ω =>
    (hF.locallyIntegrable ω).indicator (HasMeasVersion.measurableSet_section hA ω)

/-- Restriction (zero extension) to a fixed Borel set. -/
theorem restrictSet (hF : MeasField F) {s : Set (PDE.Vec d)} (hs : MeasurableSet s) :
    MeasField (fun ω => s.indicator (F ω)) :=
  hF.indicator (A := fun _ => s) (measurable_snd hs)

/-- A quotient by a field bounded away from zero on every compact set, with a lower bound
allowed to depend on the parameter, needs no integrability hypothesis. -/
theorem div_of_lowerBound (hF : MeasField F) (hH : HasMeasVersion volume H)
    (hb : ∀ ω, ∀ K : Set (PDE.Vec d), IsCompact K →
      ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ x ∂volume.restrict K, κ ≤ H ω x) :
    MeasField (fun ω x => F ω x / H ω x) := by
  refine (hF.mul_of_locallyBounded hH.inv fun ω K hK => ?_).congr fun ω =>
    Eventually.of_forall fun x => (div_eq_inv_mul (F ω x) (H ω x)).symm
  obtain ⟨κ, hκ, h⟩ := hb ω K hK
  refine ⟨κ⁻¹, h.mono fun x hx => ?_⟩
  rw [norm_inv, Real.norm_of_nonneg (hκ.le.trans hx)]
  exact inv_anti₀ hκ hx

/-- A field on a Borel set with locally integrable zero extension. -/
theorem of_restrict {s : Set (PDE.Vec d)} (hs : MeasurableSet s)
    (hF : HasMeasVersion (volume.restrict s) F)
    (hi : ∀ ω, LocallyIntegrable (s.indicator (F ω)) volume) :
    MeasField (fun ω => s.indicator (F ω)) :=
  of_hasMeasVersion ((HasMeasVersion.restrict_iff_indicator hs).1 hF) hi

/-! ### Functionals -/

/-- The integral over `ℝ^d` (zero where not integrable). -/
theorem measurable_integral (hF : MeasField F) : Measurable fun ω => ∫ x, F ω x :=
  hF.hasMeasVersion.measurable_integral

/-- Pairing with a bounded compactly supported weight, and more generally any integral
`∫ F ω x * φ x`. -/
theorem measurable_integral_mul (hF : MeasField F) {φ : PDE.Vec d → ℝ}
    (hφ : AEMeasurable φ volume) : Measurable fun ω => ∫ x, F ω x * φ x :=
  (hF.hasMeasVersion.mul (HasMeasVersion.of_deterministic hφ)).measurable_integral

/-- The essential supremum on a fixed set. -/
theorem measurable_essSup (hF : MeasField F) (A : Set (PDE.Vec d)) :
    Measurable fun ω => essSup (F ω) (volume.restrict A) :=
  (hF.hasMeasVersion.restrict A).measurable_essSup_real

/-- The essential supremum on a random set with measurable graph. -/
theorem measurable_essSup_random (hF : MeasField F) {A : Ω → Set (PDE.Vec d)}
    (hA : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ A q.1}) :
    Measurable fun ω => essSup (F ω) (volume.restrict (A ω)) :=
  HasMeasVersion.measurable_essSup_real_restrict hA hF.hasMeasVersion

/-- Integrals over a random set with measurable graph. -/
theorem measurable_setIntegral_random (hF : MeasField F) {A : Ω → Set (PDE.Vec d)}
    (hA : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ A q.1}) :
    Measurable fun ω => ∫ x in A ω, F ω x :=
  HasMeasVersion.measurable_setIntegral hA hF.hasMeasVersion

/-- `ω ↦ ‖F ω‖_{L^p(A)}` for a fixed set `A` and any `0 ≤ p ≤ ∞`. -/
theorem measurable_eLpNorm (hF : MeasField F) (p : ℝ≥0∞) (A : Set (PDE.Vec d)) :
    Measurable fun ω => eLpNorm (F ω) p (volume.restrict A) :=
  (hF.hasMeasVersion.restrict A).measurable_eLpNorm p

/-- The same for a random set with measurable graph. -/
theorem measurable_eLpNorm_random (hF : MeasField F) (p : ℝ≥0∞) {A : Ω → Set (PDE.Vec d)}
    (hA : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ A q.1}) :
    Measurable fun ω => eLpNorm (F ω) p (volume.restrict (A ω)) :=
  HasMeasVersion.measurable_eLpNorm_restrict hA hF.hasMeasVersion p

end MeasField

/-- **Characterization by versions.** -/
theorem measField_iff {F : Ω → PDE.Vec d → ℝ} :
    MeasField F ↔ (∀ ω, LocallyIntegrable (F ω) volume) ∧ HasMeasVersion volume F :=
  ⟨fun h => ⟨h.locallyIntegrable, h.hasMeasVersion⟩,
    fun h => MeasField.of_hasMeasVersion h.2 h.1⟩

/-- **The rational box criterion.** -/
theorem measField_of_ratBox {F : Ω → PDE.Vec d → ℝ}
    (hF : ∀ ω, LocallyIntegrable (F ω) volume)
    (h : ∀ a b : Fin d → ℚ, Measurable fun ω => ∫ x in ratBox a b, F ω x) : MeasField F := by
  refine ⟨hF, fun E hE hEb => ?_⟩
  obtain ⟨R, hR⟩ := hEb.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge R
  set K := ratBox (d := d) (fun _ => -(n : ℚ)) (fun _ => (n : ℚ)) with hK
  have hEK : E ⊆ K := by
    intro x hx
    have hx' : ∀ i, |x i| ≤ (n : ℝ) := fun i => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans ((hR x hx).trans hn)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · push_cast
      exact (abs_le.1 (hx' i)).1
    · push_cast
      exact (abs_le.1 (hx' i)).2
  have hm := measurable_setIntegral_of_ratBox (ν := volume.restrict K) (f := F)
    (fun ω => (hF ω).integrableOn_isCompact (isCompact_ratBox _ _))
    (fun a b => by
      have : (fun ω => ∫ x in ratBox a b, F ω x ∂volume.restrict K) =
          fun ω => ∫ x in ratBox (a ⊔ fun _ => -(n : ℚ)) (b ⊓ fun _ => (n : ℚ)), F ω x := by
        funext ω
        rw [Measure.restrict_restrict (measurableSet_ratBox a b), hK, ratBox_inter]
      rw [this]
      exact h _ _) hE
  simpa only [Measure.restrict_restrict_of_subset hEK] using hm

end IsotropicDrift.Foundations.MeasFields
