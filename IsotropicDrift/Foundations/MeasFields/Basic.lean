/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Random fields with a jointly measurable version

Toolkit for the Borel clauses of the constructions (Section 11, Section 13).
A *random field* is a map `F : Ω → α → β` from a parameter space `Ω` (an arbitrary measurable
space) to functions of the point `x : α`.  `HasMeasVersion μ F` says that some jointly measurable
`G : Ω × α → β` has `G (ω, ·) = F ω` `μ`-almost everywhere, for *every* `ω` (no measure on `Ω`
is involved, so there is no "almost every `ω`").

This file collects the closure properties: Borel operations of any arity, arithmetic, countable
suprema, almost-everywhere limits, indicators of random sets, composition with measurable families
of non-singular maps, and gluing over a countable cover of the domain.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω α α' β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace α']
  [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α}

/-- `F` admits a jointly measurable version: a measurable `G : Ω × α → β` with
`G (ω, ·) =ᵐ[μ] F ω` for every parameter `ω`. -/
@[expose] def HasMeasVersion (μ : Measure α) (F : Ω → α → β) : Prop :=
  ∃ G : Ω × α → β, Measurable G ∧ ∀ ω, (fun x => G (ω, x)) =ᵐ[μ] F ω

namespace HasMeasVersion

variable {F F' : Ω → α → β}

/-- A jointly measurable field is its own version. -/
theorem of_measurable (h : Measurable (Function.uncurry F)) : HasMeasVersion μ F :=
  ⟨Function.uncurry F, h, fun _ => EventuallyEq.rfl⟩

/-- A deterministic a.e.-measurable function is a random field with a measurable version. -/
theorem of_deterministic {f : α → β} (hf : AEMeasurable f μ) :
    HasMeasVersion μ (fun _ : Ω => f) :=
  ⟨fun p => hf.mk f p.2, hf.measurable_mk.comp measurable_snd, fun _ => hf.ae_eq_mk.symm⟩

/-- A measurable function of the parameter alone is a random field. -/
theorem of_param {c : Ω → β} (hc : Measurable c) : HasMeasVersion μ (fun ω (_ : α) => c ω) :=
  of_measurable (hc.comp measurable_fst)

/-- Invariance under almost-everywhere changes. -/
theorem congr (h : HasMeasVersion μ F) (hF : ∀ ω, F ω =ᵐ[μ] F' ω) : HasMeasVersion μ F' := by
  obtain ⟨G, hG, hGF⟩ := h
  exact ⟨G, hG, fun ω => (hGF ω).trans (hF ω)⟩

/-- Each section of a field with a measurable version is a.e. measurable. -/
theorem aemeasurable (h : HasMeasVersion μ F) (ω : Ω) : AEMeasurable (F ω) μ := by
  obtain ⟨G, hG, hGF⟩ := h
  exact ⟨fun x => G (ω, x), hG.comp measurable_prodMk_left, (hGF ω).symm⟩

/-- Each section of a field with a measurable version is a.e. strongly measurable. -/
theorem aestronglyMeasurable [TopologicalSpace β] [PseudoMetrizableSpace β]
    [SecondCountableTopology β] [OpensMeasurableSpace β] (h : HasMeasVersion μ F) (ω : Ω) :
    AEStronglyMeasurable (F ω) μ :=
  (h.aemeasurable ω).aestronglyMeasurable

/-- Passing to a measure which is absolutely continuous with respect to `μ`. -/
theorem mono_ac {ν : Measure α} (h : HasMeasVersion μ F) (hν : ν ≪ μ) : HasMeasVersion ν F := by
  obtain ⟨G, hG, hGF⟩ := h
  exact ⟨G, hG, fun ω => hν.ae_eq (hGF ω)⟩

/-- Restriction of the base measure. -/
theorem restrict (h : HasMeasVersion μ F) (s : Set α) : HasMeasVersion (μ.restrict s) F :=
  h.mono_ac Measure.absolutelyContinuous_restrict

/-- Restriction to a smaller set. -/
theorem restrict_mono {s t : Set α} (h : HasMeasVersion (μ.restrict t) F) (hst : s ⊆ t) :
    HasMeasVersion (μ.restrict s) F :=
  h.mono_ac (Measure.restrict_mono hst le_rfl).absolutelyContinuous

/-! ### Borel operations -/

/-- Composition with a measurable map which may depend on the parameter and the point. -/
theorem comp_param (h : HasMeasVersion μ F) (φ : Ω × α × β → γ) (hφ : Measurable φ) :
    HasMeasVersion μ (fun ω x => φ (ω, x, F ω x)) := by
  obtain ⟨G, hG, hGF⟩ := h
  refine ⟨fun p => φ (p.1, p.2, G p), hφ.comp
    (measurable_fst.prodMk (measurable_snd.prodMk hG)), fun ω => ?_⟩
  filter_upwards [hGF ω] with x hx
  rw [hx]

/-- Composition with a Borel map. -/
theorem comp (h : HasMeasVersion μ F) {φ : β → γ} (hφ : Measurable φ) :
    HasMeasVersion μ (fun ω x => φ (F ω x)) :=
  h.comp_param (fun p => φ p.2.2) (hφ.comp (measurable_snd.comp measurable_snd))

/-- Two fields form a field of pairs. -/
theorem prodMk {H : Ω → α → γ} (h : HasMeasVersion μ F) (k : HasMeasVersion μ H) :
    HasMeasVersion μ (fun ω x => (F ω x, H ω x)) := by
  obtain ⟨G, hG, hGF⟩ := h
  obtain ⟨K, hK, hKH⟩ := k
  refine ⟨fun p => (G p, K p), hG.prodMk hK, fun ω => ?_⟩
  filter_upwards [hGF ω, hKH ω] with x hx hy
  rw [hx, hy]

/-- Composition of two fields with a Borel map of two variables. -/
theorem map₂ {H : Ω → α → γ} (h : HasMeasVersion μ F) (k : HasMeasVersion μ H) {φ : β → γ → δ}
    (hφ : Measurable (Function.uncurry φ)) :
    HasMeasVersion μ (fun ω x => φ (F ω x) (H ω x)) :=
  (h.prodMk k).comp (φ := Function.uncurry φ) hφ

/-- A countable family of fields forms a field with values in the product. -/
theorem pi {ι : Type*} [Countable ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {F : ∀ i, Ω → α → β i} (h : ∀ i, HasMeasVersion μ (F i)) :
    HasMeasVersion μ (fun ω x i => F i ω x) := by
  choose G hG hGF using h
  refine ⟨fun p i => G i p, Measurable.of_eval hG, fun ω => ?_⟩
  filter_upwards [ae_all_iff.2 fun i => hGF i ω] with x hx
  funext i
  exact hx i

/-- A field with values in a product has a version iff every component does. -/
theorem pi_iff {ι : Type*} [Countable ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {F : Ω → α → ∀ i, β i} :
    HasMeasVersion μ F ↔ ∀ i, HasMeasVersion μ (fun ω x => F ω x i) :=
  ⟨fun h i => h.comp (measurable_pi_apply i),
    fun h => pi (F := fun i ω x => F ω x i) h⟩

/-- Composition of countably many real fields with a Borel map `ℝ^ι → γ`. -/
theorem comp_pi {ι : Type*} [Countable ι] {F : ι → Ω → α → β} (h : ∀ i, HasMeasVersion μ (F i))
    {φ : (ι → β) → γ} (hφ : Measurable φ) :
    HasMeasVersion μ (fun ω x => φ (fun i => F i ω x)) :=
  (pi h).comp hφ

/-! ### Arithmetic of real and vector valued fields -/

section Algebra

variable {M : Type*} [MeasurableSpace M]

/-- Sums of fields. -/
theorem add [Add M] [MeasurableAdd₂ M] {f g : Ω → α → M} (hf : HasMeasVersion μ f)
    (hg : HasMeasVersion μ g) : HasMeasVersion μ (fun ω x => f ω x + g ω x) :=
  hf.map₂ hg (φ := fun a b => a + b) measurable_add

/-- Differences of fields. -/
theorem sub [Sub M] [MeasurableSub₂ M] {f g : Ω → α → M} (hf : HasMeasVersion μ f)
    (hg : HasMeasVersion μ g) : HasMeasVersion μ (fun ω x => f ω x - g ω x) :=
  hf.map₂ hg (φ := fun a b => a - b) measurable_sub

/-- Negation of a field. -/
theorem neg [Neg M] [MeasurableNeg M] {f : Ω → α → M} (hf : HasMeasVersion μ f) :
    HasMeasVersion μ (fun ω x => -f ω x) :=
  hf.comp measurable_neg

/-- Products of fields. -/
theorem mul [Mul M] [MeasurableMul₂ M] {f g : Ω → α → M} (hf : HasMeasVersion μ f)
    (hg : HasMeasVersion μ g) : HasMeasVersion μ (fun ω x => f ω x * g ω x) :=
  hf.map₂ hg (φ := fun a b => a * b) measurable_mul

/-- Quotients of fields (with the library value at zero denominators). -/
theorem div [Div M] [MeasurableDiv₂ M] {f g : Ω → α → M} (hf : HasMeasVersion μ f)
    (hg : HasMeasVersion μ g) : HasMeasVersion μ (fun ω x => f ω x / g ω x) :=
  hf.map₂ hg (φ := fun a b => a / b) measurable_div

/-- Pointwise inverses. -/
theorem inv [Inv M] [MeasurableInv M] {f : Ω → α → M} (hf : HasMeasVersion μ f) :
    HasMeasVersion μ (fun ω x => (f ω x)⁻¹) :=
  hf.comp measurable_inv

/-- Multiplication of a field by a scalar field. -/
theorem smul {R : Type*} [MeasurableSpace R] [SMul R M] [MeasurableSMul₂ R M] {c : Ω → α → R}
    {f : Ω → α → M} (hc : HasMeasVersion μ c) (hf : HasMeasVersion μ f) :
    HasMeasVersion μ (fun ω x => c ω x • f ω x) :=
  hc.map₂ hf (φ := fun a b => a • b) measurable_smul

/-- Finite sums of fields. -/
theorem finsetSum [AddCommMonoid M] [MeasurableAdd₂ M] {ι : Type*} (s : Finset ι)
    {f : ι → Ω → α → M} (hf : ∀ i ∈ s, HasMeasVersion μ (f i)) :
    HasMeasVersion μ (fun ω x => ∑ i ∈ s, f i ω x) := by
  have h := comp_pi (ι := s) (F := fun i => f i) (fun i => hf i i.2)
    (φ := fun v => ∑ i, v i) (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  refine h.congr fun ω => Eventually.of_forall fun x => ?_
  exact Finset.sum_coe_sort s fun i => f i ω x

end Algebra

/-- Natural powers. -/
theorem pow {M : Type*} [MeasurableSpace M] [Monoid M] [MeasurablePow M ℕ] {f : Ω → α → M}
    (hf : HasMeasVersion μ f) (n : ℕ) : HasMeasVersion μ (fun ω x => f ω x ^ n) :=
  hf.comp (measurable_id.pow_const n)

/-- Real powers with a real (field) exponent. -/
theorem rpow {f g : Ω → α → ℝ} (hf : HasMeasVersion μ f) (hg : HasMeasVersion μ g) :
    HasMeasVersion μ (fun ω x => f ω x ^ g ω x) :=
  hf.map₂ hg (φ := fun a b => a ^ b) (measurable_fst.pow measurable_snd)

/-- Real powers with a constant exponent. -/
theorem rpow_const {f : Ω → α → ℝ} (hf : HasMeasVersion μ f) (r : ℝ) :
    HasMeasVersion μ (fun ω x => f ω x ^ r) :=
  hf.comp (measurable_id.pow_const r)

/-- Absolute values. -/
theorem abs {f : Ω → α → ℝ} (hf : HasMeasVersion μ f) :
    HasMeasVersion μ (fun ω x => |f ω x|) :=
  hf.comp (φ := fun a : ℝ => |a|) continuous_abs.measurable

/-- Pointwise maxima. -/
theorem max {f g : Ω → α → ℝ} (hf : HasMeasVersion μ f) (hg : HasMeasVersion μ g) :
    HasMeasVersion μ (fun ω x => Max.max (f ω x) (g ω x)) :=
  hf.map₂ hg (φ := fun a b : ℝ => Max.max a b) (measurable_fst.max measurable_snd)

/-- Pointwise minima. -/
theorem min {f g : Ω → α → ℝ} (hf : HasMeasVersion μ f) (hg : HasMeasVersion μ g) :
    HasMeasVersion μ (fun ω x => Min.min (f ω x) (g ω x)) :=
  hf.map₂ hg (φ := fun a b : ℝ => Min.min a b) (measurable_fst.min measurable_snd)

/-- The pointwise norm. -/
theorem norm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : Ω → α → E} (hf : HasMeasVersion μ f) : HasMeasVersion μ (fun ω x => ‖f ω x‖) :=
  hf.comp measurable_norm

/-- The pointwise extended norm. -/
theorem enorm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : Ω → α → E} (hf : HasMeasVersion μ f) : HasMeasVersion μ (fun ω x => ‖f ω x‖ₑ) :=
  hf.comp measurable_enorm

/-! ### Countable operations and limits -/

section Order

variable [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
  [BorelSpace β] [SecondCountableTopology β] {ι : Type*} [Countable ι]

/-- Countable suprema (in a conditionally complete linear order, with the library junk value
when unbounded). -/
theorem iSup {f : ι → Ω → α → β}
    (hf : ∀ i, HasMeasVersion μ (f i)) : HasMeasVersion μ (fun ω x => ⨆ i, f i ω x) :=
  comp_pi hf (φ := fun v => ⨆ i, v i) (Measurable.iSup fun i => measurable_pi_apply i)

/-- Countable infima. -/
theorem iInf {f : ι → Ω → α → β}
    (hf : ∀ i, HasMeasVersion μ (f i)) : HasMeasVersion μ (fun ω x => ⨅ i, f i ω x) :=
  comp_pi hf (φ := fun v => ⨅ i, v i) (Measurable.iInf fun i => measurable_pi_apply i)

/-- Limit superior of a sequence. -/
theorem limsup {f : ℕ → Ω → α → β}
    (hf : ∀ n, HasMeasVersion μ (f n)) :
    HasMeasVersion μ (fun ω x => Filter.limsup (fun n => f n ω x) atTop) :=
  comp_pi hf (φ := fun v => Filter.limsup v atTop)
    (Measurable.limsup fun i => measurable_pi_apply i)

end Order

/-- An almost-everywhere pointwise limit of fields with measurable versions has one. No
domination or integrability is needed. -/
theorem of_tendsto_ae {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E] [Nonempty E] {f : ℕ → Ω → α → E} {g : Ω → α → E}
    (hf : ∀ n, HasMeasVersion μ (f n))
    (hlim : ∀ ω, ∀ᵐ x ∂μ, Tendsto (fun n => f n ω x) atTop (𝓝 (g ω x))) :
    HasMeasVersion μ g := by
  choose G hG hGf using hf
  have hm : StronglyMeasurable fun p : Ω × α => limUnder atTop fun n => G n p :=
    StronglyMeasurable.limUnder fun n => (hG n).stronglyMeasurable
  refine ⟨_, hm.measurable, fun ω => ?_⟩
  filter_upwards [hlim ω, ae_all_iff.2 fun n => hGf n ω] with x hx heq
  exact Tendsto.limUnder_eq (hx.congr fun n => (heq n).symm)

/-- A series which converges pointwise a.e. (to `g`) has a measurable version. -/
theorem of_hasSum_ae {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {f : ℕ → Ω → α → E} {g : Ω → α → E}
    (hf : ∀ n, HasMeasVersion μ (f n))
    (hsum : ∀ ω, ∀ᵐ x ∂μ, HasSum (fun n => f n ω x) (g ω x)) : HasMeasVersion μ g :=
  of_tendsto_ae (f := fun N ω x => ∑ n ∈ Finset.range N, f n ω x)
    (fun N => finsetSum (Finset.range N) fun n _ => hf n)
    (fun ω => (hsum ω).mono fun _ hx => hx.tendsto_sum_nat)

/-- The pointwise `tsum` of countably many fields (zero where not summable). -/
theorem tsum {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {ι : Type*} [Countable ι]
    {f : ι → Ω → α → E} (hf : ∀ i, HasMeasVersion μ (f i)) :
    HasMeasVersion μ (fun ω x => ∑' i, f i ω x) := by
  choose G hG hGf using hf
  have hm : StronglyMeasurable fun p : Ω × α => ∑' i, G i p :=
    StronglyMeasurable.tsum fun i => (hG i).stronglyMeasurable
  refine ⟨_, hm.measurable, fun ω => ?_⟩
  filter_upwards [ae_all_iff.2 fun i => hGf i ω] with x hx
  exact tsum_congr hx

/-! ### Random sets -/

/-- Cut a field off to a random set whose graph `{(ω, x) | x ∈ A ω}` is measurable. -/
theorem indicator [Zero β] {F : Ω → α → β} (hF : HasMeasVersion μ F) {A : Ω → Set α}
    (hA : MeasurableSet {p : Ω × α | p.2 ∈ A p.1}) :
    HasMeasVersion μ (fun ω => (A ω).indicator (F ω)) := by
  classical
  obtain ⟨G, hG, hGF⟩ := hF
  refine ⟨{p : Ω × α | p.2 ∈ A p.1}.indicator G, hG.indicator hA, fun ω => ?_⟩
  filter_upwards [hGF ω] with x hx
  simp only [Set.indicator_apply, mem_ofPred_eq, hx]

/-- Piecewise combination along a random set with measurable graph. -/
theorem piecewise {F H : Ω → α → β} (hF : HasMeasVersion μ F) (hH : HasMeasVersion μ H)
    {A : Ω → Set α} [∀ ω x, Decidable (x ∈ A ω)]
    (hA : MeasurableSet {p : Ω × α | p.2 ∈ A p.1}) :
    HasMeasVersion μ (fun ω x => if x ∈ A ω then F ω x else H ω x) := by
  classical
  obtain ⟨G, hG, hGF⟩ := hF
  obtain ⟨K, hK, hKH⟩ := hH
  refine ⟨fun p => if p.2 ∈ A p.1 then G p else K p, Measurable.ite hA hG hK, fun ω => ?_⟩
  filter_upwards [hGF ω, hKH ω] with x hx hy
  rw [hx, hy]

/-! ### Changes of variables -/

/-- Composition with a measurable family of non-singular maps `T ω : α' → α`. -/
theorem comp_quasiMeasurePreserving {ν : Measure α'} (hF : HasMeasVersion μ F)
    {T : Ω → α' → α} (hT : Measurable (Function.uncurry T))
    (hq : ∀ ω, Measure.QuasiMeasurePreserving (T ω) ν μ) :
    HasMeasVersion ν (fun ω y => F ω (T ω y)) := by
  obtain ⟨G, hG, hGF⟩ := hF
  exact ⟨fun p => G (p.1, T p.1 p.2), hG.comp (measurable_fst.prodMk hT),
    fun ω => (hq ω).ae_eq_comp (hGF ω)⟩

/-! ### Gluing -/

/-- Versions on the pieces of a countable measurable cover glue. -/
theorem iUnion {S : ℕ → Set α} (hS : ∀ n, MeasurableSet (S n))
    (h : ∀ n, HasMeasVersion (μ.restrict (S n)) F) :
    HasMeasVersion (μ.restrict (⋃ n, S n)) F := by
  classical
  choose G hG hGF using h
  rcases isEmpty_or_nonempty β with hβ | hβ
  · refine ⟨G 0, hG 0, fun ω => ?_⟩
    exact Eventually.of_forall fun x => (hβ.false (F ω x)).elim
  obtain ⟨b⟩ := hβ
  -- the index of the first piece containing the point
  have hex : ∀ x : α, ∃ n, x ∈ S n ∨ (n = 0 ∧ x ∉ ⋃ m, S m) := by
    intro x
    by_cases hx : x ∈ ⋃ m, S m
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨rfl, hx⟩⟩
  have hmeas : ∀ n, MeasurableSet {x | x ∈ S n ∨ (n = 0 ∧ x ∉ ⋃ m, S m)} := by
    intro n
    by_cases hn : n = 0
    · simp only [hn, true_and]
      exact (hS 0).union (MeasurableSet.iUnion hS).compl
    · simp only [hn, false_and, or_false]
      exact hS n
  let idx : α → ℕ := fun x => Nat.find (hex x)
  have hidx : Measurable idx := measurable_find hex hmeas
  have hglue : Measurable fun q : ℕ × (Ω × α) => G q.1 q.2 :=
    measurable_from_prod_countable_right fun n => hG n
  refine ⟨fun p => G (idx p.2) p,
    hglue.comp ((hidx.comp measurable_snd).prodMk measurable_id), fun ω => ?_⟩
  have hall : ∀ᵐ x ∂μ.restrict (⋃ n, S n), ∀ n, x ∈ S n → G n (ω, x) = F ω x := by
    refine ae_all_iff.2 fun n => ?_
    exact ae_restrict_of_ae ((ae_restrict_iff' (hS n)).1 (hGF n ω))
  filter_upwards [hall, ae_restrict_mem (MeasurableSet.iUnion hS)] with x hx hxU
  have hspec := Nat.find_spec (hex x)
  rcases hspec with hmem | ⟨-, hnot⟩
  · exact hx _ hmem
  · exact absurd hxU hnot

/-- A countable cover of the whole space. -/
theorem of_cover {S : ℕ → Set α} (hS : ∀ n, MeasurableSet (S n)) (hcov : ⋃ n, S n = univ)
    (h : ∀ n, HasMeasVersion (μ.restrict (S n)) F) : HasMeasVersion μ F := by
  have := iUnion (μ := μ) (F := F) hS h
  rwa [hcov, Measure.restrict_univ] at this

/-- A version for the restriction to a measurable set is the same as a version for the zero
extension. -/
theorem restrict_iff_indicator [Zero β] {F : Ω → α → β} {s : Set α} (hs : MeasurableSet s) :
    HasMeasVersion (μ.restrict s) F ↔ HasMeasVersion μ (fun ω => s.indicator (F ω)) := by
  constructor
  · rintro ⟨G, hG, hGF⟩
    refine ⟨(Prod.snd ⁻¹' s).indicator G, hG.indicator (measurable_snd hs), fun ω => ?_⟩
    have h := (ae_restrict_iff' hs).1 (hGF ω)
    filter_upwards [h] with x hx
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem (show (ω, x) ∈ Prod.snd ⁻¹' s from hxs), indicator_of_mem hxs, hx hxs]
    · rw [indicator_of_notMem (show (ω, x) ∉ Prod.snd ⁻¹' s from hxs), indicator_of_notMem hxs]
  · intro h
    exact (h.restrict s).congr fun ω => indicator_ae_eq_restrict hs

/-- Versions over the pieces of a countable measurable cover of the *parameter* space glue. -/
theorem of_param_cover {T : ℕ → Set Ω} (hT : ∀ n, MeasurableSet (T n)) (hcov : ∀ ω, ∃ n, ω ∈ T n)
    (h : ∀ n, HasMeasVersion μ (fun ω : T n => F ω)) : HasMeasVersion μ F := by
  classical
  choose G hG hGF using h
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b⟩⟩
  · rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω⟩⟩
    · exact ⟨fun p => (hΩ.false p.1).elim, measurable_of_empty _, fun ω => (hΩ.false ω).elim⟩
    obtain ⟨n, hn⟩ := hcov ω
    refine ⟨fun p => F ω p.2, ?_, fun ω' => Eventually.of_forall fun x =>
      (hβ.false (F ω x)).elim⟩
    exact fun s _ => by
      have : (fun p : Ω × α => F ω p.2) ⁻¹' s = ∅ :=
        eq_empty_of_forall_notMem fun p _ => hβ.false (F ω p.2)
      rw [this]
      exact MeasurableSet.empty
  set H : ℕ → Ω × α → β := fun n p =>
    if hp : p.1 ∈ T n then G n (⟨p.1, hp⟩, p.2) else b with hH
  have hHm : ∀ n, Measurable (H n) := by
    intro n
    refine Measurable.dite (s := {p : Ω × α | p.1 ∈ T n})
      (f := fun p => G n (⟨p.1.1, p.2⟩, p.1.2)) (g := fun _ => b) ?_ measurable_const
      (measurable_fst (hT n))
    exact (hG n).comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  have hidx : Measurable fun ω => Nat.find (hcov ω) := measurable_find hcov hT
  have hglue : Measurable fun q : ℕ × (Ω × α) => H q.1 q.2 :=
    measurable_from_prod_countable_right fun n => hHm n
  refine ⟨fun p => H (Nat.find (hcov p.1)) p,
    hglue.comp ((hidx.comp measurable_fst).prodMk measurable_id), fun ω => ?_⟩
  have hn := Nat.find_spec (hcov ω)
  filter_upwards [hGF _ ⟨ω, hn⟩] with x hx
  simp only [hH, dite_eq_left hn]
  exact hx

/-- A measurably chosen member of a sequence of fields. -/
theorem select {H : ℕ → Ω → α → β} (hH : ∀ n, HasMeasVersion μ (H n)) {k : Ω → ℕ}
    (hk : Measurable k) : HasMeasVersion μ (fun ω => H (k ω) ω) := by
  refine of_param_cover (T := fun n => k ⁻¹' {n}) (fun n => hk (measurableSet_singleton n))
    (fun ω => ⟨k ω, rfl⟩) fun n => ?_
  obtain ⟨G, hG, hGF⟩ := hH n
  refine ⟨fun p => G (p.1.1, p.2), hG.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd), fun ω => ?_⟩
  have hkω : k ω.1 = n := ω.2
  change (fun x => G (ω.1, x)) =ᵐ[μ] H (k ω.1) ω.1
  rw [hkω]
  exact hGF ω.1

/-- Restriction of the parameter to a subtype. -/
theorem subtype (hF : HasMeasVersion μ F) (P : Ω → Prop) :
    HasMeasVersion μ (fun ω : {ω // P ω} => F ω) := by
  obtain ⟨G, hG, hGF⟩ := hF
  exact ⟨fun p => G (p.1.1, p.2), hG.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd), fun ω => hGF ω.1⟩

end HasMeasVersion

end IsotropicDrift.Foundations.MeasFields
