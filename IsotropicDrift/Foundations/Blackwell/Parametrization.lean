/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import IsotropicDrift.Foundations.Blackwell.Coordinates
import IsotropicDrift.Foundations.Blackwell.Integrability
import IsotropicDrift.Foundations.Blackwell.Separation
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# A standard Borel parametrization of the realization space

`blackwell_exists_parametrization`: there is a measurable map from a standard Borel space into
the realization space with `F_m(ℝ^d)` which reaches every realization up to a.e. equality of
`(a, b₀, …, b_m)`. A code is a choice, for each scalar component, of a sequence in a fixed
countable dense family of `L¹` of a finite measure equivalent to Lebesgue measure; the component
is the tangent of the upper limit of that sequence.

Consequently Blackwell's theorem holds on the realization space:
`measurableSet_of_countablyGenerated_le_realSigmaOn` and
`measurable_of_countablyGenerated_le_realSigmaOn`.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {Lam : ℝ} {m : ℕ}

/-- Every a.e. measurable real function on `ℝ^d` is, a.e., the tangent of the upper limit of a
sequence chosen from one countable family of measurable functions. -/
private theorem blackwell_exists_universal_family (d : ℕ) :
    ∃ φ : ℕ → PDE.Vec d → ℝ, (∀ n, Measurable (φ n)) ∧
      ∀ u : PDE.Vec d → ℝ, AEMeasurable u volume → ∃ κ : ℕ → ℕ,
        ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          Real.tan (limsup (fun n => φ (κ n) x) atTop) = u x := by
  set ν : Measure (PDE.Vec d) := (volume : Measure (PDE.Vec d)).toFinite with hν
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let D : ℕ → Lp ℝ 1 ν := denseSeq (Lp ℝ 1 ν)
  refine ⟨fun n => D n, fun n => (Lp.stronglyMeasurable (D n)).measurable, fun u hu => ?_⟩
  have hv : AEStronglyMeasurable (fun x => Real.arctan (u x)) ν :=
    (Real.measurable_arctan.comp_aemeasurable
      (hu.mono_ac (toFinite_absolutelyContinuous _))).aestronglyMeasurable
  have hmem : MemLp (fun x => Real.arctan (u x)) 1 ν := by
    refine MemLp.of_bound hv (Real.pi / 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  set g : Lp ℝ 1 ν := hmem.toLp _ with hg
  have happ : ∀ n : ℕ, ∃ k : ℕ, dist g (D k) < (1 / 2) ^ n := fun n =>
    (denseRange_denseSeq (Lp ℝ 1 ν)).exists_dist_lt g (by positivity)
  choose κ hκ using happ
  have hlim : Tendsto (fun n => D (κ n)) atTop (𝓝 g) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)))
    rw [dist_comm]
    exact (hκ n).le
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine ⟨fun j => κ (ns j), ?_⟩
  have hall : ∀ᵐ x ∂ν, Real.tan (limsup (fun j => D (κ (ns j)) x) atTop) = u x := by
    filter_upwards [hae, hmem.coeFn_toLp] with x h1 h2
    rw [h1.limsup_eq, hg, h2, Real.tan_arctan]
  exact (absolutelyContinuous_toFinite _).ae_le hall

/-- The set of coefficient matrices satisfying (A2) is measurable, in measurable dependence on a
parameter. -/
private theorem blackwell_measurableSet_elliptic {α : Type*} [MeasurableSpace α] (Lam : ℝ)
    {M : α → PDE.Mat d} (hM : ∀ i j, Measurable fun p => M p i j) :
    MeasurableSet {p | ∀ ξ : PDE.Vec d,
      PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (M p) ξ) ∧
        Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (M p)⁻¹ ξ)} := by
  have hM' : Measurable fun p => fun i j : Fin d => M p i j :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hM i j
  have hdet : Measurable fun p => (M p).det := by
    have h : Continuous fun g : Fin d → Fin d → ℝ => (Matrix.of g).det :=
      (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
    exact h.measurable.comp hM'
  have hadj : ∀ i j, Measurable fun p => (M p).adjugate i j := by
    intro i j
    have h : Continuous fun g : Fin d → Fin d → ℝ => (Matrix.of g).adjugate i j :=
      (continuous_matrix fun i j => (continuous_apply j).comp
        (continuous_apply i)).matrix_adjugate.matrix_elem i j
    exact h.measurable.comp hM'
  have hinv : ∀ i j, Measurable fun p => (M p)⁻¹ i j := by
    intro i j
    have h : (fun p => (M p)⁻¹ i j) = fun p => ((M p).det)⁻¹ * (M p).adjugate i j := by
      funext p
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [h]
    exact hdet.inv.mul (hadj i j)
  have hform : ∀ (N : α → PDE.Mat d), (∀ i j, Measurable fun p => N p i j) →
      ∀ ξ : PDE.Vec d, Measurable fun p => PDE.vecDot ξ (PDE.matVecMul (N p) ξ) := by
    intro N hN ξ
    unfold PDE.vecDot PDE.matVecMul
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      (Finset.measurable_sum _ fun j _ => (hN i j).mul measurable_const)
  -- the quantifier over `ξ` may be restricted to a countable dense set
  have hdense : {p | ∀ ξ : PDE.Vec d,
      PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (M p) ξ) ∧
        Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (M p)⁻¹ ξ)} =
      ⋂ n : ℕ, {p |
        PDE.vecNormSq (denseSeq (PDE.Vec d) n) ≤
            PDE.vecDot (denseSeq (PDE.Vec d) n)
              (PDE.matVecMul (M p) (denseSeq (PDE.Vec d) n)) ∧
          Lam⁻¹ * PDE.vecNormSq (denseSeq (PDE.Vec d) n) ≤
            PDE.vecDot (denseSeq (PDE.Vec d) n)
              (PDE.matVecMul (M p)⁻¹ (denseSeq (PDE.Vec d) n))} := by
    ext p
    rw [mem_iInter]
    refine ⟨fun h n => h _, fun h ξ => ?_⟩
    have hq : Continuous fun ξ : PDE.Vec d => PDE.vecNormSq ξ := by
      unfold PDE.vecNormSq PDE.vecDot
      fun_prop
    have hc : ∀ N : PDE.Mat d,
        Continuous fun ξ : PDE.Vec d => PDE.vecDot ξ (PDE.matVecMul N ξ) := by
      intro N
      unfold PDE.vecDot PDE.matVecMul
      fun_prop
    have hclosed : IsClosed {ξ : PDE.Vec d |
        PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (M p) ξ) ∧
          Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (M p)⁻¹ ξ)} :=
      (isClosed_le hq (hc _)).inter (isClosed_le (continuous_const.mul hq) (hc _))
    exact hclosed.closure_subset_iff.mpr (range_subset_iff.mpr h)
      (denseRange_denseSeq (PDE.Vec d) ξ)
  rw [hdense]
  refine MeasurableSet.iInter fun n => ?_
  exact (measurableSet_le measurable_const (hform M hM _)).inter
    (measurableSet_le measurable_const (hform _ hinv _))

/-! ### Codes -/

/-- The scalar components of `(a, b₀, …, b_m)`. -/
private abbrev BlackwellComponent (d m : ℕ) : Type := (Fin d × Fin d) ⊕ (Fin (m + 1) × Fin d)

/-- A code: a sequence of indices for every component. -/
private abbrev BlackwellCode (d m : ℕ) : Type := BlackwellComponent d m → ℕ → ℕ

/-- The function coded by `z` in the component `c`. -/
private noncomputable def blackwellValue (φ : ℕ → PDE.Vec d → ℝ) (z : BlackwellCode d m)
    (c : BlackwellComponent d m) (x : PDE.Vec d) : ℝ :=
  Real.tan (limsup (fun n => φ (z c n) x) atTop)

/-- The realization coded by `z`. -/
private noncomputable def blackwellDecode (φ : ℕ → PDE.Vec d → ℝ) (z : BlackwellCode d m) :
    Realization d :=
  ⟨fun x => Matrix.of fun i j => blackwellValue φ z (Sum.inl (i, j)) x,
    fun k x i => if h : k < m + 1 then blackwellValue φ z (Sum.inr (⟨k, h⟩, i)) x else 0⟩

private theorem blackwellDecode_b (φ : ℕ → PDE.Vec d → ℝ) (z : BlackwellCode d m) {k : ℕ}
    (hk : k < m + 1) (x : PDE.Vec d) (i : Fin d) :
    (blackwellDecode φ z).b k x i = blackwellValue φ z (Sum.inr (⟨k, hk⟩, i)) x := by
  unfold blackwellDecode
  exact dite_eq_left hk

private theorem blackwellDecode_b_zero (φ : ℕ → PDE.Vec d → ℝ) (z : BlackwellCode d m) {k : ℕ}
    (hk : ¬ k < m + 1) (i : Fin d) :
    (fun x => (blackwellDecode φ z).b k x i) = fun _ => 0 := by
  funext x
  unfold blackwellDecode
  exact dite_eq_right hk

private theorem blackwellValue_measurable {φ : ℕ → PDE.Vec d → ℝ} (hφ : ∀ n, Measurable (φ n))
    (c : BlackwellComponent d m) :
    Measurable fun p : BlackwellCode d m × PDE.Vec d => blackwellValue φ p.1 c p.2 := by
  have htan : Measurable Real.tan := by
    have h : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [h]
    exact Real.measurable_sin.div Real.measurable_cos
  refine htan.comp (Measurable.limsup fun n => ?_)
  have hev : Measurable fun q : ℕ × PDE.Vec d => φ q.1 q.2 :=
    measurable_from_prod_countable_right hφ
  have hidx : Measurable fun p : BlackwellCode d m × PDE.Vec d => p.1 c n :=
    (measurable_pi_apply n).comp ((measurable_pi_apply c).comp measurable_fst)
  exact hev.comp (hidx.prodMk measurable_snd)

private theorem blackwellValue_measurable_section {φ : ℕ → PDE.Vec d → ℝ}
    (hφ : ∀ n, Measurable (φ n)) (z : BlackwellCode d m) (c : BlackwellComponent d m) :
    Measurable fun x => blackwellValue φ z c x :=
  Measurable.comp (g := fun p : BlackwellCode d m × PDE.Vec d => blackwellValue φ p.1 c p.2)
    (f := fun x => (z, x)) (blackwellValue_measurable hφ c) measurable_prodMk_left

private theorem blackwellDecode_aestronglyMeasurable {φ : ℕ → PDE.Vec d → ℝ}
    (hφ : ∀ n, Measurable (φ n)) (z : BlackwellCode d m) :
    AEStronglyMeasurable (blackwellDecode φ z).a volume := by
  have h : Measurable fun x : PDE.Vec d => fun i j : Fin d =>
      blackwellValue φ z (Sum.inl (i, j)) x :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      blackwellValue_measurable_section hφ z _
  have ho : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → PDE.Mat d) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  exact ho.comp_aestronglyMeasurable h.aestronglyMeasurable

/-- The codes whose realization satisfies (A2) a.e. form a measurable set. -/
private theorem blackwellCode_measurableSet_elliptic (Lam : ℝ) {φ : ℕ → PDE.Vec d → ℝ}
    (hφ : ∀ n, Measurable (φ n)) :
    MeasurableSet {z : BlackwellCode d m | ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      ∀ ξ : PDE.Vec d,
        PDE.vecNormSq ξ ≤
            PDE.vecDot ξ (PDE.matVecMul ((blackwellDecode φ z).a x) ξ) ∧
          Lam⁻¹ * PDE.vecNormSq ξ ≤
            PDE.vecDot ξ (PDE.matVecMul ((blackwellDecode φ z).a x)⁻¹ ξ)} := by
  have hs := blackwell_measurableSet_elliptic Lam
    (M := fun p : BlackwellCode d m × PDE.Vec d => (blackwellDecode φ p.1).a p.2)
    (fun i j => blackwellValue_measurable hφ (Sum.inl (i, j)))
  exact (measurable_measure_prodMk_left (ν := (volume : Measure (PDE.Vec d))) hs.compl)
    (measurableSet_singleton 0)

/-- The set of admissible codes is measurable. -/
private theorem blackwellCode_measurableSet_admissible (Lam : ℝ) {φ : ℕ → PDE.Vec d → ℝ}
    (hφ : ∀ n, Measurable (φ n)) :
    MeasurableSet {z : BlackwellCode d m | InRealizationSpace Lam (blackwellDecode φ z)} := by
  have h2 : MeasurableSet (⋂ (k : Fin (m + 1)) (i : Fin d) (N : ℕ),
      {z : BlackwellCode d m | ∫⁻ x in Metric.closedBall (0 : PDE.Vec d) N,
        ‖blackwellValue φ z (Sum.inr (k, i)) x‖ₑ ^ ((2 * d : ℕ) : ℝ≥0∞).toReal < ∞}) := by
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun N => ?_
    refine measurableSet_lt ?_ measurable_const
    exact Measurable.lintegral_prod_right'
      (f := fun p : BlackwellCode d m × PDE.Vec d =>
        ‖blackwellValue φ p.1 (Sum.inr (k, i)) p.2‖ₑ ^ ((2 * d : ℕ) : ℝ≥0∞).toReal)
      ((blackwellValue_measurable hφ _).enorm.pow_const _)
  have heq : {z : BlackwellCode d m | InRealizationSpace Lam (blackwellDecode φ z)} =
      {z : BlackwellCode d m | ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
        ∀ ξ : PDE.Vec d,
          PDE.vecNormSq ξ ≤
              PDE.vecDot ξ (PDE.matVecMul ((blackwellDecode φ z).a x) ξ) ∧
            Lam⁻¹ * PDE.vecNormSq ξ ≤
              PDE.vecDot ξ (PDE.matVecMul ((blackwellDecode φ z).a x)⁻¹ ξ)} ∩
        ⋂ (k : Fin (m + 1)) (i : Fin d) (N : ℕ),
          {z : BlackwellCode d m | ∫⁻ x in Metric.closedBall (0 : PDE.Vec d) N,
            ‖blackwellValue φ z (Sum.inr (k, i)) x‖ₑ ^
              ((2 * d : ℕ) : ℝ≥0∞).toReal < ∞} := by
    ext z
    have hp : ∀ _ : Fin d, ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := fun i => by
      exact_mod_cast (show 2 * d ≠ 0 by have := i.pos; omega)
    have hcomp : ∀ (k : Fin (m + 1)) (i : Fin d),
        (fun x => (blackwellDecode φ z).b k x i) =
          fun x => blackwellValue φ z (Sum.inr (k, i)) x := fun k i =>
      funext fun x => blackwellDecode_b φ z k.2 x i
    have hlp : ∀ (k : Fin (m + 1)) (i : Fin d) (K : Set (PDE.Vec d)),
        MemLp (fun x => blackwellValue φ z (Sum.inr (k, i)) x) (2 * d : ℕ)
            (volume.restrict K) ↔
          ∫⁻ x in K, ‖blackwellValue φ z (Sum.inr (k, i)) x‖ₑ ^
            ((2 * d : ℕ) : ℝ≥0∞).toReal < ∞ := by
      intro k i K
      rw [memLp_iff]
      exact eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (hp i)
        (ENNReal.natCast_ne_top _)
        (blackwellValue_measurable_section hφ z _).aestronglyMeasurable
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨-, hell, hb⟩
      refine ⟨hell, fun k i N => (hlp k i _).mp ?_⟩
      rw [← hcomp k i]
      exact hb k _ (isCompact_closedBall _ _) i
    · rintro ⟨hell, hb⟩
      refine ⟨blackwellDecode_aestronglyMeasurable hφ z, hell, fun k K hK i => ?_⟩
      by_cases hk : k < m + 1
      · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : PDE.Vec d)
        obtain ⟨N, hN⟩ := exists_nat_ge R
        have h := (hlp ⟨k, hk⟩ i _).mpr (hb ⟨k, hk⟩ i N)
        rw [← hcomp ⟨k, hk⟩ i] at h
        exact h.mono_measure (Measure.restrict_mono_set _
          (hR.trans (Metric.closedBall_subset_closedBall hN)))
      · rw [blackwellDecode_b_zero φ z hk]
        exact MemLp.zero
  rw [heq]
  exact (blackwellCode_measurableSet_elliptic Lam hφ).inter h2

private theorem blackwellValue_measurable_integral {φ : ℕ → PDE.Vec d → ℝ}
    (hφ : ∀ n, Measurable (φ n)) (c : BlackwellComponent d m) (E : Set (PDE.Vec d)) :
    Measurable fun z : BlackwellCode d m => ∫ x in E, blackwellValue φ z c x := by
  have h : StronglyMeasurable fun z : BlackwellCode d m =>
      ∫ x in E, blackwellValue φ z c x :=
    StronglyMeasurable.integral_prod_right' (ν := volume.restrict E)
      (f := fun p : BlackwellCode d m × PDE.Vec d => blackwellValue φ p.1 c p.2)
      (blackwellValue_measurable hφ c).stronglyMeasurable
  exact h.measurable

/-- Every realization is coded, up to a.e. equality, by an admissible code. -/
private theorem blackwellCode_surjective {φ : ℕ → PDE.Vec d → ℝ}
    (hφ : ∀ n, Measurable (φ n))
    (huniv : ∀ u : PDE.Vec d → ℝ, AEMeasurable u volume → ∃ κ : ℕ → ℕ,
      ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
        Real.tan (limsup (fun n => φ (κ n) x) atTop) = u x)
    (ω : RealSpace d Lam) :
    ∃ z : BlackwellCode d m, InRealizationSpace Lam (blackwellDecode φ z) ∧
      (blackwellDecode φ z).a =ᵐ[volume] ω.1.a ∧
      ∀ k ≤ m, (blackwellDecode φ z).b k =ᵐ[volume] ω.1.b k := by
  have hcomp : ∀ c : BlackwellComponent d m, ∃ κ : ℕ → ℕ,
      ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
        Real.tan (limsup (fun n => φ (κ n) x) atTop) =
          Sum.elim (fun q => ω.1.a x q.1 q.2) (fun q => ω.1.b q.1 x q.2) c := by
    rintro (q | q)
    · exact huniv _ (aemeasurable_realization_a ω q.1 q.2)
    · exact huniv _ (aemeasurable_realization_b ω q.1 q.2)
  choose z hz using hcomp
  have ha : (blackwellDecode φ z).a =ᵐ[volume] ω.1.a := by
    have h : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ i j : Fin d,
        blackwellValue φ z (Sum.inl (i, j)) x = ω.1.a x i j :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hz (Sum.inl (i, j))
    refine h.mono fun x hx => ?_
    ext i j
    exact hx i j
  have hb : ∀ k ≤ m, (blackwellDecode φ z).b k =ᵐ[volume] ω.1.b k := by
    intro k hk
    have hk' : k < m + 1 := Nat.lt_succ_of_le hk
    have h : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ i : Fin d,
        blackwellValue φ z (Sum.inr (⟨k, hk'⟩, i)) x = ω.1.b k x i :=
      ae_all_iff.mpr fun i => hz (Sum.inr (⟨k, hk'⟩, i))
    refine h.mono fun x hx => funext fun i => ?_
    exact (blackwellDecode_b φ z hk' x i).trans (hx i)
  refine ⟨z, ⟨blackwellDecode_aestronglyMeasurable hφ z, ?_, fun k K hK i => ?_⟩, ha, hb⟩
  · filter_upwards [ha, ω.2.2.1] with x h1 h2
    rw [h1]
    exact h2
  · by_cases hk : k < m + 1
    · exact (ω.2.2.2 k K hK i).ae_eq (ae_restrict_of_ae
        ((hb k (Nat.le_of_lt_succ hk)).mono fun x hx => (congrFun hx i).symm))
    · rw [blackwellDecode_b_zero φ z hk]
      exact MemLp.zero

/-- **Standard Borel parametrization of the realization space.** There are a standard Borel space
`Z` and a map `π` from `Z` to the realization space, measurable for `F_m(ℝ^d)`, which reaches
every realization up to a.e. equality of `(a, b₀, …, b_m)`. -/
theorem blackwell_exists_parametrization (d : ℕ) (Lam : ℝ) (m : ℕ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (π : Z → RealSpace d Lam),
      Measurable[_, realSigmaOn Lam m univ] π ∧
        ∀ ω : RealSpace d Lam, ∃ z : Z, (π z).1.a =ᵐ[volume] ω.1.a ∧
          ∀ k ≤ m, (π z).1.b k =ᵐ[volume] ω.1.b k := by
  obtain ⟨φ, hφ, huniv⟩ := blackwell_exists_universal_family d
  let S : Set (BlackwellCode d m) := {z | InRealizationSpace Lam (blackwellDecode φ z)}
  have hS : MeasurableSet S := blackwellCode_measurableSet_admissible Lam hφ
  have : StandardBorelSpace S := hS.standardBorel
  let π : S → RealSpace d Lam := fun z => ⟨blackwellDecode φ z.1, z.2⟩
  refine ⟨S, inferInstance, this, π, ?_, fun ω => ?_⟩
  · have hint : ∀ (c : BlackwellComponent d m) (E : Set (PDE.Vec d)),
        Measurable fun z : S => ∫ x in E, blackwellValue φ z.1 c x := fun c E =>
      (blackwellValue_measurable_integral hφ c E).comp measurable_subtype_coe
    refine measurable_realSigmaOn_of_integrals (fun E i j => hint (Sum.inl (i, j)) E.1)
      fun E k hk i => ?_
    have h : (fun z : S => ∫ x in E.1, (π z).1.b k x i) =
        fun z : S => ∫ x in E.1,
          blackwellValue φ z.1 (Sum.inr (⟨k, Nat.lt_succ_of_le hk⟩, i)) x := by
      funext z
      exact integral_congr_ae (Eventually.of_forall fun x =>
        blackwellDecode_b φ z.1 (Nat.lt_succ_of_le hk) x i)
    rw [h]
    exact hint _ E.1
  · obtain ⟨z, hz, ha, hb⟩ := blackwellCode_surjective (m := m) hφ huniv ω
    exact ⟨⟨z, hz⟩, ha, hb⟩

/-- **Blackwell's theorem on the realization space**, event form: an `F_m(ℝ^d)`-event which does
not separate points that the countably generated σ-algebra `G ≤ F_m(ℝ^d)` cannot separate belongs
to `G`. -/
theorem measurableSet_of_countablyGenerated_le_realSigmaOn
    (G : MeasurableSpace (RealSpace d Lam))
    (hGc : @MeasurableSpace.CountablyGenerated (RealSpace d Lam) G)
    (hG : G ≤ realSigmaOn Lam m univ) {A : Set (RealSpace d Lam)}
    (hA : MeasurableSet[realSigmaOn Lam m univ] A)
    (hsat : ∀ ω ω' : RealSpace d Lam,
      (∀ s, MeasurableSet[G] s → (ω ∈ s ↔ ω' ∈ s)) → (ω ∈ A ↔ ω' ∈ A)) :
    MeasurableSet[G] A := by
  obtain ⟨Z, _, _, π, hπ, hsurj⟩ := blackwell_exists_parametrization d Lam m
  refine Foundations.blackwell_measurableSet_of_saturated (mX := realSigmaOn Lam m univ)
    G hGc hG π hπ (fun ω => ?_) hA hsat
  obtain ⟨z, ha, hb⟩ := hsurj ω
  refine ⟨z, fun s hs => ?_⟩
  exact (mem_iff_mem_of_ae_eq_of_measurableSet_realSigmaOn (ae_restrict_of_ae ha)
    (fun k hk => ae_restrict_of_ae (hb k hk)) hs).symm

/-- **Blackwell's theorem on the realization space**: for a countably generated
`G ≤ F_m(ℝ^d)`, an `F_m(ℝ^d)`-measurable function which is constant on the atoms of `G` is
`G`-measurable. -/
theorem measurable_of_countablyGenerated_le_realSigmaOn {β : Type*} [MeasurableSpace β]
    (G : MeasurableSpace (RealSpace d Lam))
    (hGc : @MeasurableSpace.CountablyGenerated (RealSpace d Lam) G)
    (hG : G ≤ realSigmaOn Lam m univ) {f : RealSpace d Lam → β}
    (hf : Measurable[realSigmaOn Lam m univ] f)
    (hconst : ∀ ω ω' : RealSpace d Lam,
      (∀ s, MeasurableSet[G] s → (ω ∈ s ↔ ω' ∈ s)) → f ω = f ω') :
    Measurable[G] f := by
  intro t ht
  refine measurableSet_of_countablyGenerated_le_realSigmaOn G hGc hG (hf ht) fun ω ω' h => ?_
  rw [mem_preimage, mem_preimage, hconst ω ω' h]

end IsotropicDrift.Construction

end
