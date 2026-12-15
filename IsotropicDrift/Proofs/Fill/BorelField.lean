/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFlat
public import IsotropicDrift.Proofs.Fill.FieldOperators
import IsotropicDrift.Proofs.Fill.FieldPairsSupported
import IsotropicDrift.Proofs.Fill.BorelAdjoint
import IsotropicDrift.Proofs.Fill.BorelCutoffs
import IsotropicDrift.Proofs.Fill.BorelData
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.Function.UniformIntegrable
import PDEFoundation.PDE.DGNM.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Borel dependence of the field fills

The operators `ℒ` and `ℒ*` of the interior fill depend measurably on the labels and the input
field on the domain of `FillBorelSpec` (Section 8). Where the cutoffs are not
supported the operators are the identity. Otherwise `ℒ*` of a bounded field is the explicit adjoint
composition, which has a jointly measurable representative; `ℒ*` on the conjugate exponent is the
limit of its values on truncations, and `ℒ` is obtained from `ℒ*` by duality.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra PDE.DGNM
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fill_abs_coord_le (v : Vec d) (i : Fin d) : |v i| ≤ vecEuclideanNorm v := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm v i).trans (norm_le_vecEuclideanNorm v)

private theorem measurable_vecDot_integral {X : Type*} [MeasurableSpace X]
    {F G : X × Vec d → Vec d} (hF : Measurable F) (hG : Measurable G) (μ : Measure (Vec d))
    [SFinite μ] : Measurable fun x => ∫ y, vecDot (F (x, y)) (G (x, y)) ∂μ := by
  have h : Measurable fun p => vecDot (F p) (G p) := by
    change Measurable fun p => ∑ k, F p k * G p k
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp hF).mul ((measurable_pi_apply k).comp hG)
  exact (StronglyMeasurable.integral_prod_right' (ν := μ) h.stronglyMeasurable).measurable

/-- The local integrals of `ℒ Y` are obtained by testing `Y` against `ℒ*` of an indicator. -/
private theorem fill_setIntegral_forward_eq {Ω E : Set (Vec d)} (hE : MeasurableSet E)
    {F A : (Vec d → Vec d) → Vec d → Vec d} {Y Z : Vec d → Vec d} (i : Fin d)
    (hZ : Z = E.indicator (fun _ => basisVec i))
    (hpair : (∫ x in Ω, vecDot (F Y x) (Z x)) = ∫ x in Ω, vecDot (Y x) (A Z x)) :
    (∫ x in E, F Y x i ∂volume.restrict Ω) = ∫ x in Ω, vecDot (Y x) (A Z x) := by
  rw [← hpair, ← integral_indicator hE]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change E.indicator (fun x => F Y x i) x = vecDot (F Y x) (Z x)
  rw [hZ]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx, indicator_of_mem hx, vecDot_comm]
    simp [vecDot, basisVec, Pi.single_apply]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, vecDot_zero_right]

private theorem tendsto_fill_truncation_norm {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {t : ℝ≥0∞} {Y : Vec d → Vec d}
    (hY : ∀ k, MemLp (fun x => Y x k) t μ) :
    Tendsto (fun m : ℕ => eLpNorm (fun x => vecEuclideanNorm
      (Y x - {y | ‖Y y‖ ≤ (m : ℝ)}.indicator Y x)) t μ) atTop (𝓝 0) := by
  have hYm : MemLp Y t μ := MemLp.of_eval hY
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases hεtop : ε = ⊤
  · exact Eventually.of_forall fun _ => hεtop ▸ le_top
  let c : ℝ := Real.sqrt d + 1
  have hc : 0 < c := by positivity
  have hδ : 0 < ε.toReal / c := div_pos (ENNReal.toReal_pos hε.ne' hεtop) hc
  let Y' := hYm.aestronglyMeasurable.mk Y
  have hY' : Y =ᵐ[μ] Y' := hYm.aestronglyMeasurable.ae_eq_mk
  obtain ⟨M, _, hM⟩ := (hYm.ae_eq hY').eLpNorm_indicator_norm_ge_pos_le
    hYm.aestronglyMeasurable.stronglyMeasurable_mk (ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [eventually_ge_atTop ⌈M⌉₊] with m hm
  have hMm : M ≤ (m : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hm)
  have hpt : ∀ᵐ x ∂μ,
      ‖vecEuclideanNorm (Y x - {y | ‖Y y‖ ≤ (m : ℝ)}.indicator Y x)‖ ≤
        c * ‖{y | M ≤ ‖Y' y‖₊}.indicator Y' x‖ := by
    filter_upwards [hY'] with x he
    rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    by_cases hx : ‖Y x‖ ≤ (m : ℝ)
    · rw [indicator_of_mem (show x ∈ {y | ‖Y y‖ ≤ (m : ℝ)} from hx), sub_self,
        vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg hc.le (norm_nonneg _)
    · have hxM : x ∈ {y | M ≤ ‖Y' y‖₊} := by
        change M ≤ ‖Y' x‖
        rw [← he]
        exact hMm.trans (not_le.mp hx).le
      rw [indicator_of_notMem (show x ∉ {y | ‖Y y‖ ≤ (m : ℝ)} from hx), sub_zero,
        indicator_of_mem hxM, ← he]
      exact (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have haes : AEStronglyMeasurable (fun x => vecEuclideanNorm
      (Y x - {y | ‖Y y‖ ≤ (m : ℝ)}.indicator Y x)) μ := by
    have hsm := hYm.aestronglyMeasurable.stronglyMeasurable_mk
    have h2 : AEStronglyMeasurable ({y | ‖Y y‖ ≤ (m : ℝ)}.indicator Y) μ := by
      refine ((hsm.indicator (measurableSet_le hsm.norm.measurable
        (measurable_const (a := (m : ℝ))))).aestronglyMeasurable (μ := μ)).congr ?_
      filter_upwards [hY'] with x he
      change {y | ‖Y' y‖ ≤ (m : ℝ)}.indicator Y' x = {y | ‖Y y‖ ≤ (m : ℝ)}.indicator Y x
      by_cases hx : ‖Y x‖ ≤ (m : ℝ)
      · rw [indicator_of_mem (show x ∈ {y | ‖Y y‖ ≤ (m : ℝ)} from hx),
          indicator_of_mem (show x ∈ {y | ‖Y' y‖ ≤ (m : ℝ)} by
            change ‖Y' x‖ ≤ (m : ℝ)
            rwa [← he]), he]
      · rw [indicator_of_notMem (show x ∉ {y | ‖Y y‖ ≤ (m : ℝ)} from hx),
          indicator_of_notMem (show x ∉ {y | ‖Y' y‖ ≤ (m : ℝ)} by
            change ¬‖Y' x‖ ≤ (m : ℝ)
            rwa [← he])]
    exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (hYm.aestronglyMeasurable.sub h2)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul haes hpt t).trans ?_
  refine (mul_le_mul_right hM _).trans ?_
  rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne', ENNReal.ofReal_toReal hεtop]

/-- Local integrals of a vector-valued operator bounded on `L^t` converge along truncations. -/
private theorem tendsto_fill_setIntegral_truncation {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {t : ℝ≥0∞} (ht : 1 ≤ t) {W : Vec d → Vec d} {V : ℕ → Vec d → Vec d}
    (hW : ∀ k, MemLp (fun x => W x k) t μ) (hV : ∀ m k, MemLp (fun x => V m x k) t μ)
    (h : Tendsto (fun m => eLpNorm (fun x => vecEuclideanNorm (W x - V m x)) t μ) atTop (𝓝 0))
    (E : Set (Vec d)) (i : Fin d) :
    Tendsto (fun m => ∫ x in E, V m x i ∂μ) atTop (𝓝 (∫ x in E, W x i ∂μ)) := by
  refine tendsto_setIntegral_of_L1' (fun x => W x i)
    (Eventually.of_forall fun m => (hV m i).integrable ht) ?_ E
  let c : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / t.toReal)
  have hb (m : ℕ) : eLpNorm ((fun x => V m x i) - fun x => W x i) 1 μ ≤
      eLpNorm (fun x => vecEuclideanNorm (W x - V m x)) t μ * c := by
    have hm : AEStronglyMeasurable ((fun x => V m x i) - fun x => W x i) μ :=
      (hV m i).aestronglyMeasurable.sub (hW i).aestronglyMeasurable
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ ht hm).trans (mul_le_mul_left ?_ _)
    refine eLpNorm_mono hm fun x => ?_
    change |V m x i - W x i| ≤ ‖vecEuclideanNorm (W x - V m x)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _), abs_sub_comm]
    exact fill_abs_coord_le (W x - V m x) i
  have hc : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    by_cases htop : t = ⊤
    · simp [htop]
    have h1 : 1 ≤ t.toReal := by
      simpa using ENNReal.toReal_mono htop ht
    exact (div_le_one (zero_lt_one.trans_le h1)).mpr h1
  have hlim := ENNReal.Tendsto.mul_const h (Or.inr hc)
  rw [zero_mul] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hb

/-- Both field operators, for listed labels with supported cutoffs: their local integrals are
measurable in the parameter. -/
private theorem measurable_fill_field_supported (hd : 3 ≤ d) (p : ConstructionParams d) (n : ℕ)
    {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    {X : Type*} [MeasurableSpace X] {N : ℕ} {β : Fin N → X → Label d}
    (hβ : ∀ i, Measurable (β i)) (hinj : ∀ x, Function.Injective (fun i => β i x))
    (J : X → Set (Label d)) (hrange : ∀ x, (range fun i => β i x) = J x)
    (hyp : ∀ x, FillHypI p n (J x) Ω) (hs : ∀ x, FillCutoffSupported (J x) 7 7.8 8 9)
    (Y : X → Vec d → Vec d)
    (hread : ∀ (E : BoundedBorel (univ : Set (Vec d))) (k : Fin d),
      Measurable fun x => ∫ y in E.val, Y x y k)
    (hY : ∀ x, VecMemLp (conjExp (4 * d)) Ω (Y x))
    {E : Set (Vec d)} (hE : MeasurableSet E) (i : Fin d) :
    (Measurable fun x => ∫ y in E, fillL hd (J x) Ω (Y x) y i ∂volume.restrict Ω) ∧
      Measurable fun x => ∫ y in E, fillLs hd (J x) Ω (Y x) y i ∂volume.restrict Ω := by
  classical
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hfin
  let t := conjExp (4 * d)
  have ht : 1 ≤ t := one_le_conjExp_four_mul hd
  have hr (i : Fin N) (x : X) : 0 < (β i x).radius := by
    obtain ⟨H, hH, hIH⟩ := (hyp x).2.1
    exact (hH.1.1 _ (hIH (hrange x ▸ mem_range_self i))).1
  let I : X → Finset (Label d) := fun x => Finset.univ.image (fun i => β i x)
  have hI (x : X) : (↑(I x) : Set (Label d)) = range fun i => β i x := by
    simp only [I, Finset.coe_image, Finset.coe_univ, image_univ]
  have hxI (x : X) : (↑(I x) : Set (Label d)) = J x := (hI x).trans (hrange x)
  have hn (x : X) : ∀ γ ∈ I x, γ.generation ≤ n := by
    intro γ hγ
    obtain ⟨H, hH, hIH⟩ := (hyp x).2.1
    exact (hH.1.1 γ (hIH (hxI x ▸ Finset.mem_coe.mpr hγ))).2.2
  have hballs (x : X) : fillBalls (↑(I x)) 9 ⊆ Ω := by
    rw [hxI]
    exact subset_closure.trans (hyp x).2.2.2
  have hsub (k : Fin N) (x : X) : eAnnulus (β k x).center (7 * (cRad d * (β k x).radius))
      (9 * (cRad d * (β k x).radius)) ⊆ Ω := fun y hy =>
    hballs x (mem_iUnion₂.mpr ⟨β k x, hI x ▸ mem_range_self k, hy.2⟩)
  have hpair (x : X) : ∃ F A : (Vec d → Vec d) → Vec d → Vec d,
      FillFieldPair hd (J x) Ω F A ∧
        ∀ U V, VecMemLp t Ω U → VecMemLp (4 * d : ℕ) Ω V →
          (∫ y in Ω, vecDot (F U y) (V y)) = ∫ y in Ω, vecDot (U y) (A V y) := by
    obtain ⟨H, hH, hIH⟩ := (hyp x).2.1
    have h := exists_fillFieldPair_of_supported hd p.S hH (I := I x)
      (by rw [hxI]; exact hIH) (by rw [hxI]; exact hs x) hfin (hballs x)
    rwa [hxI] at h
  choose F A hFA hdual using hpair
  have hop (x : X) (U : Vec d → Vec d) (hU : VecMemLp t Ω U) :=
    fillL_ae_eq hd hΩ hfin (hFA x) hU
  have hrev (Z : X → Vec d → Vec d) {G₀ : X × Vec d → Vec d} (hG₀ : Measurable G₀)
      (hae : ∀ x, (fun y => G₀ (x, y)) =ᵐ[volume.restrict Ω] Z x)
      (hZ : ∀ x, VecMemLp 2 Ω (Z x)) :
      ∃ G : X × Vec d → Vec d, Measurable G ∧
        ∀ x, A x (Z x) =ᵐ[volume.restrict Ω] fun y => G (x, y) := by
    obtain ⟨G, hG, h⟩ := exists_adjoint_composition_representative (by omega : 2 ≤ d) hβ hinj
      hr I hI hsub (n + 1) Z hG₀ hae hZ
    refine ⟨G, hG, fun x => ?_⟩
    have h1 := ((hFA x).2.1 (Z x) (hZ x)).2
    rw [← hxI x, fillReverseForm_coe (I x) (hn x)] at h1
    exact h1.trans (h x).symm
  have hrep (k : Fin d) : ∃ G : X × Vec d → ℝ, Measurable G ∧
      ∀ x, (fun y => G (x, y)) =ᵐ[volume] Ω.indicator (fun y => Y x y k) :=
    exists_fill_borel_representative (fun x y => Y x y k) hΩ (fun E => hread E k)
      (fun x => (hY x k).integrable ht)
  choose Yk hYk hYkae using hrep
  let Yh : X × Vec d → Vec d := fun q k => Yk k q
  have hYh : Measurable Yh := measurable_pi_iff.mpr hYk
  have hYhae (x : X) : (fun y => Yh (x, y)) =ᵐ[volume.restrict Ω] Y x := by
    have hall : ∀ᵐ y ∂volume, ∀ k, Yk k (x, y) = Ω.indicator (fun y => Y x y k) y :=
      ae_all_iff.mpr fun k => hYkae k x
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hΩ] with y hy hyΩ
    funext k
    exact (hy k).trans (indicator_of_mem hyΩ _)
  constructor
  · let Z : Vec d → Vec d := E.indicator (fun _ => basisVec i)
    have hZm : Measurable Z := measurable_const.indicator hE
    have hZt (q : ℝ≥0∞) : VecMemLp q Ω Z := by
      intro k
      refine MemLp.of_bound ((measurable_pi_apply k).comp hZm).aestronglyMeasurable 1
        (Eventually.of_forall fun y => ?_)
      change ‖E.indicator (fun _ => (basisVec i : Vec d)) y k‖ ≤ 1
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy]
        simp only [basisVec, Pi.single_apply]
        split <;> simp
      · rw [indicator_of_notMem hy]
        simp
    obtain ⟨G, hG, hGae⟩ := hrev (fun _ => Z) (G₀ := fun q => Z q.2) (hZm.comp measurable_snd)
      (fun _ => EventuallyEq.rfl) (fun _ => hZt 2)
    have he : (fun x => ∫ y in E, fillL hd (J x) Ω (Y x) y i ∂volume.restrict Ω) =
        fun x => ∫ y in Ω, vecDot (Yh (x, y)) (G (x, y)) := by
      funext x
      have h1 : (∫ y in E, fillL hd (J x) Ω (Y x) y i ∂volume.restrict Ω) =
          ∫ y in E, F x (Y x) y i ∂volume.restrict Ω :=
        integral_congr_ae (ae_restrict_of_ae ((hop x (Y x) (hY x)).1.mono fun y hy =>
          congrArg (fun v : Vec d => v i) hy))
      rw [h1, fill_setIntegral_forward_eq hE (F := F x) (A := A x) (Y := Y x) i rfl
        (hdual x (Y x) Z (hY x) (hZt _))]
      refine integral_congr_ae ?_
      filter_upwards [hYhae x, hGae x] with y h2 h3
      rw [h2, h3]
    rw [he]
    exact measurable_vecDot_integral hYh hG (volume.restrict Ω)
  · let T : ℕ → X × Vec d → Vec d := fun m => {q | ‖Yh q‖ ≤ (m : ℝ)}.indicator Yh
    have hTm (m : ℕ) : Measurable (T m) :=
      hYh.indicator (measurableSet_le hYh.norm measurable_const)
    let Z : ℕ → X → Vec d → Vec d := fun m x => {y | ‖Y x y‖ ≤ (m : ℝ)}.indicator (Y x)
    have hTae (m : ℕ) (x : X) : (fun y => T m (x, y)) =ᵐ[volume.restrict Ω] Z m x := by
      filter_upwards [hYhae x] with y hy
      by_cases h : ‖Y x y‖ ≤ (m : ℝ)
      · have h' : (x, y) ∈ {q | ‖Yh q‖ ≤ (m : ℝ)} := by
          change ‖Yh (x, y)‖ ≤ (m : ℝ)
          rwa [hy]
        simp only [T, Z, indicator_of_mem h',
          indicator_of_mem (show y ∈ {y | ‖Y x y‖ ≤ (m : ℝ)} from h), hy]
      · have h' : (x, y) ∉ {q | ‖Yh q‖ ≤ (m : ℝ)} := by
          change ¬‖Yh (x, y)‖ ≤ (m : ℝ)
          rwa [hy]
        simp only [T, Z, indicator_of_notMem h',
          indicator_of_notMem (show y ∉ {y | ‖Y x y‖ ≤ (m : ℝ)} from h)]
    have hZ (m : ℕ) (x : X) (q : ℝ≥0∞) : VecMemLp q Ω (Z m x) := by
      intro k
      have haem : AEStronglyMeasurable (fun y => Z m x y k) (volume.restrict Ω) := by
        have h : Measurable fun y => T m (x, y) k :=
          (measurable_pi_apply k).comp ((hTm m).comp measurable_prodMk_left)
        exact h.aestronglyMeasurable.congr ((hTae m x).mono fun y hy =>
          congrArg (fun v : Vec d => v k) hy)
      refine MemLp.of_bound haem (m : ℝ) (Eventually.of_forall fun y => ?_)
      change ‖{y | ‖Y x y‖ ≤ (m : ℝ)}.indicator (Y x) y k‖ ≤ (m : ℝ)
      by_cases h : ‖Y x y‖ ≤ (m : ℝ)
      · rw [indicator_of_mem (show y ∈ {y | ‖Y x y‖ ≤ (m : ℝ)} from h)]
        exact (norm_le_pi_norm (Y x y) k).trans h
      · rw [indicator_of_notMem (show y ∉ {y | ‖Y x y‖ ≤ (m : ℝ)} from h)]
        simp
    have hG (m : ℕ) := hrev (Z m) (hTm m) (hTae m) (fun x => hZ m x 2)
    choose G hGm hGae using hG
    have hmeas (m : ℕ) : Measurable fun x => ∫ y in E, G m (x, y) i ∂volume.restrict Ω := by
      have h : Measurable fun q => G m q i := (measurable_pi_apply i).comp (hGm m)
      exact (StronglyMeasurable.integral_prod_right'
        (ν := (volume.restrict Ω).restrict E) h.stronglyMeasurable).measurable
    refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun x => ?_)
    obtain ⟨-, -, ⟨K, _, hb⟩, hl⟩ := hFA x
    have hsubm (m : ℕ) : VecMemLp t Ω (Y x - Z m x) := fun k => (hY x k).sub (hZ m x t k)
    have hdiff (m : ℕ) : (fun y => A x (Y x) y - A x (Z m x) y) =ᵐ[volume.restrict Ω]
        A x (Y x - Z m x) := by
      have h := (hl (Y x - Z m x) (Z m x) (hsubm m) (hZ m x t) 1).2
      rw [one_smul, sub_add_cancel] at h
      filter_upwards [h] with y hy
      rw [hy, Pi.add_apply, Pi.smul_apply, one_smul, add_sub_cancel_right]
    have hnorm : Tendsto (fun m => eLpNorm (fun y => vecEuclideanNorm
        (A x (Y x) y - A x (Z m x) y)) t (volume.restrict Ω)) atTop (𝓝 0) := by
      have h0 := tendsto_fill_truncation_norm (μ := volume.restrict Ω) (t := t) (hY x)
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) h0
        (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => zero_le) fun m => ?_
      have h2 := (hb _ (hsubm m)).2.2
      refine le_of_eq_of_le (eLpNorm_congr_ae ((hdiff m).mono fun y hy =>
        congrArg vecEuclideanNorm hy)) h2
    have hlim := tendsto_fill_setIntegral_truncation (μ := volume.restrict Ω) ht
      (W := A x (Y x)) (V := fun m => A x (Z m x)) (hb _ (hY x)).2.1
      (fun m => (hb _ (hZ m x t)).2.1) hnorm E i
    have he : (∫ y in E, A x (Y x) y i ∂volume.restrict Ω) =
        ∫ y in E, fillLs hd (J x) Ω (Y x) y i ∂volume.restrict Ω :=
      integral_congr_ae (ae_restrict_of_ae ((hop x (Y x) (hY x)).2.symm.mono fun y hy =>
        congrArg (fun v : Vec d => v i) hy))
    rw [he] at hlim
    refine hlim.congr fun m => ?_
    exact integral_congr_ae (ae_restrict_of_ae ((hGae m x).mono fun y hy =>
      congrArg (fun v : Vec d => v i) hy))

/-- The field operators of the interior fill are Borel in the labels and the input. -/
theorem fillL_borel (hd : 3 ≤ d) (p : ConstructionParams d) (n : ℕ) (Ω : Set (Vec d)) :
    IsBorelIn (ι := Fin d) (MeasurableSpace.prod ballsSigma (fieldsSigma (Fin d)))
        {a | FillHypI p n a.1 Ω ∧ FillDomL Ω a.2}
        (fun a x => Ω.indicator (fillL hd a.1 Ω a.2) x) ∧
      IsBorelIn (ι := Fin d) (MeasurableSpace.prod ballsSigma (fieldsSigma (Fin d)))
        {a | FillHypI p n a.1 Ω ∧ FillDomL Ω a.2}
        (fun a x => Ω.indicator (fillLs hd a.1 Ω a.2) x) := by
  classical
  let : MeasurableSpace (Set (Label d)) := ballsSigma
  let : MeasurableSpace (Vec d → Fin d → ℝ) := fieldsSigma (Fin d)
  let dom : Set (Set (Label d) × (Vec d → Fin d → ℝ)) :=
    {a | FillHypI p n a.1 Ω ∧ FillDomL Ω a.2}
  have key (E : BoundedBorel (univ : Set (Vec d))) (i : Fin d) :
      (Measurable fun a : dom => ∫ x in E.val,
        Ω.indicator (fillL hd a.val.1 Ω a.val.2) x i) ∧
      Measurable fun a : dom => ∫ x in E.val,
        Ω.indicator (fillLs hd a.val.1 Ω a.val.2) x i := by
    rcases isEmpty_or_nonempty dom with hempty | ⟨⟨a₀, ha₀⟩⟩
    · exact ⟨measurable_of_empty _, measurable_of_empty _⟩
    obtain ⟨x₀, s, hs, hΩ⟩ := ha₀.1.2.2.1
    have hΩm : MeasurableSet Ω := hΩ ▸ (Foundations.PoincareForms.isOpen_cube x₀ s).measurableSet
    have hvol : volume Ω ≠ ⊤ := hΩ ▸ (Foundations.PoincareForms.volume_cube_lt_top x₀ hs).ne
    have hEm : MeasurableSet E.val := E.property.1
    have hint (V : Vec d → Vec d) : (∫ x in E.val, Ω.indicator V x i) =
        ∫ x in E.val, V x i ∂volume.restrict Ω := by
      rw [Measure.restrict_restrict hEm, ← setIntegral_indicator hΩm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ω <;> simp [hx]
    simp only [hint]
    have hfinI (a : dom) : a.val.1.Finite := a.property.1.1
    have hF : Measurable (fun a : dom => a.val.1) := measurable_fst.comp measurable_subtype_coe
    have hmain (N : ℕ) (T : Set dom) (β : Fin N → T → Label d) (hβ : ∀ i, Measurable (β i))
        (hinj : ∀ x : T, Function.Injective (fun i => β i x))
        (hrange : ∀ x : T, (range fun i => β i x) = x.val.val.1) :
        (Measurable fun x : T => ∫ y in E.val,
          fillL hd x.val.val.1 Ω x.val.val.2 y i ∂volume.restrict Ω) ∧
        Measurable fun x : T => ∫ y in E.val,
          fillLs hd x.val.val.1 Ω x.val.val.2 y i ∂volume.restrict Ω := by
      have hr (i : Fin N) (x : T) : 0 < (β i x).radius := by
        obtain ⟨H, hH, hIH⟩ := x.val.property.1.2.1
        exact (hH.1.1 _ (hIH (hrange x ▸ mem_range_self i))).1
      let G : Set T := {x | FillCutoffSupported x.val.val.1 7 7.8 8 9}
      have hG : MeasurableSet G := by
        have h := measurableSet_fillCutoffSupported hβ hr (p₁ := 7) (p₂ := 7.8) (p₃ := 8)
          (p₄ := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simp only [hrange] at h
        exact h
      have hw : Measurable (fun x : T => x.val.val.2) :=
        (measurable_snd.comp measurable_subtype_coe).comp measurable_subtype_coe
      have hread (E : BoundedBorel (univ : Set (Vec d))) (k : Fin d) :
          Measurable fun x : T => ∫ y in E.val, x.val.val.2 y k :=
        measurable_fields_read (w := fun x : T => x.val.val.2) hw E k
      have hsup := measurable_fill_field_supported hd p n hΩm hvol (X := G)
        (β := fun i x => β i x.val) (fun i => (hβ i).comp measurable_subtype_coe)
        (fun x => hinj x.val) (fun x => x.val.val.val.1) (fun x => hrange x.val)
        (fun x => x.val.val.property.1) (fun x => x.property) (fun x => x.val.val.val.2)
        (fun E k => (hread E k).comp measurable_subtype_coe)
        (fun x => x.val.val.property.2) hEm i
      have hid : Measurable fun x : ↥(Gᶜ) => ∫ y in E.val,
          x.val.val.val.2 y i ∂volume.restrict Ω := by
        have hb : MeasurableSet (E.val ∩ Ω) ∧ Bornology.IsBounded (E.val ∩ Ω) ∧
            E.val ∩ Ω ⊆ (univ : Set (Vec d)) :=
          ⟨hEm.inter hΩm, E.property.2.1.subset inter_subset_left, subset_univ _⟩
        have h : Measurable fun x : T => ∫ y in E.val ∩ Ω, x.val.val.2 y i :=
          hread ⟨E.val ∩ Ω, hb⟩ i
        simp only [Measure.restrict_restrict hEm]
        exact h.comp measurable_subtype_coe
      constructor
      · refine measurable_of_restrict_of_restrict_compl hG hsup.1 ?_
        refine (Eq.subst (motive := Measurable) (funext fun x => ?_) hid)
        change _ = ∫ y in E.val,
          fillL hd x.val.val.val.1 Ω x.val.val.val.2 y i ∂volume.restrict Ω
        rw [(fillL_eq_of_not_supported hd Ω x.property _).1]
      · refine measurable_of_restrict_of_restrict_compl hG hsup.2 ?_
        refine (Eq.subst (motive := Measurable) (funext fun x => ?_) hid)
        change _ = ∫ y in E.val,
          fillLs hd x.val.val.val.1 Ω x.val.val.val.2 y i ∂volume.restrict Ω
        rw [(fillL_eq_of_not_supported hd Ω x.property _).2]
    exact ⟨fill_measurable_by_enumeration (fun a : dom => a.val.1) hF hfinI _
        (fun N T β hβ hinj hrange => (hmain N T β hβ hinj hrange).1),
      fill_measurable_by_enumeration (fun a : dom => a.val.1) hF hfinI _
        (fun N T β hβ hinj hrange => (hmain N T β hβ hinj hrange).2)⟩
  refine ⟨?_, ?_⟩
  · unfold IsBorelIn
    exact measurable_pi_iff.mpr fun E => measurable_pi_iff.mpr fun i => (key E i).1
  · unfold IsBorelIn
    exact measurable_pi_iff.mpr fun E => measurable_pi_iff.mpr fun i => (key E i).2

end IsotropicDrift.Construction

end
