/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFlat
public import IsotropicDrift.Proofs.Fill.ScalarOperators
import IsotropicDrift.Proofs.Fill.BorelComposition
import IsotropicDrift.Proofs.Fill.BorelCutoffs
import IsotropicDrift.Proofs.Fill.BorelData
import IsotropicDrift.Proofs.Fill.CutWindowMeasurable
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Proofs.Clearing.MeasurableSource
import IsotropicDrift.Proofs.Clearing.BorelRepresentative
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.HarnackCore.BallTools
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Borel dependence of the scalar fills

The interior fill `Φ` and the component fill `Φ_D` depend measurably on the labels, through the
counting σ-algebra, and on the input, through its local integrals, on the domains of
`FillBorelSpec` (Section 8).
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fill_cRad_pos (d : ℕ) : 0 < cRad d := by unfold cRad; positivity

private theorem fill_annulus_subset_nine {I : Set (Label d)} {β : Label d} (hβ : β ∈ I)
    (hr : 0 < β.radius) {a b c : ℝ} (hbc : b ≤ c) :
    eAnnulus β.center a (b * (cRad d * β.radius)) ⊆ fillBalls I c := fun _ hy =>
  mem_iUnion₂.mpr ⟨β, hβ, hy.2.trans_le
    (mul_le_mul_of_nonneg_right hbc (mul_pos (fill_cRad_pos d) hr).le)⟩

private theorem measurableSet_mem_eAnnulus {X : Type*} [MeasurableSpace X]
    {c : X → Vec d} {a b : X → ℝ} (hc : Measurable c) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p : X × Vec d | p.2 ∈ eAnnulus (c p.1) (a p.1) (b p.1)} := by
  have hm : Measurable (fun p : X × Vec d => vecEuclideanNorm (p.2 - c p.1)) :=
    continuous_vecEuclideanNorm.measurable.comp (measurable_snd.sub (hc.comp measurable_fst))
  exact (measurableSet_lt (ha.comp measurable_fst) hm).inter
    (measurableSet_lt hm (hb.comp measurable_fst))

/-- The interior scalar fill of a jointly measurable input, for listed labels, is jointly
measurable. -/
private theorem measurable_interior_composition {X : Type*} [MeasurableSpace X] {N : ℕ}
    {β : Fin N → X → Label d} (hβ : ∀ i, Measurable (β i))
    (hinj : ∀ x, Function.Injective (fun i => β i x)) (hr : ∀ i x, 0 < (β i x).radius)
    (I : X → Finset (Label d)) (hI : ∀ x, (↑(I x) : Set (Label d)) = range fun i => β i x)
    {Z : X × Vec d → ℝ} (hZ : Measurable Z) (j : ℕ) :
    Measurable (fun p : X × Vec d =>
      fillScalarThrough (I p.1) (hierarchyFillCutoff (↑(I p.1)) 7 7.8 8 9)
        (fun β => integralAverage (eAnnulus β.center (7 * (cRad d * β.radius))
          (9 * (cRad d * β.radius)))) j (fun y => Z (p.1, y)) p.2) := by
  refine measurable_fillThrough_listed hβ hinj I hI
    (fun x γ z => fillScalarStep (hierarchyFillCutoff (↑(I x)) 7 7.8 8 9 γ)
      (integralAverage (eAnnulus γ.center (7 * (cRad d * γ.radius))
        (9 * (cRad d * γ.radius))) z) z) (fun i W hW => ?_) Z hZ j
  have hξ : Measurable (fun p : X × Vec d =>
      hierarchyFillCutoff (↑(I p.1)) 7 7.8 8 9 (β i p.1) p.2) := by
    simp only [hI]
    exact measurable_fill_cutoff hβ hr 7 7.8 (by norm_num) (by norm_num) i
  have hm : Measurable (fun x => integralAverage
      (eAnnulus (β i x).center (7 * (cRad d * (β i x).radius))
        (9 * (cRad d * (β i x).radius))) (fun y => W (x, y))) :=
    measurable_integralAverage_moving _ (measurableSet_mem_eAnnulus
      (measurable_fill_center hβ i) (measurable_fill_radius hβ i 7)
      (measurable_fill_radius hβ i 9)) hW
  exact ((measurable_const.sub hξ).mul hW).add (hξ.mul (hm.comp measurable_fst))

/-- The component scalar fill of a jointly measurable input, for listed labels and a domain
whose containment of the cut balls is measurable, is jointly measurable. -/
private theorem measurable_component_composition {X : Type*} [MeasurableSpace X] {N : ℕ}
    {β : Fin N → X → Label d} (hβ : ∀ i, Measurable (β i))
    (hinj : ∀ x, Function.Injective (fun i => β i x)) (hr : ∀ i x, 0 < (β i x).radius)
    (I : X → Finset (Label d)) (hI : ∀ x, (↑(I x) : Set (Label d)) = range fun i => β i x)
    (D : X → Set (Vec d))
    (hD : ∀ i, MeasurableSet {x | closedEBall (β i x).center
      (3.50 * (cRad d * (β i x).radius)) ⊆ D x})
    {Z : X × Vec d → ℝ} (hZ : Measurable Z) (j : ℕ) :
    Measurable (fun p : X × Vec d =>
      fillScalarThrough (I p.1) (hierarchyFillCutoff (↑(I p.1)) 3.30 3.46 3.50 3.58)
        (componentFillMean (D p.1)) j (fun y => Z (p.1, y)) p.2) := by
  classical
  refine measurable_fillThrough_listed hβ hinj I hI
    (fun x γ z => fillScalarStep (hierarchyFillCutoff (↑(I x)) 3.30 3.46 3.50 3.58 γ)
      (componentFillMean (D x) γ z) z) (fun i W hW => ?_) Z hZ j
  have hξ : Measurable (fun p : X × Vec d =>
      hierarchyFillCutoff (↑(I p.1)) 3.30 3.46 3.50 3.58 (β i p.1) p.2) := by
    simp only [hI]
    exact measurable_fill_cutoff hβ hr 3.30 3.46 (by norm_num) (by norm_num) i
  have hm : Measurable (fun x => componentFillMean (D x) (β i x) (fun y => W (x, y))) := by
    have h : Measurable (fun x => integralAverage
        (eAnnulus (β i x).center (3.30 * (cRad d * (β i x).radius))
          (3.58 * (cRad d * (β i x).radius))) (fun y => W (x, y))) :=
      measurable_integralAverage_moving _ (measurableSet_mem_eAnnulus
        (measurable_fill_center hβ i) (measurable_fill_radius hβ i 3.30)
        (measurable_fill_radius hβ i 3.58)) hW
    exact Measurable.ite (hD i) h measurable_const
  exact ((measurable_const.sub hξ).mul hW).add (hξ.mul (hm.comp measurable_fst))

/-- The interior scalar fill is Borel in the labels and the input. -/
theorem fillPhi_borel (p : ConstructionParams d) (n : ℕ) (Ω : Set (Vec d)) :
    IsBorelIn (ι := Unit) (MeasurableSpace.prod ballsSigma (fieldsSigma Unit))
      {a | FillHypI p n a.1 Ω ∧ FillDomPhi Ω (fun x => a.2 x ())}
      (fun a x _ => Ω.indicator (fillPhi a.1 Ω (fun y => a.2 y ())) x) := by
  classical
  let : MeasurableSpace (Set (Label d)) := ballsSigma
  let : MeasurableSpace (Vec d → Unit → ℝ) := fieldsSigma Unit
  unfold IsBorelIn
  refine measurable_pi_iff.mpr fun E => measurable_pi_iff.mpr fun _ => ?_
  let dom : Set (Set (Label d) × (Vec d → Unit → ℝ)) :=
    {a | FillHypI p n a.1 Ω ∧ FillDomPhi Ω (fun x => a.2 x ())}
  change Measurable fun a : dom => ∫ x in E.val,
    Ω.indicator (fillPhi a.val.1 Ω (fun y => a.val.2 y ())) x
  rcases isEmpty_or_nonempty dom with hempty | ⟨⟨a₀, ha₀⟩⟩
  · exact measurable_of_empty _
  obtain ⟨x₀, s, hs, hΩ⟩ := ha₀.1.2.2.1
  have hΩm : MeasurableSet Ω := hΩ ▸ (Foundations.PoincareForms.isOpen_cube x₀ s).measurableSet
  have hvol : volume Ω ≠ ⊤ := hΩ ▸ (Foundations.PoincareForms.volume_cube_lt_top x₀ hs).ne
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hvol
  refine fill_measurable_by_enumeration (fun a : dom => a.val.1)
    (measurable_fst.comp measurable_subtype_coe) (fun a => a.property.1.1) _
    (fun N T β hβ hinj hrange => ?_)
  have hadm (x : T) := x.val.property.1
  have hr (i : Fin N) (x : T) : 0 < (β i x).radius := by
    obtain ⟨H, hH, hIH⟩ := (hadm x).2.1
    exact (hH.1.1 _ (hIH (hrange x ▸ mem_range_self i))).1
  let I : T → Finset (Label d) := fun x => Finset.univ.image (fun i => β i x)
  have hI (x : T) : (↑(I x) : Set (Label d)) = range fun i => β i x := by
    simp only [I, Finset.coe_image, Finset.coe_univ, image_univ]
  let w : T → Vec d → ℝ := fun x y => x.val.val.2 y ()
  have hw : Measurable (fun x : T => x.val.val.2) :=
    (measurable_snd.comp measurable_subtype_coe).comp measurable_subtype_coe
  have hint (x : T) : IntegrableOn (w x) Ω := by
    obtain ⟨u, hu⟩ := x.val.property.2
    have hm : MemLp (w x) 2 (volume.restrict Ω) := by
      change MemLp (fun y => x.val.val.2 y ()) 2 (volume.restrict Ω)
      rw [← hu]
      exact u.memL2
    exact hm.integrable (by norm_num)
  obtain ⟨G, hG, hGw⟩ := exists_fill_borel_representative w hΩm
    (fun E => measurable_fields_read (w := fun x : T => x.val.val.2) hw E ()) hint
  have hcomp := measurable_interior_composition hβ hinj hr I hI hG (n + 1)
  refine measurable_setIntegral_of_representative
    (G := (Prod.snd ⁻¹' Ω).indicator _) (hcomp.indicator (measurable_snd hΩm)) (fun x => ?_) E.val
  have hxI : (↑(I x) : Set (Label d)) = x.val.val.1 := (hI x).trans (hrange x)
  have hn : ∀ γ ∈ I x, γ.generation ≤ n := by
    intro γ hγ
    obtain ⟨H, hH, hIH⟩ := (hadm x).2.1
    exact (hH.1.1 γ (hIH (hxI ▸ Finset.mem_coe.mpr hγ))).2.2
  have hballs : fillBalls (↑(I x)) 9 ⊆ Ω := by
    rw [hxI]
    exact subset_closure.trans (hadm x).2.2.2
  have hcongr := fillScalarThrough_ae_congr_on (U := Ω) (I x)
    (hierarchyFillCutoff (↑(I x)) 7 7.8 8 9)
    (fun γ => integralAverage (eAnnulus γ.center (7 * (cRad d * γ.radius))
      (9 * (cRad d * γ.radius))))
    (fun γ hγ u v huv => integralAverage_congr_of_subset
      ((fill_annulus_subset_nine (Finset.mem_coe.mpr hγ)
        (by
          obtain ⟨H, hH, hIH⟩ := (hadm x).2.1
          exact (hH.1.1 γ (hIH (hxI ▸ Finset.mem_coe.mpr hγ))).1) le_rfl).trans hballs) huv)
    (w := w x) (w' := fun y => G (x, y)) (by
      filter_upwards [ae_restrict_of_ae (hGw x), ae_restrict_mem hΩm] with y hy hyΩ
      rw [hy, indicator_of_mem hyΩ]) (n + 1)
  have heq : fillPhi x.val.val.1 Ω (w x) =
      hierarchyScalarFill (I x) 7 7.8 8 9 n (w x) := by
    rw [← hxI]
    exact fillPhi_eq_stage (I x) Ω hn (w x)
  filter_upwards [(ae_restrict_iff' hΩm).mp hcongr] with y hy
  change Ω.indicator (fillPhi x.val.val.1 Ω (w x)) y = _
  by_cases hyΩ : y ∈ Ω
  · rw [indicator_of_mem hyΩ, indicator_of_mem (show (x, y) ∈ Prod.snd ⁻¹' Ω from hyΩ), heq]
    exact hy hyΩ
  · rw [indicator_of_notMem hyΩ, indicator_of_notMem (show (x, y) ∉ Prod.snd ⁻¹' Ω from hyΩ)]

/-- The component scalar fill is Borel in the labels and the input, on every domain contained in
the admissible data with a fixed open window `U`. -/
theorem fillPhiD_borel (p : ConstructionParams d) (n : ℕ) {U : Set (Vec d)} (hU : IsOpen U)
    (dom : Set (Set (Label d) × (Vec d → Unit → ℝ)))
    (hdom : ∀ a ∈ dom, FillHypII p n a.1 (U ∩ fillBalls a.1 3.6) ∧
      FillDomPhi (U ∩ fillBalls a.1 3.6) (fun x => a.2 x ())) :
    IsBorelIn (ι := Unit) (MeasurableSpace.prod ballsSigma (fieldsSigma Unit)) dom
      (fun a x _ => (U ∩ fillBalls a.1 3.6).indicator
        (fillPhiD a.1 (U ∩ fillBalls a.1 3.6) (fun y => a.2 y ())) x) := by
  classical
  let : MeasurableSpace (Set (Label d)) := ballsSigma
  let : MeasurableSpace (Vec d → Unit → ℝ) := fieldsSigma Unit
  unfold IsBorelIn
  refine measurable_pi_iff.mpr fun E => measurable_pi_iff.mpr fun _ => ?_
  change Measurable fun a : dom => ∫ x in E.val, (U ∩ fillBalls a.val.1 3.6).indicator
    (fillPhiD a.val.1 (U ∩ fillBalls a.val.1 3.6) (fun y => a.val.2 y ())) x
  have hfinI (a : dom) : a.val.1.Finite := by
    obtain ⟨H, _, _, hfin, _⟩ := (hdom a.val a.property).1
    exact hfin
  refine fill_measurable_by_enumeration (fun a : dom => a.val.1)
    (measurable_fst.comp measurable_subtype_coe) hfinI _
    (fun N T β hβ hinj hrange => ?_)
  have hadm (x : T) := (hdom x.val.val x.val.property).1
  have hr (i : Fin N) (x : T) : 0 < (β i x).radius := by
    obtain ⟨H, hH, hIH, _⟩ := hadm x
    exact (hH.1.1 _ (hIH (hrange x ▸ mem_range_self i))).1
  let I : T → Finset (Label d) := fun x => Finset.univ.image (fun i => β i x)
  have hI (x : T) : (↑(I x) : Set (Label d)) = range fun i => β i x := by
    simp only [I, Finset.coe_image, Finset.coe_univ, image_univ]
  have hxI (x : T) : (↑(I x) : Set (Label d)) = x.val.val.1 := (hI x).trans (hrange x)
  let D : T → Set (Vec d) := fun x => U ∩ fillBalls x.val.val.1 3.6
  have hDeq (x : T) : D x = U ∩ ⋃ i, eBall (β i x).center
      (3.6 * (cRad d * (β i x).radius)) := by
    simp only [D, ← hrange x, fillBalls_range]
  have hDo (x : T) : IsOpen (D x) := hU.inter (isOpen_fillBalls _ _)
  have hDfin (x : T) : volume (D x) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    rw [← hxI x, fillBalls]
    refine (measure_biUnion_lt_top (I x).finite_toSet fun γ hγ => ?_).ne
    obtain ⟨H, hH, hIH, _⟩ := hadm x
    exact (Foundations.HarnackCore.volume_eBall_ne_top _ (mul_pos (by norm_num)
      (mul_pos (fill_cRad_pos d) (hH.1.1 γ (hIH (hxI x ▸ hγ))).1))).lt_top
  have hDm : MeasurableSet {q : T × Vec d | q.2 ∈ D q.1} := by
    have he : {q : T × Vec d | q.2 ∈ D q.1} = Prod.snd ⁻¹' U ∩
        {q : T × Vec d | q.2 ∈ fillBalls (range fun i => β i q.1) 3.6} := by
      ext q
      simp only [D, mem_ofPred_eq, mem_inter_iff, mem_preimage, hrange]
    rw [he]
    exact (measurable_snd hU.measurableSet).inter (measurableSet_mem_fillBalls hβ 3.6)
  have hWindow (Q : Set (Vec d)) (hQ : IsCompact Q) : MeasurableSet {x : T | Q ⊆ D x} := by
    have he : {x : T | Q ⊆ D x} = {_x : T | Q ⊆ U} ∩
        {x : T | Q ⊆ ⋃ i, eBall (β i x).center (3.6 * (cRad d * (β i x).radius))} := by
      ext x
      simp only [mem_ofPred_eq, hDeq, subset_inter_iff, mem_inter_iff]
    rw [he]
    exact (MeasurableSet.const _).inter (measurableSet_compact_subset_iUnion_eBall _ _
      (measurable_fill_center hβ) (fun i => measurable_fill_radius hβ i 3.6) hQ)
  have hcut (i : Fin N) : MeasurableSet {x : T | closedEBall (β i x).center
      (3.50 * (cRad d * (β i x).radius)) ⊆ D x} := by
    have hpos (x : T) : 0 < 3.50 * (cRad d * (β i x).radius) :=
      mul_pos (by norm_num) (mul_pos (fill_cRad_pos d) (hr i x))
    have he : {x : T | closedEBall (β i x).center (3.50 * (cRad d * (β i x).radius)) ⊆ D x} =
        {x : T | closedEBall (β i x).center (3.50 * (cRad d * (β i x).radius)) ⊆ U} := by
      ext x
      refine ⟨fun h => h.trans inter_subset_left, fun h => subset_inter h ?_⟩
      intro y hy
      refine mem_iUnion₂.mpr ⟨β i x, hrange x ▸ mem_range_self i, ?_⟩
      exact lt_of_le_of_lt hy (mul_lt_mul_of_pos_right (by norm_num)
        (mul_pos (fill_cRad_pos d) (hr i x)))
    rw [he]
    exact measurableSet_fill_closedEBall_subset _ _ (measurable_fill_center hβ i)
      (measurable_fill_radius hβ i 3.50) hpos hU
  let w : T → Vec d → ℝ := fun x y => x.val.val.2 y ()
  have hw : Measurable (fun x : T => x.val.val.2) :=
    (measurable_snd.comp measurable_subtype_coe).comp measurable_subtype_coe
  have hL2 (x : T) : MemLp (w x) 2 (volume.restrict (D x)) := by
    obtain ⟨u, hu⟩ := (hdom x.val.val x.val.property).2
    change MemLp (fun y => x.val.val.2 y ()) 2 (volume.restrict (D x))
    rw [← hu]
    exact u.memL2
  have hint (x : T) : IntegrableOn (w x) (D x) := by
    have : IsFiniteMeasure (volume.restrict (D x)) := isFiniteMeasure_restrict.mpr (hDfin x)
    exact (hL2 x).integrable (by norm_num)
  have hLp (x : T) : MemLp ((D x).indicator (w x)) 2 volume :=
    (memLp_indicator_iff_restrict (hDo x).measurableSet).mpr (hL2 x)
  have hclass := measurable_clearing_source_of_open D hDo hWindow w
    (fun E => measurable_fields_read (w := fun x : T => x.val.val.2) hw E ()) hint hLp
  obtain ⟨G, hG, hGw⟩ := exists_clearing_borel_L2_representative
    (volume : Measure (Vec d)) hclass
  have hGae (x : T) : (D x).indicator (w x) =ᵐ[volume] fun y => G (x, y) :=
    (hLp x).coeFn_toLp.symm.trans (hGw x).symm
  have hcomp := measurable_component_composition hβ hinj hr I hI D hcut hG (n + 1)
  refine measurable_setIntegral_of_representative
    (G := {q : T × Vec d | q.2 ∈ D q.1}.indicator _) (hcomp.indicator hDm) (fun x => ?_) E.val
  have hn : ∀ γ ∈ I x, γ.generation ≤ n := by
    intro γ hγ
    obtain ⟨H, hH, hIH, _⟩ := hadm x
    exact (hH.1.1 γ (hIH (hxI x ▸ Finset.mem_coe.mpr hγ))).2.2
  have hcongr := fillScalarThrough_ae_congr_on (U := univ) (I x)
    (hierarchyFillCutoff (↑(I x)) 3.30 3.46 3.50 3.58) (componentFillMean (D x))
    (fun γ _ u v huv => by
      unfold componentFillMean
      dsimp only
      split
      · exact integralAverage_congr_of_subset (subset_univ _) huv
      · rfl)
    (w := (D x).indicator (w x)) (w' := fun y => G (x, y))
    (by rw [Measure.restrict_univ]; exact hGae x) (n + 1)
  rw [Measure.restrict_univ] at hcongr
  have heq : fillPhiD x.val.val.1 (D x) (w x) =
      hierarchyComponentFill (I x) n (D x) (w x) := by
    rw [← hxI x]
    exact fillPhiD_eq_stage (I x) (D x) hn (w x)
  filter_upwards [hcongr] with y hy
  change (D x).indicator (fillPhiD x.val.val.1 (D x) (w x)) y = _
  by_cases hyD : y ∈ D x
  · rw [indicator_of_mem hyD,
      indicator_of_mem (show (x, y) ∈ {q : T × Vec d | q.2 ∈ D q.1} from hyD), heq]
    exact hy
  · rw [indicator_of_notMem hyD,
      indicator_of_notMem (show (x, y) ∉ {q : T × Vec d | q.2 ∈ D q.1} from hyD)]

end IsotropicDrift.Construction

end
