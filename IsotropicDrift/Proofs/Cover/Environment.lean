/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.FieldSigma
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import IsotropicDrift.Foundations.DriftLimit.LDrift
import IsotropicDrift.Foundations.Gamma.Moments
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# The environment in the realization space

The environment lies in the space `Ω` of `d.local` almost surely (Section 15), and the
events and functions of the realization which are measurable for the restriction σ-algebras of the
realization space agree there with functions of the environment which are measurable for
`F_m(U)` (Section 6).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}

private theorem finite_of_gamma {X : Ω → ℝ≥0∞} (hX : Measurable X) {A : ℝ}
    (hA : 0 ≤ A) (htail : IsBigOGammaOne P X A) : ∀ᵐ ω ∂P, X ω < ⊤ := by
  have h := Foundations.lintegral_rpow_le_of_tail hX.aemeasurable hA htail (p := 1) le_rfl
  have hi : (∫⁻ ω, X ω ∂P) ≠ ⊤ := by
    simpa only [inv_one, ENNReal.rpow_one] using (h.trans_lt ENNReal.ofReal_lt_top).ne
  exact ae_lt_top hX hi

private theorem cube_cover {m : ℕ} (x : PDE.Vec d) :
    ∃ z : Fin d → ℤ, x ∈ cube (latticePoint z) ((3 : ℝ) ^ (m + 2)) := by
  have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ (m + 2) := by
    calc
      (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 m)
  refine ⟨fun i => round (x i), fun i _ => ?_⟩
  have h := abs_le.mp (abs_sub_round (x i))
  constructor
  · change ((round (x i) : ℤ) : ℝ) - (3 : ℝ) ^ (m + 2) / 2 < x i
    linarith only [h.1, h9]
  · change x i < ((round (x i) : ℤ) : ℝ) + (3 : ℝ) ^ (m + 2) / 2
    linarith only [h.2, h9]

private theorem ae_memLp_truncations (hd : 3 ≤ d) {α η : ℝ} (hα : 1 < α) (hη : 0 < η)
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P 1 η α a bs) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ) (z : Fin d → ℤ), ∀ i : Fin d,
      MemLp (fun x => bs m ω x i) (2 * d : ℕ)
        (volume.restrict (cube (latticePoint z) ((3 : ℝ) ^ (m + 2)))) := by
  obtain ⟨C, hC, h_drift⟩ := DriftLimit.l_drift d hd
  have hdim : 0 < d := by omega
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun z => ?_
  have hm := (h_drift α hα 1 η one_pos hη Ω P a bs henv hscale m m le_rfl z).1
  have ha : ∀ᵐ ω ∂P, DriftLimit.driftCubeNorm z (m + 2) (bs m ω) < ⊤ :=
    finite_of_gamma (DriftLimit.measurable_driftCubeNorm hdim (henv.2 m) z (m + 2))
      (by positivity) hm
  filter_upwards [ha] with ω hω
  intro i
  let μ := volume.restrict (cube (latticePoint z) ((3 : ℝ) ^ (m + 2)))
  have hb : AEStronglyMeasurable (bs m ω) μ :=
    ((henv.2 m).comp measurable_prodMk_left).aestronglyMeasurable
  have hvec : MemLp (bs m ω) (2 * d : ℕ) μ := by
    refine (DriftLimit.eLpNorm_vec_le hb).trans_lt ?_
    rw [DriftLimit.restrict_eLpNorm_cube_eq hdim (latticePoint z) (by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω
  refine hvec.of_le ((continuous_apply i).comp_aestronglyMeasurable hb) ?_
  exact Filter.Eventually.of_forall fun x => norm_le_pi_norm (bs m ω x) i

/-- Under (A2) and (A3) the environment lies in the realization space almost surely
(Section 6, Section 15). -/
theorem ae_inRealizationSpace (hd : 3 ≤ d) {α η Lam : ℝ} (hα : 1 < α) (hη : 0 < η)
    (henv : IsRandomEnvironment a bs) (hell : Ellipticity P 1 Lam a)
    (hscale : ScaleDecomposition P 1 η α a bs) :
    ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω) := by
  filter_upwards [hell, ae_memLp_truncations hd hα hη henv hscale] with ω he hbs
  have hA : AEStronglyMeasurable (a ω) volume := by
    have hm : Measurable fun x : PDE.Vec d => fun i j : Fin d => a ω x i j :=
      Measurable.of_eval fun i => Measurable.of_eval fun j =>
        ((henv.1.eval_matrix (i := i) (j := j)).comp measurable_prodMk_left)
    have ho : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → PDE.Mat d) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact ho.comp_aestronglyMeasurable hm.aestronglyMeasurable
  refine ⟨hA, he.mono (fun x hx ξ => ?_), fun m K hK i => ?_⟩
  · change PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a ω x) ξ) ∧
      Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a ω x)⁻¹ ξ)
    exact ⟨by simpa only [one_mul] using (hx ξ).1, (hx ξ).2⟩
  have hcover : K ⊆ ⋃ z : Fin d → ℤ, cube (latticePoint z) ((3 : ℝ) ^ (m + 2)) :=
    fun x _ => mem_iUnion.mpr (cube_cover x)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _
    (fun z => Foundations.PoincareForms.isOpen_cube (latticePoint z) _) hcover
  have hmeas : AEStronglyMeasurable (fun x => bs m ω x i) volume :=
    ((measurable_pi_apply i).comp ((henv.2 m).comp measurable_prodMk_left)).aestronglyMeasurable
  have hp : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show 2 * d ≠ 0 by omega)
  have hpt : ((2 * d : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hunion : IntegrableOn
      (fun x => ‖bs m ω x i‖ ^ ((2 * d : ℕ) : ℝ≥0∞).toReal)
      (⋃ z ∈ t, cube (latticePoint z) ((3 : ℝ) ^ (m + 2))) := by
    apply integrableOn_finset_iUnion.mpr
    intro z _
    exact (hbs m z i).integrable_norm_rpow hp hpt
  have hbig : MemLp (fun x => bs m ω x i) (2 * d : ℕ)
      (volume.restrict (⋃ z ∈ t, cube (latticePoint z) ((3 : ℝ) ^ (m + 2)))) :=
    (integrable_norm_rpow_iff hmeas.restrict hp hpt).mp hunion
  exact hbig.mono_measure (Measure.restrict_mono_set _ ht)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- An event of the realization space which is measurable for the trace of `F_m(U)` agrees there
with an event of the environment in `F_m(U)` (Section 6). -/
theorem exists_fieldSet {Lam : ℝ} {m : ℕ} {U : Set (PDE.Vec d)} {E : Set (RealSpace d Lam)}
    (hE : MeasurableSet[realSigmaOn Lam m U] E) :
    ∃ S : Set Ω, MeasurableSet[fieldSigma a bs m U] S ∧
      ∀ (ω : Ω) (h : InRealizationSpace Lam (realize a bs ω)),
        ω ∈ S ↔ (⟨realize a bs ω, h⟩ : RealSpace d Lam) ∈ E := by
  obtain ⟨T, hT, hTE⟩ := MeasurableSpace.measurableSet_comap.mp hE
  refine ⟨realize a bs ⁻¹' T, ?_, fun ω h => ?_⟩
  · have hcomap : fieldSigma a bs m U = (realSigma m U).comap (realize a bs) := by
      unfold fieldSigma realSigma
      rw [MeasurableSpace.comap_comp]
      rfl
    rw [hcomap]
    exact MeasurableSpace.measurableSet_comap.mpr ⟨T, hT, rfl⟩
  · rw [← hTE]
    rfl

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- A real function on the realization space which is measurable for the trace of `F_m(U)` agrees
there with a function of the environment which is measurable for `F_m(U)` (Section 6). -/
theorem exists_fieldFun {Lam : ℝ} {m : ℕ} {U : Set (PDE.Vec d)} {f : RealSpace d Lam → ℝ}
    (hf : Measurable[realSigmaOn Lam m U] f) :
    ∃ g : Ω → ℝ, Measurable[fieldSigma a bs m U] g ∧
      ∀ (ω : Ω) (h : InRealizationSpace Lam (realize a bs ω)),
        g ω = f ⟨realize a bs ω, h⟩ := by
  let R : Realization d → (BoundedBorel U → PDE.Mat d × (Fin (m + 1) → PDE.Vec d)) :=
    fun ω E => ((restrictField U ω.a ω.b E).1, fun k => (restrictField U ω.a ω.b E).2 k)
  have hσ : realSigmaOn (d := d) Lam m U =
      MeasurableSpace.comap (R ∘ (Subtype.val : RealSpace d Lam → Realization d))
        inferInstance := by
    unfold realSigmaOn realSigma
    rw [MeasurableSpace.comap_comp]
  rw [hσ] at hf
  obtain ⟨G, hG, hfG⟩ := hf.exists_eq_measurable_comp
  refine ⟨fun ω => G (R (realize a bs ω)), ?_, fun ω h => ?_⟩
  · have hfield : fieldSigma a bs m U =
        MeasurableSpace.comap (fun ω => R (realize a bs ω)) inferInstance := rfl
    rw [hfield]
    exact hG.comp (comap_measurable _)
  · exact (congrFun hfG ⟨realize a bs ω, h⟩).symm

end IsotropicDrift.Cover

end
