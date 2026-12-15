/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
import IsotropicDrift.Foundations.DriftLimit.LDrift
import IsotropicDrift.Foundations.Gamma.Moments
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import Mathlib.Algebra.Order.Round

/-! # Realization-space events on the sampling space -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {Lam η α : ℝ}

private theorem cube_cover (m : ℕ) :
    (⋃ z : Fin d → ℤ, cube (latticePoint z) ((3 : ℝ) ^ (m + 2))) = univ := by
  apply eq_univ_of_forall
  intro x
  refine mem_iUnion.mpr ⟨fun i => round (x i), ?_⟩
  have hp : (9 : ℝ) ≤ 3 ^ (m + 2) := by
    exact (by norm_num : (9 : ℝ) = 3 ^ (2 : ℕ)).le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  intro i _
  have hx := abs_le.mp (abs_sub_round (x i))
  change (round (x i) : ℝ) - 3 ^ (m + 2) / 2 < x i ∧
    x i < (round (x i) : ℝ) + 3 ^ (m + 2) / 2
  constructor <;> linarith only [hx.1, hx.2, hp]

/-- Under (A1)–(A3), samples belong to the realization space almost surely. -/
theorem ae_realize_mem [IsProbabilityMeasure P] (hd : 3 ≤ d) (hα : 1 < α) (hη : 0 < η)
    (henv : IsRandomEnvironment a bs) (hell : Ellipticity P 1 Lam a)
    (hscale : ScaleDecomposition P 1 η α a bs) :
    ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω) := by
  obtain ⟨C, hC, hDrift⟩ := DriftLimit.l_drift d hd
  have hFin : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ z : Fin d → ℤ,
      DriftLimit.driftCubeNorm z (m + 2) (bs m ω) < ⊤ := by
    refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun z => ?_
    have ht := (hDrift α hα 1 η one_pos hη Ω P a bs henv hscale m m le_rfl z).1
    have hm := DriftLimit.measurable_driftCubeNorm (by omega : 0 < d) (henv.2 m) z (m + 2)
    have hi := Foundations.lintegral_rpow_le_of_tail hm.aemeasurable
      (by positivity : 0 ≤ C * (η * 1)) ht (p := 1) le_rfl
    apply ae_lt_top hm
    simpa only [inv_one, ENNReal.rpow_one] using (hi.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hell, hFin] with ω hω hfin
  have hA : AEStronglyMeasurable (a ω) volume := by
    have hm : Measurable fun x : PDE.Vec d => fun i j : Fin d => a ω x i j :=
      Measurable.of_eval fun i => Measurable.of_eval fun j =>
        ((henv.1.eval_matrix (i := i) (j := j)).comp measurable_prodMk_left)
    have ho : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → PDE.Mat d) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact ho.comp_aestronglyMeasurable hm.aestronglyMeasurable
  refine ⟨hA, hω.mono (fun _ hx ξ => by simpa only [realize, one_mul] using hx ξ),
    fun m K hK i => ?_⟩
  let U := fun z : Fin d → ℤ => cube (latticePoint z) ((3 : ℝ) ^ (m + 2))
  have hU (z : Fin d → ℤ) : MemLp (fun x => bs m ω x i) (2 * d : ℕ) (volume.restrict (U z)) := by
    have hb : AEStronglyMeasurable (bs m ω) (volume.restrict (U z)) :=
      ((henv.2 m).comp measurable_prodMk_left).aestronglyMeasurable
    have hvec : MemLp (bs m ω) (2 * d : ℕ) (volume.restrict (U z)) := by
      refine (DriftLimit.eLpNorm_vec_le hb).trans_lt ?_
      rw [DriftLimit.restrict_eLpNorm_cube_eq (by omega : 0 < d) _ (by positivity)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin m z)
    exact hvec.of_le ((continuous_apply i).comp_aestronglyMeasurable hb)
      (Eventually.of_forall fun x => norm_le_pi_norm (bs m ω x) i)
  have hc : K ⊆ ⋃ z, U z := by rw [cube_cover]; exact subset_univ _
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U
    (fun z => Foundations.PoincareForms.isOpen_cube _ _) hc
  have hUnion (t : Finset (Fin d → ℤ)) :
      MemLp (fun x => bs m ω x i) (2 * d : ℕ) (volume.restrict (⋃ z ∈ t, U z)) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert z t hz ht =>
        rw [Finset.set_biUnion_insert]
        have hμ := hU z
        have hSum : MemLp (fun x => bs m ω x i) (2 * d : ℕ)
            (volume.restrict (U z) + volume.restrict (⋃ y ∈ t, U y)) := by
          rw [memLp_iff]
          have hp : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast (show 2 * d ≠ 0 by omega)
          have htop : ((2 * d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp htop (hμ.aestronglyMeasurable.add_measure ht.aestronglyMeasurable),
            lintegral_add_measure]
          exact ENNReal.add_lt_top.mpr
            ⟨(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp htop hμ.aestronglyMeasurable).mp hμ,
              (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp htop ht.aestronglyMeasurable).mp ht⟩
        exact hSum.mono_measure (Measure.restrict_union_le _ _)
  exact (hUnion s).mono_measure (Measure.restrict_mono_set _ hs)

/-- A local event on the realization subtype has a version on the sampling space that is
measurable for the same level and window. -/
theorem exists_fieldSigma_event (m : ℕ) (U : Set (PDE.Vec d))
    (hX : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    {E : Set (Realization d)}
    (hE : MeasurableSet[realSigmaOn Lam m U] (Subtype.val ⁻¹' E)) :
    ∃ B : Set Ω, MeasurableSet[fieldSigma a bs m U] B ∧
      (realize a bs ⁻¹' E) =ᵐ[P] B := by
  obtain ⟨E', hm, he⟩ := MeasurableSpace.measurableSet_comap.mp hE
  refine ⟨realize a bs ⁻¹' E', ?_, ?_⟩
  · have h : Measurable[fieldSigma a bs m U, realSigma m U] (realize a bs) :=
      by
        intro S hS
        obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
        exact MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩
    exact h hm
  · filter_upwards [hX] with ω hω
    exact congrArg (fun S : Set (RealSpace d Lam) =>
      (⟨realize a bs ω, hω⟩ : RealSpace d Lam) ∈ S) he.symm

end IsotropicDrift.Construction
