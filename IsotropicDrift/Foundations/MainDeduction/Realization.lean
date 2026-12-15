/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
import IsotropicDrift.Foundations.DriftLimit.LDrift
import IsotropicDrift.Foundations.Gamma.Moments
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! The limiting drift is locally in L^(2d), as used in Section 5.
This follows from the scale decomposition and local convergence
(Section 1 and Section 6). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.MainDeduction

open PDE DriftLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Lam η α : ℝ} {a : Ω → Vec d → Mat d}
variable {bs : ℕ → Ω → Vec d → Vec d} {b : Ω → Vec d → Vec d}

private theorem finite_gamma {X : Ω → ℝ≥0∞} (hX : Measurable X) {A : ℝ}
    (hA : 0 ≤ A) (htail : IsBigOGammaOne P X A) : ∀ᵐ ω ∂P, X ω < ⊤ := by
  have h := Foundations.lintegral_rpow_le_of_tail hX.aemeasurable hA htail (p := 1) le_rfl
  have hi : (∫⁻ ω, X ω ∂P) ≠ ⊤ := by
    simpa only [inv_one, ENNReal.rpow_one] using (h.trans_lt ENNReal.ofReal_lt_top).ne
  exact ae_lt_top hX hi

private theorem ae_truncated_memLp (hd : 3 ≤ d) (hα : 1 < α) (hη : 0 < η)
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P 1 η α a bs) :
    ∀ᵐ ω ∂P, ∀ m : ℕ,
      MemLp (bs m ω) (2 * d : ℕ) (volume.restrict (cube 0 ((3 : ℝ) ^ (m + 2)))) := by
  obtain ⟨C, hC, h_drift⟩ := l_drift d hd
  have hdim : 0 < d := by omega
  refine ae_all_iff.mpr fun m => ?_
  have hm := (h_drift α hα 1 η one_pos hη Ω P a bs henv hscale m m le_rfl 0).1
  have ha : ∀ᵐ ω ∂P, driftCubeNorm 0 (m + 2) (bs m ω) < ⊤ :=
    finite_gamma (measurable_driftCubeNorm hdim (henv.2 m) 0 (m + 2)) (by positivity) hm
  filter_upwards [ha] with ω hω
  let μ := volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ (m + 2)))
  have hb : AEStronglyMeasurable (bs m ω) μ :=
    ((henv.2 m).comp measurable_prodMk_left).aestronglyMeasurable
  refine (eLpNorm_vec_le hb).trans_lt ?_
  have hnorm : avgLpNorm (2 * d : ℕ) (cube 0 ((3 : ℝ) ^ (m + 2)))
      (fun x => vecEuclideanNorm (bs m ω x)) < ⊤ := by
    have h0 : latticePoint (0 : Fin d → ℤ) = (0 : Vec d) := by
      funext i
      simp only [latticePoint, Pi.zero_apply, Int.cast_zero]
    simpa only [driftCubeNorm, h0] using hω
  rw [restrict_eLpNorm_cube_eq hdim 0 (by positivity)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnorm

/-- The limiting drift can be used as the constant truncation sequence in the
comparison theorem. Normalized ellipticity and the scale decomposition give
this realization condition almost surely (Section 4 and
Section 15). -/
theorem ae_limiting_realization (hd : 3 ≤ d) (hα : 1 < α) (hη : 0 < η)
    (henv : IsRandomEnvironment a bs) (hell : Ellipticity P 1 Lam a)
    (hscale : ScaleDecomposition P 1 η α a bs) (hlim : IsDriftLimit P bs b) :
    ∀ᵐ ω ∂P, Construction.InRealizationSpace Lam ⟨a ω, fun _ => b ω⟩ := by
  filter_upwards [hell, hlim, ae_truncated_memLp hd hα hη henv hscale] with ω he hb hbs
  have hA : AEStronglyMeasurable (a ω) volume := by
    have hm : Measurable fun x : Vec d => fun i j : Fin d => a ω x i j :=
      Measurable.of_eval fun i => Measurable.of_eval fun j =>
        ((henv.1.eval_matrix (i := i) (j := j)).comp measurable_prodMk_left)
    have ho : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Mat d) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact ho.comp_aestronglyMeasurable hm.aestronglyMeasurable
  refine ⟨hA, he.mono (fun _ hx ξ => ⟨by simpa only [one_mul] using (hx ξ).1, (hx ξ).2⟩),
    fun _ K hK i => ?_⟩
  have hR : ∃ R : ℝ, K ⊆ cube (0 : Vec d) R := by
    obtain ⟨r, hr, hsub⟩ := hK.isBounded.subset_ball_lt 0 0
    refine ⟨2 * r, ?_⟩
    rwa [Foundations.PoincareForms.cube_eq_metric_ball 0 (by positivity), mul_div_cancel_left₀ _ two_ne_zero]
  obtain ⟨R, hR⟩ := hR
  let μ := volume.restrict (cube (0 : Vec d) R)
  have hM : ∀ᶠ m : ℕ in atTop, R ≤ (3 : ℝ) ^ (m + 2) :=
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually_ge_atTop R).mono
      fun m hm => hm.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m 2)))
  have hsmall : ∀ᶠ m in atTop, eLpNorm (fun x => vecEuclideanNorm (bs m ω x - b ω x))
      (2 * d : ℕ) μ < ⊤ := (hb.2 R).eventually (gt_mem_nhds (by simp))
  obtain ⟨m, hm, hfin⟩ := (hM.and hsmall).exists
  have hx : MemLp (bs m ω) (2 * d : ℕ) μ :=
    (hbs m).mono_measure (Measure.restrict_mono_set _ (cube_subset_cube 0 hm))
  have hy : AEStronglyMeasurable (fun x => bs m ω x - b ω x) μ :=
    hx.aestronglyMeasurable.sub (hb.1.mono_measure Measure.restrict_le_self)
  have hz : MemLp (fun x => bs m ω x - b ω x) (2 * d : ℕ) μ :=
    (eLpNorm_vec_le hy).trans_lt hfin
  have hbLp : MemLp (b ω) (2 * d : ℕ) μ := by
    have hh : bs m ω - (fun x => bs m ω x - b ω x) = b ω := by
      funext x
      exact sub_sub_cancel _ _
    exact hh ▸ hx.sub hz
  refine (hbLp.mono_measure (Measure.restrict_mono_set _ hR)).of_le ?_ ?_
  · exact (continuous_apply i).comp_aestronglyMeasurable
      (hb.1.mono_measure Measure.restrict_le_self)
  · exact Eventually.of_forall fun x => norm_le_pi_norm (b ω x) i

end IsotropicDrift.MainDeduction

end
