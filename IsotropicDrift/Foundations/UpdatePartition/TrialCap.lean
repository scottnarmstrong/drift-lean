/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import PDEFoundation.Sobolev.W1p.Local
import IsotropicDrift.Foundations.PoincareForms.Morrey
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuous trials and the cap test

The cap in Section 11 tests an essential supremum and two
volume-normalized norms. The representative used in the pointwise estimate
of Section 11 is continuous on the trial ball by the local
Sobolev regularity discussed in Section 11 and Section 6.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isOpen_trialBall (z : PDE.Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- A trial in the local Sobolev class of Section 11
has a continuous representative on its trial ball. -/
theorem trial_exists_continuousOn (hd : 3 ≤ d) (p : ConstructionParams d)
    (dat : UpdateData d) (n ν : ℕ) (z : Fin d → ℤ)
    (h : PDE.W1pLoc (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
      (2 * d : ℕ) (dat.phi ν z)) :
    ∃ v : PDE.Vec d → ℝ,
      v =ᵐ[volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))] dat.phi ν z ∧
      ContinuousOn v (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hp : (d : ℝ) < 2 * d := by linarith only [hd']
  apply Foundations.PoincareForms.exists_continuousOn_of_w1pLoc (by omega) hp
    (isOpen_trialBall _ _)
  simpa only [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ENNReal.ofReal_natCast] using h

private theorem abs_le_of_essential_cap {B : Set (PDE.Vec d)}
    {u : PDE.Vec d → ℝ} {A : ℝ} (hB : IsOpen B) (hu : ContinuousOn u B) (hA : 0 ≤ A)
    (hcap : eLpNorm u ⊤ (volume.restrict B) ≤ ENNReal.ofReal A) :
    ∀ x ∈ B, |u x| ≤ A := by
  rw [eLpNorm_exponent_top (hu.aestronglyMeasurable hB.measurableSet)] at hcap
  have hae : ∀ᵐ y ∂volume.restrict B, |u y| ≤ A := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict B)] with y hy
    rw [← Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp ((ofReal_norm (u y)).le.trans (hy.trans hcap))
  have he : (fun y => max (|u y|) A) =ᵐ[volume.restrict B] fun _ => A :=
    hae.mono fun _ hy => max_eq_right hy
  have heq := Measure.eqOn_open_of_ae_eq he hB (hu.abs.sup' continuousOn_const) continuousOn_const
  intro x hx
  exact (le_max_left (|u x|) A).trans_eq (heq hx)

private theorem capThreshold_pos (p : ConstructionParams d) (n : ℕ) :
    0 < capThreshold p n := by
  have hr (k : ℕ) : 0 < p.S.r k := by
    unfold ScaleParameters.r
    positivity
  have hL : 0 < p.S.bigL n := div_pos (hr _) (hr _)
  have he : 0 < p.S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
  unfold capThreshold
  exact mul_pos (mul_pos (mul_pos p.E.cCap_pos (Real.rpow_pos_of_pos hL _)) he)
    (Real.rpow_pos_of_pos hL _)

/-- The capped value and the capped exterior current in
Section 11, with the pointwise reading used in the paper. -/
theorem trial_cap_bounds (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ)
    (hcont : ContinuousOn (dat.phi ν z)
      (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))) :
    let S := substepScale p n (ν + 1)
    (∀ x ∈ eBall (latticePoint z) (2 * S),
      |trialPhi p dat n σ Pm st ω ν z x| ≤ capThreshold p n) ∧
    ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
      (vecIndicator (Vext p st.labels) (trialQ p dat n σ Pm st ω ν z)) ≤
        ENNReal.ofReal (capThreshold p n) := by
  classical
  dsimp only
  have hA := (capThreshold_pos p n).le
  have hS : 0 < substepScale p n (ν + 1) := by
    unfold substepScale ScaleParameters.r
    positivity
  have hsub : eBall (latticePoint z) (2 * substepScale p n (ν + 1)) ⊆
      eBall (latticePoint z) (6 * substepScale p n (ν + 1)) := by
    intro x hx
    have hlt : PDE.vecEuclideanNorm (x - latticePoint z) <
        2 * substepScale p n (ν + 1) := hx
    exact hlt.trans (by linarith only [hS])
  unfold trialPhi trialQ capTheta
  split
  · rename_i h
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [one_mul]
      apply abs_le_of_essential_cap (isOpen_trialBall _ _) (hcont.mono hsub) hA _ x hx
      exact (le_self_add.trans le_self_add).trans h
    · simp only [one_smul]
      exact (le_add_self.trans le_self_add).trans h
  · refine ⟨fun x _ => ?_, ?_⟩
    · simpa only [zero_mul, abs_zero] using hA
    · have hzero : PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0 :=
        PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl
      have hi : vecIndicator (Vext p st.labels) (0 : PDE.Vec d → PDE.Vec d) = 0 := by
        ext x i
        by_cases hx : x ∈ Vext p st.labels <;> simp only [vecIndicator, hx, ite_true, ite_false,
          Pi.zero_apply]
      simp only [zero_smul, ← Pi.zero_def, hi, vecAvgLpNorm, avgLpNorm, Pi.zero_apply, hzero,
        eLpNorm_zero, mul_zero, zero_le]

end IsotropicDrift.Construction
