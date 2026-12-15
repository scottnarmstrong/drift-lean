/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import IsotropicDrift.Proofs.Hierarchy.Volume

/-!
# The cap on the trial values and on the means `c_{zi}` (Section 11)

The cap test makes `|φ_z| ≤ C_cap M` almost everywhere on `B_{2S}(z)`; this is the
almost-everywhere reading of `trial_cap_bounds` (no continuous representative is needed), and the
means of `φ_z` over any subset of `B_{2S}(z)` satisfy the same bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem capThreshold_nonneg (p : ConstructionParams d) (n : ℕ) : 0 ≤ capThreshold p n := by
  have hr (k : ℕ) : 0 < p.S.r k := by
    unfold ScaleParameters.r
    positivity
  have hL : 0 < p.S.bigL n := div_pos (hr _) (hr _)
  have he : 0 < p.S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
  unfold capThreshold
  exact (mul_pos (mul_pos (mul_pos p.E.cCap_pos (Real.rpow_pos_of_pos hL _)) he)
    (Real.rpow_pos_of_pos hL _)).le

/-- The cap, almost everywhere on `B_{2S}(z)` (Section 11). -/
theorem trialPhi_ae_le (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) :
    ∀ᵐ x ∂volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1))),
      |trialPhi p dat n σ Pm st ω ν z x| ≤ capThreshold p n := by
  have hA := capThreshold_nonneg p n
  unfold trialPhi capTheta
  split
  · rename_i h
    have hcap : eLpNorm (dat.phi ν z) ⊤
        (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1)))) ≤
        ENNReal.ofReal (capThreshold p n) := (le_self_add.trans le_self_add).trans h
    have hm : AEStronglyMeasurable (dat.phi ν z)
        (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1)))) := by
      by_contra hm
      have : eLpNorm (dat.phi ν z) ⊤
          (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1)))) = ⊤ := by
        simp [eLpNorm, hm]
      rw [this] at hcap
      exact absurd hcap (by simp)
    filter_upwards [ae_le_eLpNormEssSup (f := dat.phi ν z)
      (μ := volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1))))] with x hx
    rw [one_mul, ← Real.norm_eq_abs]
    rw [eLpNorm_exponent_top hm] at hcap
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp ((ofReal_norm (dat.phi ν z x)).le.trans
      (hx.trans hcap))
  · exact Filter.Eventually.of_forall fun x => by simpa only [zero_mul, abs_zero] using hA

/-- The mean of the capped trial over a subset of `B_{2S}(z)` obeys the cap (Section 11). -/
theorem meanPhiAnn_abs_le (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ)
    (i : Label d)
    (hsub : clearA i.center i.radius ∩ Vext p st.labels ⊆
      eBall (latticePoint z) (2 * substepScale p n (ν + 1))) :
    |meanPhiAnn p dat n σ Pm st ω ν z i| ≤ capThreshold p n := by
  have hA := capThreshold_nonneg p n
  set s := clearA i.center i.radius ∩ Vext p st.labels with hs
  have hae : ∀ᵐ x ∂volume.restrict s, ‖trialPhi p dat n σ Pm st ω ν z x‖ ≤ capThreshold p n := by
    have h := ae_restrict_of_ae_restrict_of_subset hsub (trialPhi_ae_le p dat n σ Pm st ω ν z)
    exact h.mono fun x hx => by rwa [Real.norm_eq_abs]
  have hfin : volume s < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [lt_top_iff_ne_top]
    by_cases hr : 0 < 2 * substepScale p n (ν + 1)
    · exact volume_eBall_ne_top _ _
    · have : eBall (latticePoint z) (2 * substepScale p n (ν + 1)) = ∅ := by
        ext y
        simp only [eBall, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (not_lt.mp hr).trans (PDE.vecEuclideanNorm_nonneg _)
      rw [this]
      simp
  have hint := norm_setIntegral_le_of_norm_le_const_ae hfin hae
  unfold meanPhiAnn
  rw [setAverage_eq, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg measureReal_nonneg]
  rw [Real.norm_eq_abs] at hint
  rcases (measureReal_nonneg (μ := volume) (s := s)).eq_or_lt with h0 | hpos
  · rw [← h0]
    simpa using hA
  · rw [inv_mul_le_iff₀ hpos]
    linarith only [hint]

end IsotropicDrift.Construction

end
