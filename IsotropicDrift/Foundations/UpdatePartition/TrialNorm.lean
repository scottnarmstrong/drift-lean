/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.AnnularVolume
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.TrialCap
import IsotropicDrift.Foundations.UpdatePartition.TrialCurrent
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The local normalized norm of a flattened trial

This is the single-center bound used in the full-current and divergence
terms at Section 11.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- Convert the normalized norm on a scale ball to the plain norm. -/
theorem to_normed_update_ball {p : ℝ≥0∞} {x : Vec d} {S : ℝ} (hS : 0 < S)
    (F : Vec d → Vec d) :
    vecLpNorm p (eBall x S) F = volume (eBall x S) ^ (1 / p).toReal *
      vecAvgLpNorm p (eBall x S) F := by
  rw [vecAvgLpNorm, PoincareForms.avgLpNorm_eq_mul_eLpNorm _ (volume_eBall_ne_top x S),
    ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    ENNReal.mul_inv_cancel (volume_eBall_pos x hS) (volume_eBall_ne_top x S),
    ENNReal.one_rpow, one_mul, vecLpNorm]

/-- The locally flattened trial current inherits the cap with one factor
per generation, as at Section 11. -/
theorem trial_jQ_scaled_avgLpNorm_le (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ → ℝ, (∀ a > 0, 0 ≤ C a) ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
        (ν : Fin (nSub d)) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
      let B := eBall (latticePoint z) (6 * S)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      ContinuousOn (dat.phi ν z) B →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) →
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (2 * S)) (jQ p kit dat n σ Pm st ω ν z) ∧
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (2 * S))
        (jQ p kit dat n σ Pm st ω ν z) ≤ ENNReal.ofReal (C E.cCap * (1 + (n : ℝ)) * M) := by
  obtain ⟨V, hV, hConvert⟩ := exists_clearAnnulus_lp_conversion (d := d) (by omega)
  let e : ℝ≥0∞ := (2 * d : ℕ)
  let a : ℝ := (1 / e).toReal
  let L := V * ENNReal.ofReal (5 * κ.C)
  let X := ENNReal.ofReal ((2 : ℝ) ^ d) ^ a
  let C₀ := X * (1 + L)
  have hC₀ : C₀ ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) ?_
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hV.ne ENNReal.ofReal_ne_top⟩
  let C (c : ℝ) := C₀.toReal * c
  refine ⟨C, fun _ hc => mul_nonneg ENNReal.toReal_nonneg hc.le, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (annIndex_finite hd)
    (ForHierarchyScales.and (oldRoots_clearAplus_disjoint hd)
    (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (piAnn_continuous_and_bounds hd) (update_lift_clearDomain hd)))))))
  intro K α T ⟨hscale, hfinite, hdisj, hclear, hRamp, hPi, hDomain⟩ E η Λ kit dat n σ Pm st ω ν z
  dsimp only
  intro hKit hstand hH hD hcont hq htrial
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν.val + 1)
  let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
  let q := trialQ p dat n σ Pm st ω ν z
  let Q := jQ p kit dat n σ Pm st ω ν z
  let F := vecIndicator (Vext p st.labels) q
  let U := eBall (latticePoint z) (4 * S)
  let B := eBall (latticePoint z) (2 * S)
  let I := annIndex p st S z
  let w (i : Label d) := liftZI p kit dat n σ Pm st ω ν z i
  obtain ⟨hs, _, _, hroot⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hSB : 0 < 2 * S := by positivity
  obtain ⟨hPiC, hPiRange, hPiZero⟩ := hPi n st hH p
  have hFixed := oldBalls_isFixedObstacleBalls p n st hH
  let P := ENNReal.ofReal (capThreshold p n)
  have hCap : ENNReal.ofReal S * vecAvgLpNorm e U F ≤ P :=
    (trial_cap_bounds p dat n σ Pm st ω ν z hcont).2
  have hFm : AEStronglyMeasurable F (volume.restrict U) := by
    have h := (AEMeasurable.of_eval (fun j => (hq j).aemeasurable)).aestronglyMeasurable
    have hVext : MeasurableSet (Vext p st.labels) := isClosed_closure.isOpen_compl.measurableSet
    exact h.indicator hVext
  have hIF := hfinite n st hH p S z
  have hLift (i : Label d) (hi : i ∈ I) := by
    have hdom := hDomain n st hH p dat σ Pm ω ν z i hi (hroot i hi.1).1
      (hD i hi.1).1 (hD i hi.1).2 hq htrial
    have hgrad := lamAnn_weak_gradient_le_of_ramp_support p st hi.1 (hroot i hi.1).1
      (hRamp n st hH p i hi.1) (hD i hi.1).1 (hD i hi.1).2
    exact liftZI_support_and_avgLpNorm_le κ p kit dat n σ Pm st ω ν z i hKit hstand
      hFixed (hclear E η Λ n st hH i hi.1) hdom
      ((hgrad.mono fun _ hy => hy.1).filter_mono (ae_mono Measure.restrict_le_self))
  have hQ := jQ_vecLpNorm_le_of_annular_bounds hd p kit dat n σ Pm st ω ν z L
    hIF (fun i hi => ⟨(hroot i hi.1).1, (hroot i hi.1).2.1⟩)
    (fun i hi j hj => hdisj n st hH p i hi.1 j hj.1)
    (fun i hi => (AEMeasurable.of_eval (fun j => by
      simpa only [Measure.restrict_univ] using ((hLift i hi).1 j).aemeasurable)).aestronglyMeasurable)
    (fun i hi => (hLift i hi).2.1)
    (fun i hi => hConvert i.center (hroot i hi.1).1 _ _ _ (hLift i hi).2.2)
    hFm hPiC.measurable (fun x _ hx => hPiZero x hx)
    (fun x _ => by rw [abs_of_nonneg (hPiRange x).1]; exact (hPiRange x).2)
  change vecLpNorm e B Q ≤ (1 + ((n : ℝ≥0∞) + 1) * L) * vecLpNorm e U F at hQ
  constructor
  · intro j
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top _ _).lt_top⟩
    have hBU : B ⊆ U := fun _ hx =>
      (show vecEuclideanNorm _ < 2 * S from hx).trans (by linarith only [hS])
    have hPiTop : MemLp (piAnn p st) ⊤ (volume.restrict B) :=
      memLp_top_of_bound hPiC.aestronglyMeasurable 1 (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hPiRange x).1]
        exact (hPiRange x).2)
    have hqj := (hq j).mono_measure (Measure.restrict_mono hBU le_rfl)
    let t := hIF.toFinset
    have hw : MemLp (fun x => ∑ i ∈ t, w i x j) e (volume.restrict B) := by
      refine memLp_finsetSum _ fun i hi => ?_
      apply (((hLift i (hIF.mem_toFinset.mp hi)).1 j).mono_measure
        (Measure.restrict_mono (subset_univ B) le_rfl)).mono_exponent
      change (↑(2 * d) : ℝ≥0∞) ≤ ↑(4 * d)
      exact_mod_cast (show 2 * d ≤ 4 * d by omega)
    have heq : (fun x => Q x j) =
        fun x => piAnn p st x * q x j - ∑ i ∈ t, w i x j := by
      funext x
      change (piAnn p st x • q x - (∑ᶠ i ∈ I, w i x)) j = _
      rw [finsum_mem_eq_finite_toFinset_sum _ hIF, Pi.sub_apply, Finset.sum_apply]
      rfl
    rw [heq]
    exact (hPiTop.mul (r := e) hqj).sub hw
  · let D := volume B ^ a
    have hDvol : 0 < volume B := (volume_eBall_pos _ hSB).bot_lt
    have hDtop : volume B ≠ ∞ := volume_eBall_ne_top _ _
    have hDpos : 0 < D := ENNReal.rpow_pos hDvol hDtop
    have hDfin : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hDtop
    have hVol : volume U ^ a = X * D := by
      change volume (eBall (latticePoint z) (4 * S)) ^ a = _
      rw [volume_eBall_scale (latticePoint z) (latticePoint z) hSB (by positivity),
        show 4 * S = 2 * (2 * S) by ring, mul_div_cancel_right₀ _ hSB.ne',
        ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    rw [to_normed_update_ball hSB, to_normed_update_ball (by positivity : 0 < 4 * S), hVol] at hQ
    change D * vecAvgLpNorm e B Q ≤
      (1 + ((n : ℝ≥0∞) + 1) * L) * (X * D * vecAvgLpNorm e U F) at hQ
    have hQ' : D * vecAvgLpNorm e B Q ≤
        D * (((1 + ((n : ℝ≥0∞) + 1) * L) * X) * vecAvgLpNorm e U F) :=
      hQ.trans_eq (by ac_rfl)
    have hNorm := (ENNReal.mul_le_mul_iff_right hDpos.ne' hDfin).mp hQ'
    have hFactor : 1 + ((n : ℝ≥0∞) + 1) * L ≤ ((n : ℝ≥0∞) + 1) * (1 + L) := by
      rw [mul_add, mul_one]
      exact add_le_add_left le_add_self _
    have hScaled : ENNReal.ofReal S * vecAvgLpNorm e B Q ≤ C₀ * ((n : ℝ≥0∞) + 1) * P := calc
      _ ≤ ENNReal.ofReal S * (((1 + ((n : ℝ≥0∞) + 1) * L) * X) * vecAvgLpNorm e U F) :=
        mul_le_mul_right hNorm _
      _ = ((1 + ((n : ℝ≥0∞) + 1) * L) * X) * (ENNReal.ofReal S * vecAvgLpNorm e U F) := by ac_rfl
      _ ≤ (((n : ℝ≥0∞) + 1) * (1 + L) * X) * P := mul_le_mul' (mul_le_mul_left hFactor _) hCap
      _ = _ := by dsimp only [C₀]; ac_rfl
    refine hScaled.trans_eq ?_
    have hP : P = ENNReal.ofReal (E.cCap * M) := by
      dsimp only [P, capThreshold, M, p]
      congr 1
      ring
    rw [hP, ← ENNReal.ofReal_toReal hC₀, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (by positivity))]
    congr 1
    dsimp only [C]
    ring

end IsotropicDrift.Construction

end
