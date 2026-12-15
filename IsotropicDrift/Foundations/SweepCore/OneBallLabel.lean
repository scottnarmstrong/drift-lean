/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.OneBall
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# A single labelled correction

Here the one-ball theorem is applied to the actual sweep radius
and the larger-generation union in Section 8, using the attached
ball geometry at Section 7.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem isOpen_higherUnion (Bs : Set (LBall d)) (j : ℕ) :
    IsOpen (higherUnion Bs j) := by
  apply isOpen_iUnion
  intro β
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- The solve current on a labelled ball of generation `j` in
Section 8, when `A` is the union of the higher-generation balls. -/
@[expose] noncomputable def sweepLabelCurrent (n : ℕ) (β : Label d) (A : Set (Vec d))
    (F : Vec d → Vec d) : Vec d → Vec d :=
  let R := sweepRadius n β
  let U := euclideanBall β.center R
  let Ω := U ∩ A
  sweepBallCurrent β.center β.radius R Ω (sweepCenters Ω ∩ U) F

/-- The gradient contribution on a labelled ball of generation `j`
in Section 8, for the same higher-generation region. -/
@[expose] noncomputable def sweepLabelGradient (n : ℕ) (β : Label d) (A : Set (Vec d))
    (F : Vec d → Vec d) : Vec d → Vec d :=
  let R := sweepRadius n β
  let U := euclideanBall β.center R
  let Ω := U ∩ A
  sweepBallGradient β.center β.radius R Ω (sweepCenters Ω ∩ U) F

/-- The current in Section 8 for a single swept label, together with
the exterior bound needed for the generation estimate in Section 8. -/
theorem exists_sweep_label_correction (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (Bs : Set (LBall d)),
      AttachedClauseI (varthetaD d) Bs → ∀ B ∈ Bs, 0 < B.radius →
      let U := sweepBall n B.toLabel
      let A := higherUnion Bs B.label.generation
      let R := sweepRadius n B.toLabel
      B.radius < R ∧ U = euclideanBall B.center R ∧
        ∀ {F : Vec d → Vec d}, Measurable F → VecMemLp (2 * d : ℕ) U F → IsDivFreeOn U F →
          let H := sweepLabelCurrent n B.toLabel A F
          let w := sweepLabelGradient n B.toLabel A F
          VecMemLp (2 * d : ℕ) univ H ∧ VecMemLp (2 * d : ℕ) univ w ∧ is_solenoidal H ∧
            (∀ x ∉ U, H x = 0 ∧ w x = 0) ∧
            (∀ x ∈ U \ closure A, F x - H x = (1 - sweepCollar B.center B.radius R x) • F x - w x) ∧
            (∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
              vecLpNorm p U w ≤ ENNReal.ofReal (C * (muStage d n)⁻¹) *
                vecLpNorm p ((U \ A) \ B.ball) F) := by
  have hd₀ : 0 < d := by omega
  let K := (14 * Real.sqrt (d : ℝ)) ^ d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hBall⟩ := exists_sweep_oneBall hd hK
  refine ⟨C, hC, ?_⟩
  intro n Bs hGeom B hB hb U A R
  have hR := sweepBall_eq_eBall_sweepRadius n B.toLabel
  obtain ⟨hμ, hR₂, hgap⟩ := sweepBall_gap (n := n) hd₀ B.toLabel hb
  have hbR : B.radius < R :=
    sub_pos.mp ((div_pos (mul_pos hμ hb) (by norm_num : (0 : ℝ) < 4)).trans_le hgap)
  have hR₀ := hb.trans hbR
  have hU : U = euclideanBall B.center R := hR.trans (GoodLambda.eBall_eq_roundBall _ hR₀)
  let Ω := euclideanBall B.center R ∩ A
  let Z := sweepCenters Ω ∩ euclideanBall B.center R
  have hΩm : MeasurableSet Ω :=
    (measurableSet_euclideanBall ..).inter (isOpen_higherUnion Bs B.label.generation).measurableSet
  have hΩ :
      Ω = ∅ ∨ Ω.Nonempty ∧ MeasurableSet Z ∧ Z ⊆ euclideanBall B.center R ∧
        0 < volume Z ∧ Z ⊆ sweepCenters Ω ∧
          (volume (euclideanBall B.center R)).toReal / (volume Z).toReal ≤ K := by
    rcases hGeom B hB with hroot | ⟨P, u, hparent⟩
    · left
      change euclideanBall B.center R ∩ A = ∅
      rw [← hU]
      exact sweepBall_inter_higherUnion_eq_empty_of_root hd₀ hb hroot
    · right
      exact sweepCenter_volume_ratio hd₀ hb hparent hR₀ hR₂ hU
  refine ⟨hbR, hU, ?_⟩
  intro F hFm hF hFsol
  obtain ⟨hH, hw, hHs, hzero, hloc, hen⟩ :=
    hBall B.center hb hbR hμ hR₂ hgap Ω Z hΩm inter_subset_left hΩ
      hFm (hU ▸ hF) (hU ▸ hFsol)
  refine ⟨hH, hw, hHs, fun x hx => hzero x (fun h => hx (hU ▸ h)), ?_, ?_⟩
  · intro x hx
    exact hloc x ⟨hU ▸ hx.1, fun h => hx.2 (closure_mono inter_subset_right h)⟩
  · intro p hp
    have he : euclideanBall B.center R \ Ω = U \ A := by
      rw [hU]
      ext x
      constructor
      · exact fun h => ⟨h.1, fun ha => h.2 ⟨h.1, ha⟩⟩
      · exact fun h => ⟨h.1, fun ha => h.2 ha.2⟩
    have h := hen p hp
    rw [he, ← hU, ← GoodLambda.eBall_eq_roundBall B.center hb] at h
    exact h

end IsotropicDrift.Foundations.SweepCore
