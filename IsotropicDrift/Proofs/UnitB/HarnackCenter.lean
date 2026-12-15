/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Proofs.UnitB.HarnackShift
public import IsotropicDrift.Proofs.UnitB.HarnackBridge
import IsotropicDrift.Proofs.CloseExtension.Harnack
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Measure.AffineVolume

/-!
# `t.harnack` at an arbitrary center, for `H¹` solutions

Theorem `t.harnack` (Section 4) is centered at the origin.  Translating the
solution, the coefficient, the drift and the hierarchy gives the statement centered at `x` with
the solution `v` an `H¹` function on `B_{2s}(x)`.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem harnack_mem_eBall_zero_iff_add {x w : Vec d} {r : ℝ} :
    w ∈ eBall (0 : Vec d) r ↔ w + x ∈ eBall x r := by
  rw [harnack_mem_eBall_iff, harnack_mem_eBall_iff, add_sub_cancel_right, sub_zero]

/-- Translation by `x` carries the restricted volume on `B_r(0)` to that on `B_r(x)`. -/
theorem harnack_measurePreserving_add_eBall (x : Vec d) (r : ℝ) :
    MeasurePreserving (fun w : Vec d => w + x) (volume.restrict (eBall (0 : Vec d) r))
      (volume.restrict (eBall x r)) := by
  have := measurePreserving_addRight_restrict_translateSet x (eBall (0 : Vec d) r)
  rw [harnack_translateSet_eBall, zero_add] at this
  exact this

theorem harnack_measurePreserving_sub_eBall (x : Vec d) (r : ℝ) :
    MeasurePreserving (fun w : Vec d => w - x) (volume.restrict (eBall x r))
      (volume.restrict (eBall (0 : Vec d) r)) := by
  have := measurePreserving_subRight_restrict_translateSet x (eBall (0 : Vec d) r)
  rw [harnack_translateSet_eBall, zero_add] at this
  exact this

theorem harnack_indicator_shift_compl_closure (θ : ℝ) (x : Vec d) (H : Set (Label d)) (f : Vec d → ℝ) :
    (closure (ballUnion θ (harnack_shiftHier x H)))ᶜ.indicator (fun w => f (w + x)) =
      fun w => ((closure (ballUnion θ H))ᶜ.indicator f) (w + x) := by
  funext w
  by_cases hw : w + x ∈ closure (ballUnion θ H)
  · have : w ∈ closure (ballUnion θ (harnack_shiftHier x H)) := harnack_mem_closure_ballUnion_shift.mpr hw
    rw [indicator_of_notMem (by simpa using this), indicator_of_notMem (by simpa using hw)]
  · have : w ∉ closure (ballUnion θ (harnack_shiftHier x H)) := fun h => hw (harnack_mem_closure_ballUnion_shift.mp h)
    rw [indicator_of_mem (by simpa using this), indicator_of_mem (by simpa using hw)]

theorem harnack_indicator_shift_diff_closure (θ : ℝ) (x : Vec d) (H : Set (Label d)) (r : ℝ)
    (f : Vec d → ℝ) :
    (eBall (0 : Vec d) r \ (closure (ballUnion θ (harnack_shiftHier x H)))ᶜ).indicator
        (fun w => f (w + x)) =
      fun w => ((eBall x r \ (closure (ballUnion θ H))ᶜ).indicator f) (w + x) := by
  funext w
  by_cases hw : w + x ∈ eBall x r \ (closure (ballUnion θ H))ᶜ
  · have : w ∈ eBall (0 : Vec d) r \ (closure (ballUnion θ (harnack_shiftHier x H)))ᶜ :=
      ⟨harnack_mem_eBall_zero_iff_add.mpr hw.1, fun h => hw.2 (by
        simpa [harnack_mem_closure_ballUnion_shift] using h)⟩
    rw [indicator_of_mem this, indicator_of_mem hw]
  · have : w ∉ eBall (0 : Vec d) r \ (closure (ballUnion θ (harnack_shiftHier x H)))ᶜ := fun h =>
      hw ⟨harnack_mem_eBall_zero_iff_add.mp h.1, fun h' => h.2 (by
        simpa [harnack_mem_closure_ballUnion_shift] using h')⟩
    rw [indicator_of_notMem this, indicator_of_notMem hw]

/-- Theorem `t.harnack` centered at `x`, for an `H¹` solution on `B_{2s}(x)`, with the constant
`CH`, at the scales `S`. -/
@[expose] def HarnackAt {K : DimensionalConstants d} {α : ℝ} (CH : ℝ)
    (S : ScaleParameters K α) : Prop :=
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ (x : Vec d) (s : ℝ), 0 < s →
      (∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall x (2 * s)).Nonempty →
        β.radius ≤ s / 10 ^ 3) →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
    ∀ (a : Vec d → Mat d) (b : Vec d → Vec d) (v : H1Function (eBall x (2 * s))),
      AEStronglyMeasurable a (volume.restrict (eBall x (2 * s))) →
      (∃ M : ℝ, ∀ᵐ w ∂volume.restrict (eBall x (2 * s)), matOpNorm (a w) ≤ M) →
      (∀ᵐ w ∂volume.restrict (eBall x (2 * s)), ∀ ξ : Vec d,
        lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a w)) ξ)) →
      (∀ᵐ w ∂volume.restrict (eBall x (2 * s)),
        w ∈ (closure (ballUnion 1.60 H))ᶜ → matOpNorm (a w) ≤ 2 ∧ ∀ ξ : Vec d,
          1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a w)) ξ)) →
      (∀ i, MemLp (fun w => b w i) (2 * d : ℕ) (volume.restrict (eBall x (2 * s)))) →
      (∀ᵐ w ∂volume.restrict (eBall x (2 * s)), 0 < v w) →
      IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) (eBall x (2 * s)) v 0
        (fun w => v w • b w) →
    ∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 ≤ N₂ →
      avgLpNorm (2 * d : ℕ) (eBall x (2 * s))
          ((closure (ballUnion 2.10 H))ᶜ.indicator fun w => vecEuclideanNorm (b w)) ≤
        ENNReal.ofReal N₁ →
      avgLpNorm (2 * d : ℕ) (eBall x (2 * s))
          ((eBall x (2 * s) \ (closure (ballUnion 2.10 H))ᶜ).indicator fun w =>
            Real.sqrt (vecDot (b w) (matVecMul (symmPart (a w))⁻¹ (b w)))) ≤
        ENNReal.ofReal N₂ →
      ∃ lo hi : ℝ,
        hi - lo ≤ CH * (1 + s * N₁ +
          lam ^ (-((4 * (d : ℝ) - 3) / (8 * d - 12))) * s * N₂) ∧
        ∀ᵐ w ∂volume.restrict (eBall x (s / 2)),
          lo ≤ Real.log (v w) ∧ Real.log (v w) ≤ hi

theorem harnack_center (hd : 3 ≤ d) :
    ∃ CH : ℝ, ForHierarchyScales d fun _ _ S => HarnackAt CH S := by
  obtain ⟨CH, hCH⟩ := harnack hd
  refine ⟨CH, ForHierarchyScales.mono hCH ?_⟩
  intro _ _ S h
  unfold HarnackAt
  intro n H hH x s hs hrad lam hlam hlam1 a b v hmeas hM hell hsharp hb hpos hsol
    N₁ N₂ hN₁ hN₂ hN₁b hN₂b
  have hmp := harnack_measurePreserving_add_eBall x (2 * s)
  have hT : translateSet x (eBall (0 : Vec d) (2 * s)) = eBall x (2 * s) := by
    rw [harnack_translateSet_eBall, zero_add]
  have hset : eBall (0 : Vec d) (2 * s) = translateSet (-x) (eBall x (2 * s)) := by
    rw [harnack_translateSet_eBall]; simp
  have hae := fun {P : Vec d → Prop} (hP : ∀ᵐ w ∂volume.restrict (eBall x (2 * s)), P w) =>
    hmp.quasiMeasurePreserving.ae hP
  obtain ⟨M, hM'⟩ := hM
  have hflux := fun φ => harnack_flux_translate hsol (-x) hset φ
  simp only [sub_neg_eq_add] at hflux
  have hloc := harnack_isW1pLocOn_translate v (-x) hset
  simp only [sub_neg_eq_add] at hloc
  obtain ⟨lo, hi, hband, hlog⟩ := h n (harnack_shiftHier x H) (harnack_isAdmissibleHierarchy_shift x hH) s hs
    (by
      intro β' hβ' hne
      obtain ⟨β, hβ, rfl⟩ := harnack_shiftHier_mem_iff.mp hβ'
      obtain ⟨w, hw1, hw2⟩ := hne
      refine hrad β hβ ⟨w + x, ?_, harnack_mem_eBall_zero_iff_add.mp hw2⟩
      rw [harnack_mem_eBall_iff] at hw1 ⊢
      simpa [harnack_shiftLabel, sub_sub_eq_add_sub, add_sub_right_comm] using hw1)
    lam hlam hlam1 (fun w => a (w + x)) (fun w => b (w + x)) (fun w => v (w + x))
    (fun w => v.grad (w + x))
    (hmeas.comp_measurePreserving hmp) ⟨M, hae hM'⟩ (hae hell)
    ((hae hsharp).mono fun w hw hmem => hw (by
      intro hcl
      exact hmem (harnack_mem_closure_ballUnion_shift.mpr hcl)))
    (fun i => (hb i).comp_measurePreserving hmp) hloc (hae hpos) hflux N₁ N₂ hN₁ hN₂
    (by
      have e2 := harnack_avgLpNorm_translateSet x (eBall (0 : Vec d) (2 * s))
        ((closure (ballUnion 2.10 H))ᶜ.indicator fun w => vecEuclideanNorm (b w)) (2 * d : ℕ)
      rw [hT] at e2
      rw [e2] at hN₁b
      exact (congrArg (avgLpNorm (2 * d : ℕ) (eBall (0 : Vec d) (2 * s)))
        (harnack_indicator_shift_compl_closure 2.10 x H (fun w => vecEuclideanNorm (b w)))).trans_le hN₁b)
    (by
      have e2 := harnack_avgLpNorm_translateSet x (eBall (0 : Vec d) (2 * s))
        ((eBall x (2 * s) \ (closure (ballUnion 2.10 H))ᶜ).indicator fun w =>
          Real.sqrt (vecDot (b w) (matVecMul (symmPart (a w))⁻¹ (b w)))) (2 * d : ℕ)
      rw [hT] at e2
      rw [e2] at hN₂b
      exact (congrArg (avgLpNorm (2 * d : ℕ) (eBall (0 : Vec d) (2 * s)))
        (harnack_indicator_shift_diff_closure 2.10 x H (2 * s) fun w =>
          Real.sqrt (vecDot (b w) (matVecMul (symmPart (a w))⁻¹ (b w))))).trans_le hN₂b)
  refine ⟨lo, hi, hband, ?_⟩
  have := (harnack_measurePreserving_sub_eBall x (s / 2)).quasiMeasurePreserving.ae hlog
  exact this.mono fun y hy => by simpa using hy

end IsotropicDrift.Construction

end
