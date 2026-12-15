/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.OneBallOperator
import IsotropicDrift.Foundations.SweepCore.SegmentLinearity

/-!
# Linearity of the scalar source balance

The mean subtraction and segment correction of Section 8 are linear
with a fixed parent region. The root alternative uses the same law.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham

variable {d : ℕ}

private theorem indicator_add_smul_real (S : Set (Vec d)) (f g : Vec d → ℝ) (a : ℝ) :
    S.indicator (f + a • g) = S.indicator f + a • S.indicator g := by
  funext x
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, Pi.add_apply, Pi.smul_apply]
  · simp only [indicator_of_notMem hx, Pi.add_apply, Pi.smul_apply, smul_zero, add_zero]

/-- The selected scalar source retains the same exponent on the solve
ball, and is zero outside it if the incoming scalar source is. -/
theorem sweepBallSource_memLp {U Ω Z : Set (Vec d)} (hΩ : MeasurableSet Ω)
    (hU : MeasurableSet U) (hZ : MeasurableSet Z) (hZU : Z ⊆ U) (hUfin : volume U < ∞)
    {p : ℝ≥0∞} {s : Vec d → ℝ} (hs : MemLp s p (volumeOn U))
    (hs₀ : ∀ x ∉ U, s x = 0) :
    MemLp (sweepBallSource U Ω Z s) p (volumeOn U) ∧
      ∀ x ∉ U, sweepBallSource U Ω Z s x = 0 := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUfin.ne
  unfold sweepBallSource
  split
  · exact ⟨hs, hs₀⟩
  · let f := (U \ Ω).indicator s
    have hg : MemLp f p (volumeOn U) := hs.indicator (hU.diff hΩ)
    have hθ : MemLp (sweepCenterDensity Z) p (volumeOn U) :=
      (memLp_const (volume Z).toReal⁻¹).indicator hZ
    refine ⟨hg.sub (hθ.const_mul _), fun x hx => ?_⟩
    unfold balanceSweepSource
    rw [indicator_of_notMem (fun h => hx h.1)]
    unfold sweepCenterDensity
    rw [indicator_of_notMem (fun h => hx (hZU h)), mul_zero, sub_zero]

/-- The balanced scalar source is linear before taking a Neumann solve. -/
theorem sweepBallSource_add_smul {U Ω Z : Set (Vec d)} (hU : MeasurableSet U)
    (hΩ : MeasurableSet Ω) (hUt : volume U < ∞) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {s t : Vec d → ℝ} (hs : MemLp s p (volumeOn U)) (ht : MemLp t p (volumeOn U)) (a : ℝ) :
    sweepBallSource U Ω Z (s + a • t) =
      sweepBallSource U Ω Z s + a • sweepBallSource U Ω Z t := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUt.ne
  unfold sweepBallSource
  split
  · rfl
  · let f := (U \ Ω).indicator s
    let g := (U \ Ω).indicator t
    have hf : Integrable f (volumeOn U) := (hs.indicator (hU.diff hΩ)).integrable hp
    have hg : Integrable g (volumeOn U) := (ht.indicator (hU.diff hΩ)).integrable hp
    unfold balanceSweepSource
    rw [indicator_add_smul_real]
    have hi : (∫ x in U, (f + a • g) x) = (∫ x in U, f x) + a * ∫ x in U, g x := by
      change (∫ x in U, f x + a * g x) = _
      rw [integral_add hf (hg.const_mul a), integral_const_mul]
    funext x
    change f x + a * g x - (∫ y in U, (f + a • g) y) * sweepCenterDensity Z x =
      (f x - (∫ y in U, f y) * sweepCenterDensity Z x) +
        a * (g x - (∫ y in U, g y) * sweepCenterDensity Z x)
    rw [hi]
    ring

/-- On the solve ball the parent response is linear for its supported
scalar data. -/
theorem sweepParentResponse_add_smul (hd : 2 ≤ d) {c : Vec d} {R : ℝ} (hR : 0 < R)
    {Ω Z : Set (Vec d)} (hΩ : MeasurableSet Ω) (hZ : MeasurableSet Z)
    (hZU : Z ⊆ euclideanBall c R) {s t : Vec d → ℝ}
    (hs : MemLp s (2 * d : ℕ) (volumeOn (euclideanBall c R)))
    (ht : MemLp t (2 * d : ℕ) (volumeOn (euclideanBall c R)))
    (hs₀ : ∀ x ∉ euclideanBall c R, s x = 0) (ht₀ : ∀ x ∉ euclideanBall c R, t x = 0)
    (a : ℝ) {x : Vec d} (hx : x ∈ euclideanBall c R) :
    let U := euclideanBall c R
    sweepParentResponse U Ω Z (s + a • t) x =
      sweepParentResponse U Ω Z s x + a • sweepParentResponse U Ω Z t x := by
  intro U
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hu := measurableSet_euclideanBall c R
  have hut := (volume_euclideanBall_ne_top c hR.le).lt_top
  unfold sweepParentResponse
  split
  · simp only [Pi.zero_apply, smul_zero, add_zero]
  · rw [sweepBallSource_add_smul hu hΩ hut hp hs ht]
    let f := s - sweepBallSource U Ω Z s
    let g := t - sweepBallSource U Ω Z t
    have he : s + a • t - (sweepBallSource U Ω Z s + a • sweepBallSource U Ω Z t) =
        f + a • g := by
      dsimp only [f, g]
      rw [smul_sub]
      abel
    rw [he]
    have sf := sweepBallSource_memLp hΩ hu hZ hZU hut hs hs₀
    have sg := sweepBallSource_memLp hΩ hu hZ hZU hut ht ht₀
    have hθ : Measurable (sweepCenterDensity Z) := measurable_const.indicator hZ
    have hθ₀ (y : Vec d) (hy : y ∉ U) : sweepCenterDensity Z y = 0 :=
      indicator_of_notMem (fun h => hy (hZU h)) _
    have hθM (y : Vec d) : |sweepCenterDensity Z y| ≤ (volume Z).toReal⁻¹ := by
      unfold sweepCenterDensity
      by_cases hy : y ∈ Z
      · rw [indicator_of_mem hy, abs_of_nonneg (by positivity)]
      · rw [indicator_of_notMem hy, abs_zero]
        positivity
    refine sweepSegmentCurrent_add_smul hd hR hx hθ hθM hθ₀ (hs.sub sf.1) (ht.sub sg.1) ?_ ?_ a
    · intro y hy
      change s y - sweepBallSource U Ω Z s y = 0
      rw [hs₀ y hy, sf.2 y hy, sub_self]
    · intro y hy
      change t y - sweepBallSource U Ω Z t y = 0
      rw [ht₀ y hy, sg.2 y hy, sub_self]

end IsotropicDrift.Foundations.SweepCore
