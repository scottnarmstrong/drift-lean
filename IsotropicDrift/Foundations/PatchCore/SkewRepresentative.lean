/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.PoincareForms.Morrey

/-!
# Continuous skew representative

The skew part of the gauged coefficient has a continuous representative
on the patch ball by Morrey's inequality, as used in Section 11.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE PoincareForms

variable {d : ℕ}

/-- The matrix datum of Section 11 has a continuous, pointwise
skew representative on the equation ball, as used in Section 11. -/
theorem patch_skew_continuous_representative (hd : 3 ≤ d) (x₀ : Vec d) {R : ℝ} (hR : 0 < R)
    {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hh : IsW1pMat (2 * d : ℕ) (euclideanBall x₀ R) h Dh) (hskew : ∀ x, IsSkew (h x)) :
    ∃ k : Vec d → Mat d, k =ᵐ[volume.restrict (euclideanBall x₀ R)] h ∧
      (∀ i j, ContinuousOn (fun x => k x i j) (euclideanBall x₀ R)) ∧ ∀ x, IsSkew (k x) := by
  let B := euclideanBall x₀ R
  let q : ℝ := 2 * d
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨_, _, hMorrey⟩ := exists_morrey_ball (by omega : 2 ≤ d) (p := q)
    (show (d : ℝ) < q by dsimp [q]; linarith only [hdpos])
  have hq : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hCont (i j : Fin d) : ∃ f : Vec d → ℝ,
      f =ᵐ[volume.restrict B] (fun x => h x i j) ∧ ContinuousOn f B := by
    let u : W1pFunction B (2 * d : ℕ) :=
      ⟨fun x => h x i j, Dh i j, hh.1 i j, hh.2.2 i j, hh.2.1 i j⟩
    let uq : W1pFunction B (ENNReal.ofReal q) :=
      ⟨u.toFun, u.grad, hq ▸ u.memLp, hq ▸ u.gradMemLp, u.hasWeakGradient⟩
    obtain ⟨f, hf, hc, _⟩ := hMorrey x₀ R hR uq
    exact ⟨f, hf, hc⟩
  choose f hf hc using hCont
  let k : Vec d → Mat d := fun x i j => (f i j x - f j i x) / 2
  have hAll : ∀ᵐ x ∂volume.restrict B, ∀ i j, f i j x = h x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hf i j
  refine ⟨k, ?_, fun i j => ((hc i j).sub (hc j i)).div_const 2, ?_⟩
  · filter_upwards [hAll] with x hx
    ext i j
    have hij := congrArg (fun M : Mat d => M i j) (hskew x)
    change h x j i = -h x i j at hij
    change (f i j x - f j i x) / 2 = h x i j
    rw [hx i j, hx j i, hij]
    ring
  · intro x
    change (k x).transpose = -k x
    ext i j
    change (f j i x - f i j x) / 2 = -((f i j x - f j i x) / 2)
    ring

end IsotropicDrift.Foundations.PatchCore
