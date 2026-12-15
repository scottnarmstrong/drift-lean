/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.Algebra

/-!
# Stage 3: the main part of the pairing is the sum of the cell masses (Section 11)

`stage3_mass_identity`: if on each cell `∇u_{W,p_W} = Σ_j (p_W)_j ∇u_{W,j}` a.e. on `2W`, `π_W`
vanishes off `2W` and `(Y_W)_j = ∫ π_W ∇u_{W,j}·f`, then
`∫ f·Σ_W π_W ∇u_{W,p_W} = Σ_W p_W·Y_W`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **The cell masses.** -/
theorem stage3_mass_identity {ι : Type*} (s : Finset ι) (xW : ι → Vec d) {H : ℝ}
    (f : Vec d → Vec d) (φ : ι → Vec d → ℝ) (Du : ι → Vec d → Vec d)
    (Duj : ι → Fin d → Vec d → Vec d) (p Y : ι → Vec d)
    (hlin : ∀ k ∈ s, ∀ᵐ x ∂volume.restrict (cube (xW k) (2 * H)),
      Du k x = ∑ j, p k j • Duj k j x)
    (hφ0 : ∀ k ∈ s, ∀ x, x ∉ cube (xW k) (2 * H) → φ k x = 0)
    (hY : ∀ k ∈ s, ∀ j, Y k j = ∫ x, φ k x * vecDot (Duj k j x) (f x))
    (hmeas : ∀ k ∈ s, MeasurableSet (cube (xW k) (2 * H)))
    (hint : ∀ k ∈ s, ∀ j, Integrable (fun x => φ k x * vecDot (Duj k j x) (f x))) :
    ∫ x, vecDot (f x) (∑ k ∈ s, φ k x • Du k x) = ∑ k ∈ s, vecDot (p k) (Y k) := by
  have hcell : ∀ k ∈ s, ∫ x, vecDot (f x) (φ k x • Du k x) = vecDot (p k) (Y k) := by
    intro k hk
    have hae : ∀ᵐ x ∂volume, vecDot (f x) (φ k x • Du k x) =
        ∑ j, p k j * (φ k x * vecDot (Duj k j x) (f x)) := by
      have h := (ae_restrict_iff' (hmeas k hk)).mp (hlin k hk)
      filter_upwards [h] with x hx
      by_cases hxc : x ∈ cube (xW k) (2 * H)
      · rw [hx hxc, stage3_vecDot_smul_right]
        have : vecDot (f x) (∑ j, p k j • Duj k j x) =
            ∑ j, p k j * vecDot (Duj k j x) (f x) := by
          unfold vecDot
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      · rw [hφ0 k hk x hxc, zero_smul, stage3_vecDot_zero_right]
        simp
    rw [integral_congr_ae hae, integral_finsetSum _ fun j _ => (hint k hk j).const_mul _]
    rw [show vecDot (p k) (Y k) = ∑ j, p k j * Y k j from rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hY k hk j]
  have hi : ∀ k ∈ s, Integrable (fun x => vecDot (f x) (φ k x • Du k x)) := by
    intro k hk
    refine (integrable_finsetSum Finset.univ fun j _ => (hint k hk j).const_mul (p k j)).congr ?_
    have h := (ae_restrict_iff' (hmeas k hk)).mp (hlin k hk)
    filter_upwards [h] with x hx
    by_cases hxc : x ∈ cube (xW k) (2 * H)
    · rw [hx hxc, stage3_vecDot_smul_right]
      have : vecDot (f x) (∑ j, p k j • Duj k j x) =
          ∑ j, p k j * vecDot (Duj k j x) (f x) := by
        unfold vecDot
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [this, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun j _ => by ring).symm
    · rw [hφ0 k hk x hxc, zero_smul, stage3_vecDot_zero_right]
      simp
  calc ∫ x, vecDot (f x) (∑ k ∈ s, φ k x • Du k x) = ∫ x, ∑ k ∈ s, vecDot (f x) (φ k x • Du k x) :=
        integral_congr_ae (ae_of_all _ fun x => by
          unfold vecDot
          simp only [Finset.sum_apply, Finset.mul_sum]
          exact Finset.sum_comm)
    _ = ∑ k ∈ s, ∫ x, vecDot (f x) (φ k x • Du k x) := integral_finsetSum _ hi
    _ = _ := Finset.sum_congr rfl hcell

end IsotropicDrift.UpdateStage3
