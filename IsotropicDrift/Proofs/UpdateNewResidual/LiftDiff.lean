/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume

/-!
# The difference of two annular lifts (Section 11)

`p.clearing(i)` is linear on its domain, so the difference of the lifts of two data in the domain
is the lift of the difference of the data; it has the support and the `L^{4d}` estimate of the
lift, with the normalized `L^{2d}` norm of `1_{ℝ^d∖K} |g₁ - g₂|` on the right.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem newres_volume_clearAplus_ne_top (xs : PDE.Vec d) (R : ℝ) :
    volume (clearAplus xs R) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (volume_eBall_ne_top xs (1.62 * R)) (measure_mono ?_)
  intro x hx
  exact hx.2

private theorem newres_finite_restrict_clearA (xs : PDE.Vec d) (R : ℝ)
    (K : Set (PDE.Vec d)) : IsFiniteMeasure (volume.restrict (clearA xs R \ K)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono (t := eBall xs (1.60 * R)) ?_)
    (volume_eBall_ne_top xs _).lt_top
  intro x hx
  exact hx.1.2

/-- The difference of two data of the lift is again a datum of the lift. -/
private theorem newres_clearDomain_sub {K : Set (PDE.Vec d)} {xs : PDE.Vec d} {R : ℝ}
    (hd : 0 < d) {g₁ g₂ : PDE.Vec d → ℝ} (h₁ : ClearDomain K xs R g₁)
    (h₂ : ClearDomain K xs R g₂) :
    ClearDomain K xs R (fun x => g₁ x + (-1 : ℝ) * g₂ x) := by
  have := newres_finite_restrict_clearA xs R K
  have hp : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  refine ⟨h₁.1.add (h₂.1.const_mul (-1)), ?_⟩
  have i₁ := h₁.1.integrable hp
  have i₂ := h₂.1.integrable hp
  rw [integral_add i₁ (i₂.const_mul (-1)), integral_const_mul, h₁.2, h₂.2]
  ring

/-- **The difference of two lifts** (Section 11, from p.clearing(i) by linearity). -/
theorem newres_lift_sub_le (hd : 0 < d) (κ : KitConstants d) (p : ConstructionParams d)
    (kit : Kit d) (n : ℕ) (Bs : Set (Label d)) (xs : PDE.Vec d) (R : ℝ) (k : ℕ)
    (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p)
    (hB : IsFixedObstacleBalls p n Bs) (hclear : ClearHyp p n Bs xs R k)
    {g₁ g₂ : PDE.Vec d → ℝ} (h₁ : ClearDomain (obstacleSet Bs) xs R g₁)
    (h₂ : ClearDomain (obstacleSet Bs) xs R g₂) :
    let w : PDE.Vec d → PDE.Vec d := fun x => kit.lift Bs xs R k g₁ x - kit.lift Bs xs R k g₂ x
    VecMemLp (4 * d : ℕ) Set.univ w ∧
      (∀ᵐ x ∂volume, x ∉ clearAplus xs R → w x = 0) ∧
      vecAvgLpNorm (4 * d : ℕ) (clearAplus xs R) w ≤ ENNReal.ofReal (κ.C * R) *
        avgLpNorm (2 * d : ℕ) (clearA xs R)
          ((obstacleSet Bs)ᶜ.indicator fun x => |g₁ x - g₂ x|) := by
  intro w
  obtain ⟨hmain, hlin, -⟩ := hKit hstand n Bs hB xs R k hclear
  have hdom := newres_clearDomain_sub hd h₁ h₂
  obtain ⟨hw, -, ⟨S, -, hSAp, hS0⟩, -, hnorm⟩ := hmain _ hdom
  have hae : kit.lift Bs xs R k (fun x => g₁ x + (-1 : ℝ) * g₂ x) =ᵐ[volume] w := by
    filter_upwards [hlin g₁ g₂ (-1) h₁ h₂] with x hx
    rw [hx]
    funext i
    simp only [w, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (hw i).ae_eq (ae_restrict_of_ae (hae.mono fun x hx => by rw [hx]))
  · filter_upwards [hae, hS0] with x hx hx0 hxAp
    rw [← hx]
    exact hx0 fun hxS => hxAp (hSAp hxS)
  · have hnorm' : vecAvgLpNorm (4 * d : ℕ) (clearAplus xs R) w =
        vecAvgLpNorm (4 * d : ℕ) (clearAplus xs R)
          (kit.lift Bs xs R k (fun x => g₁ x + (-1 : ℝ) * g₂ x)) := by
      unfold vecAvgLpNorm
      rw [Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm _ (newres_volume_clearAplus_ne_top xs R),
        Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm _ (newres_volume_clearAplus_ne_top xs R)]
      congr 1
      refine eLpNorm_congr_ae (ae_restrict_of_ae (hae.mono fun x hx => ?_))
      exact (congrArg PDE.vecEuclideanNorm hx).symm
    rw [hnorm']
    refine hnorm.trans (le_of_eq ?_)
    congr 2
    funext x
    simp only [Set.indicator, neg_one_mul, ← sub_eq_add_neg]

end IsotropicDrift.Construction

end
