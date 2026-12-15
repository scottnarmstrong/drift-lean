/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.Gauge.ChangeAlgebra

/-! # Residual identities for the update before repair (Section 11) -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The incoming forcing of every substep is zero on the mask and on all holes
by the two indicator formulas of `d.update` (Section 11). -/
theorem IsUpdateData.f_ae_zero_on_mask_and_holes
    {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d}
    {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (h : IsUpdateData p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν ≤ nSub d) :
    ∀ᵐ x ∂volume, x ∈ Pm ∪ holeUnion p st → dat.f ν x = 0 := by
  have he : ∃ F : Vec d → Vec d, dat.f ν =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ F := by
    cases ν with
    | zero => exact ⟨_, h.1⟩
    | succ k => exact ⟨_, (h.2.2.2.2.1 k (Nat.lt_of_succ_le hν)).2.2.2.2⟩
  obtain ⟨F, hF⟩ := he
  filter_upwards [hF] with x hx hxmem
  simpa only [vecIndicator, mem_compl_iff, hxmem, not_true_eq_false, ↓reduceIte] using hx

/-- Apply the gauge identity to prescribed product-rule gradients. The old and new drifts can
use different truncations. This applies to the linear update and to each nonlinear patch. -/
theorem gaugedDrift_update_at {x : Vec d} {a : Vec d → Mat d} {b₀ b₁ : Vec d → Vec d}
    {F : FieldPair d} {χ : Vec d → ℝ} {Dχ : Vec d → Vec d}
    {DJ : Fin d → Fin d → Vec d → Vec d} :
    gaugedDrift a b₁ (fun y => χ y * F.rho y)
      (fun y => χ y • F.drho y + F.rho y • Dχ y)
      (fun i j y => DJ i j y + χ y • F.dh i j y + F.h y i j • Dχ y) x =
    χ x • gaugedDrift a b₀ F.rho F.drho F.dh x + (χ x * F.rho x) • (b₁ x - b₀ x) +
      (matTVec (gaugedCoeff a F.rho F.h x) (Dχ x) - colDiv DJ x) := by
  funext j
  have he := gaugedDrift_change_at (x := x)
    (a := a) (hm := F.h) (bp := b₁) (bm := b₀)
    (ρp := fun y => χ y * F.rho y) (ρm := F.rho) (χ := χ)
    (Dρp := fun y => χ y • F.drho y + F.rho y • Dχ y) (Dρm := F.drho) (Dχ := Dχ)
    (Dhp := fun i j y => DJ i j y + χ y • F.dh i j y + F.h y i j • Dχ y)
    (Dhm := F.dh) (Dj := DJ) rfl (fun _ => rfl) (fun _ _ => rfl) j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, colDiv, matTVec]
  linarith only [he]

/-- A correction with residual `-1_D u ρ Δb + E` cancels the drift on the treated
hole when its multiplier is `u` there and the incoming drift is `ρ Δb`. -/
theorem gaugedDrift_nonlinear_patch_zero_at {x : Vec d} {a : Vec d → Mat d}
    {b Δb : Vec d → Vec d} {F : FieldPair d} {χ : Vec d → ℝ} {Dχ : Vec d → Vec d}
    {DJ : Fin d → Fin d → Vec d → Vec d} {u : ℝ}
    (hu : χ x = u) (hold : gaugedDrift a b F.rho F.drho F.dh x = F.rho x • Δb x)
    (hpatch : matTVec (gaugedCoeff a F.rho F.h x) (Dχ x) - colDiv DJ x =
      -(u • (F.rho x • Δb x))) :
    gaugedDrift a b (fun y => χ y * F.rho y)
      (fun y => χ y • F.drho y + F.rho y • Dχ y)
      (fun i j y => DJ i j y + χ y • F.dh i j y + F.h y i j • Dχ y) x = 0 := by
  rw [gaugedDrift_update_at (b₀ := b), hold, hu, hpatch, sub_self, smul_zero, add_zero, add_neg_cancel]

/-- Telescoping the substep residuals contributes exactly the difference of the
last and first incoming forcings (Section 11). -/
theorem sum_update_residual_differences (N : ℕ) (f : ℕ → Vec d) :
    (∑ ν ∈ Finset.range N, (f (ν + 1) - f ν)) = f N - f 0 := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | succ N ih => rw [Finset.sum_range_succ, ih]; abel

/-- Iteration of the affine drift update, with each patch error multiplied by the
factors applied strictly after it (Section 11). -/
theorem update_residual_affine_iteration (N : ℕ) (χ : ℕ → ℝ) (r E : ℕ → Vec d)
    (hr : ∀ k < N, r (k + 1) = χ k • r k + E k) :
    r N = (∏ k ∈ Finset.range N, χ k) • r 0 +
      ∑ j ∈ Finset.range N, (∏ k ∈ (Finset.range N).filter (j < ·), χ k) • E j := by
  classical
  induction N with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, one_smul, Finset.sum_empty, add_zero]
  | succ N ih =>
    have hlast : (Finset.range (N + 1)).filter (N < ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hterm : ∀ j ∈ Finset.range N,
        χ N • ((∏ k ∈ (Finset.range N).filter (j < ·), χ k) • E j) =
          (∏ k ∈ (Finset.range (N + 1)).filter (j < ·), χ k) • E j := by
      intro j hj
      have hjN := Finset.mem_range.mp hj
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [hjN, ↓reduceIte]
      rw [Finset.prod_insert (fun h => (Nat.lt_irrefl N) (Finset.mem_range.mp
          (Finset.mem_filter.mp h).1)), smul_smul]
    rw [hr N (Nat.lt_succ_self N), ih (fun k hk => hr k (hk.trans (Nat.lt_succ_self N))),
      Finset.prod_range_succ, Finset.sum_range_succ, smul_add, smul_smul, Finset.smul_sum,
      Finset.sum_congr rfl hterm, hlast, Finset.prod_empty, one_smul, mul_comm (χ N)]
    abel

end IsotropicDrift.Construction

end
