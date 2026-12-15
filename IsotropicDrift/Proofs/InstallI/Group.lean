/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.InstallI.Cutoff
public import IsotropicDrift.Proofs.InstallI.Identity
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.FixedObstacle.Decision

/-!
# Local Sobolev regularity of the installation factors of one group (Section 13)

On `W_γ` the factor `g_γ = 1 + ζ_γ (u_γ - 1)` is in `W^{1,2d}_loc` with gradient
`ζ ∇u + (u - 1) ∇ζ`, and on `B = B_{1.50 R}(x_γ)` the correction `h^add_γ = ζ 𝐏` is in
`W^{1,2d}_loc(B)` with `∇(ζ 𝐏_ij) = ζ ∇𝐏_ij + 𝐏_ij ∇ζ`.
-/

public section

namespace IsotropicDrift.Construction

open PDE MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ}

/-- The gradient `ζ ∇u + (u - 1) ∇ζ` of the factor `g_γ` (Section 13). -/
@[expose] noncomputable def gGroupGrad (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (w : InstallWitness d)
    (x : Vec d) : Vec d := fun i => c.zeta n γ x * w.du x i + (w.u x - 1) * w.dzeta x i

theorem LocSob.of_univ {V : Set (Vec d)} (hV : IsOpen V) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (h : IsW1pLocWithGrad (2 * d : ℕ) f Df) : LocSob V f Df := by
  unfold LocSob
  rw [ofReal_two_mul_eq]
  exact ⟨h.1.mono (subset_univ V), h.2.1.restrict hV (subset_univ V),
    fun i K hK _ => h.2.2 K hK i⟩

theorem RepairCtx.locSob_gGroup (hd : 3 ≤ d) (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    {w : InstallWitness d} (hw : c.IsWitness n γ w) :
    LocSob (repairBall γ) (c.gGroup n γ w) (gGroupGrad c n γ w) := by
  have hV : IsOpen (repairBall γ) := isOpen_eBall _ _
  have hu : LocSob (repairBall γ) w.u w.du := LocSob.of_isW1pLocOn hw.2.2.1
  have hz : LocSob (repairBall γ) (c.zeta n γ) w.dzeta := c.locSob_zeta n γ hV hw.2.2.2.1 hw.2.2.2.2
  have h1 := (LocSob.const hd hV (1 : ℝ)).add hd hV (hz.mul hd hV (hu.sub hd hV (LocSob.const hd hV (1 : ℝ))))
  refine h1.congr_ae ?_ ?_
  · refine ae_restrict_of_forall_mem hV.measurableSet fun x hx => ?_
    simp only [RepairCtx.gGroup, ite_eq_left hx]
  · refine Eventually.of_forall fun x => ?_
    funext i
    simp only [gGroupGrad, Pi.zero_apply, zero_add, sub_zero]

/-- The entries of a `W^{1,2d}(B)` matrix field are in `W^{1,2d}_loc(B)`. -/
theorem LocSob.of_isW1pMat {B : Set (Vec d)} {P : Vec d → Mat d}
    {DP : Fin d → Fin d → Vec d → Vec d} (h : IsW1pMat (2 * d : ℕ) B P DP) (i j : Fin d) :
    LocSob B (fun x => P x i j) (DP i j) := by
  unfold LocSob
  rw [ofReal_two_mul_eq]
  let u : PDE.W1pFunction B (2 * d : ℕ) := ⟨fun x => P x i j, DP i j, h.1 i j, h.2.2 i j, h.2.1 i j⟩
  refine ⟨u.w1pLoc, h.2.1 i j, fun k K _ hKB => ?_⟩
  exact (h.2.2 i j k).mono_measure (Measure.restrict_mono_set _ hKB)

/-- `h^add_γ = ζ 𝐏` on `B`: entries of `ζ 𝐏` and their gradients (Section 13). -/
theorem RepairCtx.locSob_zeta_mul (hd : 3 ≤ d) (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    {w : InstallWitness d} (hw : c.IsWitness n γ w) {B : Set (Vec d)} (hB : IsOpen B)
    {P : Vec d → Mat d} {DP : Fin d → Fin d → Vec d → Vec d}
    (hP : IsW1pMat (2 * d : ℕ) B P DP) (i j : Fin d) :
    LocSob B (fun x => c.zeta n γ x * P x i j)
      (fun x k => c.zeta n γ x * DP i j x k + P x i j * w.dzeta x k) :=
  (c.locSob_zeta n γ hB hw.2.2.2.1 hw.2.2.2.2).mul hd hB (LocSob.of_isW1pMat hP i j)

end IsotropicDrift.Construction

end
