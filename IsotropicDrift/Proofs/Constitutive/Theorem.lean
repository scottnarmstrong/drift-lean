/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.ConstitutiveCore.Core
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Foundations.ConstitutiveCore.Transpose

/-!
# `t.constitutive` from `constitutive_core`

The paper, Section 11 (and 158 for the transpose).
The prefix `ForParamsK` supplies `κ`, then `C`, then the dimensional constants `K`, `E` as eventual
conditions: `c_eff ≤ c_⋆`, the separation thresholds on `R_sep`, and the depth base
`C_d ≥ C · max 1 √(stripBudget) · C_kit²`; then `α`, the base exponent `m ≥ M`, and the kit.
-/

public section

open Filter Set
open scoped Topology

open IsotropicDrift.Foundations.ConstitutiveCore (stripBudgetConstant)

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`t.constitutive`** (Section 11). -/
theorem t_constitutive (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (N : ℕ) (H : Set (Label d)) (xU : PDE.Vec d)
      (LU l σ lamS eS : ℝ) (c : PDE.Vec d → PDE.Mat d) (Z : Set (PDE.Vec d)),
      ConstitutiveHyp p N H xU LU l σ lamS eS c Z →
        ConstitutiveConcl kit p N H xU LU l σ lamS eS c Z ∧
        ConstitutiveConcl kit p N H xU LU l σ lamS eS (fun x => (c x).transpose) Z := by
  obtain ⟨C, hC, PC⟩ := IsotropicDrift.Foundations.ConstitutiveCore.constitutive_core hd
  intro κ
  refine ⟨C, hC, ?_⟩
  let A := 2 * cRad d * cAttach d
  unfold EventuallyDim
  apply Eventually.of_forall
  intro γA
  filter_upwards [(eventually_le_nhds κ.cStar_pos).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))] with cEff hcEff
  filter_upwards [eventually_ge_atTop (max ((κ.RStar + 1) * A)
    (90001 * A + A))] with rSep hrSep
  apply Eventually.of_forall
  intro cShell
  apply Eventually.of_forall
  intro cB
  apply Eventually.of_forall
  intro cCap
  filter_upwards [eventually_ge_atTop (C * max 1 (Real.sqrt (stripBudgetConstant d rSep)) *
    κ.C ^ 2)] with cDep hcDep
  apply Eventually.of_forall
  intro c0 K hγ hcE hrS hsh hc0 E hb hcap hdep α hα1 hα2
  have hA : 0 < A :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hRs : κ.RStar ≤ K.rSep / A - 1 := by
    refine le_sub_iff_add_le.mpr ((le_div_iff₀ hA).mpr ?_)
    rw [hrS]; exact (le_max_left _ _).trans hrSep
  have hsep : 90001 * A + A ≤ K.rSep := by
    rw [hrS]; exact (le_max_right _ _).trans hrSep
  have hE : C * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) * κ.C ^ 2 ≤ E.cDepth := by
    rw [hrS, hdep]; exact hcDep
  obtain ⟨M, hM⟩ := PC κ K hα1 (hcE ▸ hcEff) hRs hsep E hE
  unfold EventuallyScales
  filter_upwards [eventually_ge_atTop M] with m hm
  apply Eventually.of_forall
  intro η S hS Lam hL1 hL2 kit hspec N H xU LU l σ lamS eS c Z hh
  have hmS : M ≤ S.mBase := hS ▸ hm
  have := hM S hmS η Lam kit
  exact ⟨this hspec.2.2.2.1 hspec.2.2.2.2.2.2.1 N H xU LU l σ lamS eS c Z hh,
    this hspec.2.2.2.1 hspec.2.2.2.2.2.2.1 N H xU LU l σ lamS eS _ Z
      (IsotropicDrift.Foundations.ConstitutiveCore.constitutiveHyp_transpose hh)⟩

end IsotropicDrift.Construction

end
