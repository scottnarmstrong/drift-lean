/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments9.Env
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Moments8.Cost
import IsotropicDrift.Proofs.Moments8.Norms
import Mathlib.Tactic.Positivity

/-!
# The properties E, F, G of the norms under the construction prefix (Section 14)

`momFinal_norms`: the overlap bound E (`mom8_overlap`), the triangle inequality F (`mom8_triangle`)
and the monotonicity G of `μ_i` (`mom8_muc_monotone`, `mom8_muc_eq`), in the form
(`mom9Frame`, `mom9G`, `mom9Dbeta`) consumed by `mom9_hit_chain_of_run`. The modules `Moments8` and
`Moments9` define the same norms under different names; the two bodies are equal, so the bridge is
definitional.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.MomentsFinal

open IsotropicDrift.Construction IsotropicDrift.Moments7 IsotropicDrift.Moments8
open IsotropicDrift.Proofs.Moments9 IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

/-- `μ_i` is nondecreasing at a large base exponent (property G). -/
theorem momFinal_mu_monotone (hd : 3 ≤ d) {CS : ℝ} (hCS : 1 ≤ CS)
    (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → Monotone (mom7Mu S CS) := by
  obtain ⟨N, hN⟩ := mom9_scale_frame K hα
  refine ⟨N, fun S hS => ?_⟩
  have hτ := mom_tau_pos K hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hδ : 0 ≤ K.delta1 α := by
    rw [K.delta1_eq]
    positivity
  let E : Env d :=
    { fr := mom9Frame S (hN S hS), f := fun _ => 0, marked := fun _ _ => False,
      Ω := fun _ => ∅, ψ := fun _ _ => 0 }
  have hF : ∀ h, E.fr.r h = S.r h := fun _ => rfl
  have h := mom8_muc_monotone E S hF (zero_le_one.trans hCS) hδ
  have heq : E.muc CS (K.delta1 α) = mom7Mu S CS := funext (mom8_muc_eq E S hF CS)
  rwa [heq] at h

/-- The overlap bound E and the triangle inequality F, for every date `k`. -/
theorem momFinal_EF (hd : 3 ≤ d) :
    ForConstructionsK fun p _ (_ : Type) _ _ _ => ∀ k : ℕ,
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω →
        ∀ i < k + 1, ∀ U : LCube d, U.lev = i + 1 → 20 ≤ U.n → ∀ j ∈ Finset.Ico i (k + 5),
          (∑ u ∈ cellsIn (5 / 2) U,
              mom9G p.S (mom9Frame p.S hL) ω j ((mom9Frame p.S hL).cellCube i u) ^
                (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
            2 * (U.n : ℝ) ^ (1 / 2 : ℝ) * mom9G p.S (mom9Frame p.S hL) ω j U) ∧
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω →
        ∀ U : LCube d, 1 ≤ U.lev → U.lev ≤ k + 1 → 20 ≤ U.n →
        mom9Dbeta p.S (mom9Frame p.S hL) ω (k + 5) U ≤
          ∑ j ∈ Finset.Ico (U.lev - 1) (k + 5), mom9G p.S (mom9Frame p.S hL) ω j U) :=
  (forConstructionsK_cShell_ge (d := d) 0).mono fun p _ _ _ _ _ _ k =>
    ⟨fun hL ω hω i _ U hU hn j _ =>
      mom8_overlap (by omega) (mom9Frame p.S hL) p.S hω i j U hU (by omega),
     fun hL ω hω U h1 h2 hn =>
      mom8_triangle (by omega) (mom9Frame p.S hL) p.S hω (k + 5) U (by omega) (by omega)⟩

/-- E, F and G together. -/
theorem momFinal_norms (hd : 3 ≤ d) {CS : ℝ} (hCS : 1 ≤ CS) :
    ForConstructionsK fun p _ (_ : Type) _ _ _ => Monotone (mom7Mu p.S CS) ∧ ∀ k : ℕ,
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω →
        ∀ i < k + 1, ∀ U : LCube d, U.lev = i + 1 → 20 ≤ U.n → ∀ j ∈ Finset.Ico i (k + 5),
          (∑ u ∈ cellsIn (5 / 2) U,
              mom9G p.S (mom9Frame p.S hL) ω j ((mom9Frame p.S hL).cellCube i u) ^
                (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
            2 * (U.n : ℝ) ^ (1 / 2 : ℝ) * mom9G p.S (mom9Frame p.S hL) ω j U) ∧
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω →
        ∀ U : LCube d, 1 ≤ U.lev → U.lev ≤ k + 1 → 20 ≤ U.n →
        mom9Dbeta p.S (mom9Frame p.S hL) ω (k + 5) U ≤
          ∑ j ∈ Finset.Ico (U.lev - 1) (k + 5), mom9G p.S (mom9Frame p.S hL) ω j U) :=
  (momFinal_EF hd).and_scales (fun _ _ S => Monotone (mom7Mu S CS))
    (fun K _ hα => momFinal_mu_monotone hd hCS K hα)

end IsotropicDrift.MomentsFinal

end
