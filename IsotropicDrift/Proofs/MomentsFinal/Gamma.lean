/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Chain
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.Moments8.Summands

/-!
# The `Γ₁` sizes of the drift summands under the construction prefix (Section 14)

`momFinal_gamma`: for `C_S ≥ 1` there is `C_σ > 0` such that, for every `C_T`, the `Γ₁` bounds of
`mom8_summands_gamma` hold for every record `Π` of every date `k` and every cube `z`, under
`ForConstructionsK`. No run is involved: the bounds depend on the environment alone.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.MomentsFinal

open IsotropicDrift.Construction IsotropicDrift.Moments7 IsotropicDrift.Moments8

variable {d : ℕ}

/-- **The `Γ₁` bounds of the drift summands**, for all dates and records. -/
theorem momFinal_gamma (hd : 3 ≤ d) {CS : ℝ} (hCS : 1 ≤ CS) :
    ∃ Cσ : ℝ, 0 < Cσ ∧ ∀ CT : ℝ,
      ForConstructionsK fun p _ (_ : Type) _ P X => ∀ (k : ℕ) (z : Fin d → ℤ),
        ∀ rec : Mom7Rec p k z,
          (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i,
            IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftCell p.S CS CT i U (X ω)))
              (mom7Sigma p.S Cσ p.η i)) ∧
          (∀ u ∈ mom7Cubes rec 0,
            IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftBase p.S CS u (X ω)))
              (mom7Sigma p.S Cσ p.η 0)) ∧
          (∀ j ∈ Finset.Icc k (k + 4),
            IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftRoot p.S CS CT rec j (X ω)))
              (mom7Sigma p.S Cσ p.η (k + 1))) := by
  obtain ⟨Cσ, hCσ, hsum⟩ := mom8_summands_gamma (d := d) hd hCS
  refine ⟨Cσ, hCσ, fun CT κ => ?_⟩
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) (forConstructionsK_cShell_ge (d := d) 0 κ)
  obtain ⟨N, hN⟩ := hsum K α hα CT
  have e1 := h α hα hαd
  unfold EventuallyScales at e1 ⊢
  filter_upwards [e1, eventually_ge_atTop N] with m a1 hm
  filter_upwards [a1, self_mem_nhdsWithin] with η b1 (hη : 0 < η)
  intro S hS Lam hL1 hL2 Ω _ P _ a bs e1' e2 e3 e4 e5 kit hkit k z rec
  obtain ⟨hcell, hbase, hroot⟩ := hN S (hS ▸ hm) η hη Ω P a bs e1' e4
  refine ⟨fun i hi _ U _ => hcell i hi U, fun u _ => hbase u, fun j hj => ?_⟩
  have htop : 2 * rec.1.1.2 + 1 ≤ mom7L S k :=
    ((mom7_mem_topSet (hierarchy_radius_pos S k)).1 rec.1.2).2.2
  exact hroot k _ rec htop j (Finset.mem_Icc.1 hj).1

end IsotropicDrift.MomentsFinal

end
