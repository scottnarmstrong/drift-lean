/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.UpdateStage3.EnergySolve
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Foundations.RoughGradient.Embedding

/-!
# From the `ENNReal` norm bounds of Stage 2 and the fill to squared integrals

* `stage3_local_l2`: `‖1_{ℝ^d ∖ E₀} e‖_{L²(U)} ≤ ε` bounds `∫_S |e|²` for `S ⊆ U ∖ E₀`
  (e.upd.local, Section 11);
* `stage3_fill_real`: `‖∇ṽ‖_{L²(U)} ≤ C_f ‖∇v‖_{L²(U∖K)}` as a bound of square roots.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **e.upd.local as a bound of a squared integral.** -/
theorem stage3_local_l2 {U E0 S : Set (Vec d)} (hS : MeasurableSet S)
    (hSU : S ⊆ U) (hSE : Disjoint S E0) (hE0 : MeasurableSet E0) {e : Vec d → Vec d}
    (he : VecMemLp 2 U e) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hloc : vecLpNorm 2 U (vecIndicator E0ᶜ e) ≤ ENNReal.ofReal ε) :
    ∫ x in S, vecNormSq (e x) ≤ ε ^ 2 := by
  have hmem : VecMemLp 2 U (vecIndicator E0ᶜ e) := by
    intro i
    have h := (he i).indicator hE0.compl
    refine h.ae_eq (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ E0ᶜ
    · simp [vecIndicator, hx]
    · simp [vecIndicator, hx]
  have hsq := stage3_vecLpNorm_sq hmem
  have h1 : (vecLpNorm 2 U (vecIndicator E0ᶜ e)).toReal ≤ ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hloc
    rwa [ENNReal.toReal_ofReal hε0] at this
  have h2 : ∫ x in S, vecNormSq (e x) = ∫ x in S, vecNormSq (vecIndicator E0ᶜ e x) := by
    refine setIntegral_congr_fun hS fun x hx => ?_
    have : x ∈ E0ᶜ := fun h => (Set.disjoint_left.mp hSE) hx h
    simp [vecIndicator, this]
  have h3 : ∫ x in S, vecNormSq (vecIndicator E0ᶜ e x) ≤ ∫ x in U, vecNormSq (vecIndicator E0ᶜ e x) :=
    setIntegral_mono_set (stage3_integrableOn_vecNormSq hmem)
      (ae_of_all _ fun x => vecNormSq_nonneg _) (ae_of_all _ hSU)
  rw [h2]
  refine h3.trans ?_
  rw [← hsq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2

/-- **The fill bound as a bound of square roots**:
`‖∇ṽ‖_{L²(U)} ≤ C_f ‖∇v‖_{L²(U∖K)}` for `L²` fields. -/
theorem stage3_fill_real {U K : Set (Vec d)} {Dvt g : Vec d → Vec d} {Cf : ℝ}
    (hDvt : VecMemLp 2 U Dvt) (hg : VecMemLp 2 (U \ K) g) (hCf : 0 ≤ Cf)
    (h : vecLpNorm 2 U Dvt ≤ ENNReal.ofReal Cf * vecLpNorm 2 (U \ K) g) :
    Real.sqrt (∫ x in U, vecNormSq (Dvt x)) ≤ Cf * Real.sqrt (∫ x in U \ K, vecNormSq (g x)) := by
  have h1 := stage3_vecLpNorm_sq hDvt
  have h2 := stage3_vecLpNorm_sq hg
  have hfin : vecLpNorm 2 (U \ K) g ≠ ⊤ :=
    (IsotropicDrift.Foundations.RoughGradient.memLp_vecEuclideanNorm hg).ne
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCf] at h3
  rw [← h1, ← h2, Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg]
  exact h3

end IsotropicDrift.UpdateStage3
