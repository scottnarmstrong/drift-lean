/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Proofs.UpdateTestPair.AffinePairing
import IsotropicDrift.Proofs.UpdateTestPair.Vtilde
import IsotropicDrift.Proofs.UpdateTestPair.Pointwise

/-!
# The terms of one annulus `i ∈ I_{z₀}` in the vector identity (Section 11)

For the datum `g = ∇λ_i·𝐪*` of the lift `𝐰*_i = L_{A_i} g` and `ℓ_i(y) = 𝐕(p_i)·(y - x̄_i)`:
`ℓ_i g`, `c·𝐰*_i` and `𝐕·𝐰*_i` are integrable on `U ⊇ B_{4S}(z₀)` and
`∫_U 𝐕(p_i)·𝐰*_i = ∫_U ℓ_i g`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The terms of one annulus. `U` is any measurable bounded set containing `B_{4S}(z₀) ⊇ A ∪ A⁺`. -/
theorem testPair_annulus_terms (hd : 3 ≤ d) (κ : KitConstants d) (p : ConstructionParams d)
    (kit : Kit d) (n : ℕ) (st : State d) (i : Label d) {z₀ : Fin d → ℤ} {S : ℝ}
    (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p)
    (hFixed : IsFixedObstacleBalls p n (oldBalls p st.labels))
    (hClear : ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation)
    (dlam : Label d → Vec d → Vec d) (q : Vec d → Vec d) (V : Vec d → Vec d)
    (hV : Continuous V) (hdl : VecMemLp ⊤ univ (dlam i))
    (hq : VecMemLp (2 * d : ℕ) (eBall (latticePoint z₀) (4 * S)) q)
    (hdom : ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
      (fun x => vecDot (dlam i x) (q x)))
    (hg0 : ∀ᵐ x ∂volume, x ∉ clearA i.center i.radius \ obstacleSet (oldBalls p st.labels) →
      vecDot (dlam i x) (q x) = 0)
    (hA : clearA i.center i.radius ⊆ eBall (latticePoint z₀) (4 * S))
    (hAp : clearAplus i.center i.radius ⊆ eBall (latticePoint z₀) (4 * S))
    {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hU4 : eBall (latticePoint z₀) (4 * S) ⊆ U) :
    let w := kit.lift (oldBalls p st.labels) i.center i.radius i.generation
      (fun y => vecDot (dlam i y) (q y))
    let ℓ : Vec d → ℝ := fun y => vecDot (V i.center) (y - annMean p st i)
    IntegrableOn (fun x => ℓ x * vecDot (dlam i x) (q x)) U ∧
    IntegrableOn (fun x => vecDot (V i.center) (w x)) U ∧
    IntegrableOn (fun x => vecDot (V x) (w x)) U ∧
    (∫ x in U, vecDot (V i.center) (w x)) = ∫ x in U, ℓ x * vecDot (dlam i x) (q x) := by
  intro w ℓ
  have hB4m : MeasurableSet (eBall (latticePoint z₀) (4 * S)) :=
    (testPair_isOpen_eBall _ _).measurableSet
  have hB4b := testPair_isBounded_eBall (latticePoint z₀) (4 * S)
  have hUm := hUo.measurableSet
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (eBall (latticePoint z₀) (4 * S))) :=
    testPair_finite_restrict_eBall _ _
  obtain ⟨hw4, hwK, ⟨C, _, hC, hwS⟩, hwtest, _⟩ :=
    (hKit hstand n _ hFixed _ _ _ hClear).1 _ hdom
  have hw4U : ∀ j, MemLp (fun x => w x j) (4 * d : ℕ) (volume.restrict U) := fun j =>
    (hw4 j).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
  have h1 : (1 : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ 4 * d)
  have h1' : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ 2 * d)
  have hcontℓ : Continuous ℓ := by
    change Continuous fun y : Vec d => vecDot (V i.center) (y - annMean p st i)
    simp only [vecDot]
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_apply k).comp (continuous_id.sub continuous_const))
  -- `c·𝐰` for a constant vector
  have hconst (c : Vec d) : IntegrableOn (fun x => vecDot c (w x)) U := by
    simp only [vecDot]
    exact integrable_finsetSum _ fun j _ => ((hw4U j).integrable h1).const_mul (c j)
  refine ⟨?_, hconst _, ?_, ?_⟩
  · -- `ℓ g` is integrable on `B_{4S}` and vanishes off `A ∖ K`
    refine testPair_integrableOn_of_ae_zero_off hB4m (t := U) ?_ ?_
    · filter_upwards [hg0] with x hx hxB
      rw [hx fun h => hxB (hA h.1), mul_zero]
    · have hℓ4 : MemLp ℓ ⊤ (volume.restrict (eBall (latticePoint z₀) (4 * S))) :=
        testPair_memLp_top_of_continuous hB4b hB4m hcontℓ
      have e : (fun x => ℓ x * vecDot (dlam i x) (q x)) =
          fun x => ∑ k, ℓ x * (dlam i x k * q x k) := by
        funext x
        simp only [vecDot, Finset.mul_sum]
      rw [e]
      refine integrable_finsetSum _ fun j _ => ?_
      have hdq : MemLp (fun x => dlam i x j * q x j) (2 * d : ℕ)
          (volume.restrict (eBall (latticePoint z₀) (4 * S))) :=
        ((hdl j).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)).mul (hq j)
      exact (hℓ4.mul hdq).integrable h1'
  · have hVU (j : Fin d) : MemLp (fun x => V x j) ⊤ (volume.restrict U) :=
      testPair_memLp_top_of_continuous hUb hUm ((continuous_apply j).comp hV)
    simp only [vecDot]
    refine integrable_finsetSum _ fun j _ => ?_
    have hVw : MemLp (fun x => V x j * w x j) (4 * d : ℕ) (volume.restrict U) :=
      (hVU j).mul (hw4U j)
    exact hVw.integrable h1
  · have hpair := testPair_lift_affine_pairing κ p kit n st i hKit hstand hFixed hClear hdom hg0
      hUo (hAp.trans hU4) (hA.trans hU4) (V i.center) (annMean p st i)
    rw [hpair]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

end IsotropicDrift.Construction

end
