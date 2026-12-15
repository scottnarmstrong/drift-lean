/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Proofs.UpdateResidual.Geometry

/-!
# `Ṽ = 0` on `𝒦_n` (Section 11)

`Π = 0` on the closure of the old obstacle `𝒦_n` and every `∇λ_i` vanishes off `A_i ∖ K`, so
`Ṽ = Π𝐕 - Σ_i [𝐕(p_i)·(y - x̄_i)]∇λ_i` vanishes (almost everywhere, since `∇λ_i` is a weak
gradient) on `K = closure 𝒦_n`; this is why the problem for `Ψ` is posed with data supported off
the obstacle.
-/

public section

open Set Filter MeasureTheory

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **`Ṽ = 0` on `𝒦_n`** (Section 11): almost everywhere on the closed old obstacle
`K = closure 𝒦_n` (hence on `𝒦_n`). -/
theorem testVtilde_eq_zero_on_obstacle (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (st : State d), IsAdmissibleHierarchy T n st.labels →
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      ∀ (S : ℝ) (z₀ : Fin d → ℤ) (dlam : Label d → Vec d → Vec d) (V : Vec d → Vec d),
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dlam i)) →
      ∀ᵐ x ∂volume, x ∈ closure (oldObstacle p st.labels) →
        testVtilde p st S z₀ dlam V x = 0 := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (updRes_geometry hd)
    (ForHierarchyScales.and (piAnn_continuous_and_bounds hd)
      (dlam_eq_zero_off_clearing_exterior hd)))
  intro K α T ⟨hgeo, hPi, hSupport⟩ E η Λ n st hH
  dsimp only
  intro S z₀ dlam V hdlam
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hG : UpdResGeom p n st := hgeo E η Λ n st hH
  have hall : ∀ᵐ x ∂volume, ∀ i ∈ annIndex p st S z₀,
      x ∉ clearA i.center i.radius \ obstacleSet (oldBalls p st.labels) → dlam i x = 0 := by
    refine (eventually_all_finite (hG.index_finite S z₀)).mpr fun i hi => ?_
    exact hSupport n st hH p i hi.1 (hG.root i hi.1).1 (dlam i) (hdlam i hi.1).1 (hdlam i hi.1).2
  filter_upwards [hall] with x hx hxK
  have hxO : x ∈ obstacleSet (oldBalls p st.labels) := by
    rw [obstacleSet_oldBalls]
    exact hxK
  have hPi0 : piAnn p st x = 0 := (hPi n st hH p).2.2 x (fun h => h hxK)
  have hsum : ∑ᶠ i ∈ annIndex p st S z₀,
      vecDot (V i.center) (x - annMean p st i) • dlam i x = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun i hi => ?_
    rw [hx i hi (fun h => h.2 hxO), smul_zero]
  change piAnn p st x • V x - ∑ᶠ i ∈ annIndex p st S z₀,
    vecDot (V i.center) (x - annMean p st i) • dlam i x = 0
  rw [hPi0, zero_smul, hsum, sub_zero]

end IsotropicDrift.Construction

end
