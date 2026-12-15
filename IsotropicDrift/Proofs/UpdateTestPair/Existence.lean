/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Proofs.UpdateTestPair.Dirichlet
import IsotropicDrift.Proofs.UpdateTestPair.Vtilde
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Existence of `Ψ ∈ H¹₀(U)` with `-∇·𝐀(Ṽ + ∇Ψ) = a` (Section 11)

With `𝐀 = a_n^Z` (the trial coefficient) bounded and coercive on the ball `U = B_{6S}(z₀)`
(by `(H3)`, as in the trial solves), `Ṽ ∈ L^∞(U)` and `a ∈ L^{2d}(U) ⊆ L²(U)`, Lax–Milgram
gives a solution of the zero-trace problem with flux `𝐀Ṽ` and source `a`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

/-- **Existence of `Ψ`** (Section 11): for a test pair `(a, 𝐕)`, the problem
`-∇·𝐀(Ṽ + ∇Ψ) = a`, `Ψ ∈ H¹₀(U)`, `U = B_{6S}(z₀)`, `𝐀 = a_n^Z`, has a solution. The hypotheses
on the stage and the realization are those of the trial solves (`(H3)`: continuous `ρ_n > 0`,
continuous skew `h_n`, `λ = 1 ≤ Λ`, `σ_n > 0`, measurable mask). -/
theorem testPair_exists_Psi (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (σ : ℝ)
      (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (S C : ℝ) (z₀ : Fin d → ℤ)
      (dlam : Label d → Vec d → Vec d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      IsAdmissibleHierarchy T n st.labels → InRealizationSpace p.Lam ω → 1 ≤ p.Lam →
      0 < σ → MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dlam i)) →
      ∀ tp : TestPair p st σ S C z₀,
        ∃ (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d),
          IsDirichletSolution (eBall (latticePoint z₀) (6 * S)) (trialCoeff σ Pm st ω)
            (fun x => matVecMul (trialCoeff σ Pm st ω x) (testVtilde p st S z₀ dlam tp.V x))
            tp.a (fun _ => 0) (fun _ => 0) Ψ DΨ := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (updRes_geometry hd)
    (piAnn_continuous_and_bounds hd))
  intro K α T ⟨hgeo, hPi⟩ E η Λ n σ Pm st ω S C z₀ dlam
  dsimp only
  intro hH hω hΛ hσ hPm hrep hρ hskew hdlam tp
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hG : UpdResGeom p n st := hgeo E η Λ n st hH
  have hBo := testPair_isOpen_eBall (latticePoint z₀) (6 * S)
  have hBb := testPair_isBounded_eBall (latticePoint z₀) (6 * S)
  obtain ⟨μ, M, hμ, hT⟩ := trialCoeff_isBoundedCoercive (p := p) (σ := σ) (Pm := Pm) (st := st) hω hΛ hσ hPm hrep.1 hrep.2.1
    hρ hskew hBo hBb
  have hA := testPair_isBoundedCoercive_of_transpose hT
  have hV : Continuous tp.V := tp.V_contDiff.continuous
  have hfin := hG.index_finite S z₀
  have hVt : MemVectorL2On (eBall (latticePoint z₀) (6 * S))
      (testVtilde p st S z₀ dlam tp.V) :=
    testPair_memVectorL2_of_memLp (a := ⊤) le_top fun j =>
      testVtilde_memLp_top hBb hBo.measurableSet hV (hPi n st hH p).1 hfin
        (fun i hi => (hdlam i hi.1).1) j
  have ha : MemLp tp.a 2 (volume.restrict (eBall (latticePoint z₀) (6 * S))) := by
    have := testPair_finite_restrict_eBall (latticePoint z₀) (6 * S)
    exact tp.a_memLp.mono_exponent (by exact_mod_cast (show 2 ≤ 2 * d by omega))
  exact testPair_exists_isDirichletSolution hd hBo hBb hμ hA
    (hA.memVectorL2On_matVecMul hVt) ha

end IsotropicDrift.Construction

end
