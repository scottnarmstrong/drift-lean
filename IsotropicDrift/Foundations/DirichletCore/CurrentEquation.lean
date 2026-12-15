/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.DirichletCore.Current
import IsotropicDrift.Foundations.DirichletCore.SamplingGeometry

/-!
# Current equation of the drift-free Dirichlet solution

The paper, Section 15, using
Section 11 and Section 8.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

/-- The current representative of the drift-free Dirichlet solution has the same
source as the original flux, against every zero-boundary Sobolev test.
The base threshold depends only on the dimensional parameters and α. -/
theorem exists_constitutiveQhat_dirichlet_threshold (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    (hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ m₀ : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α → m₀ ≤ p.S.mBase →
      ∀ (N : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S N H →
      ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U →
      ∀ (κ : KitConstants d) (kit : Kit d), FlatSpec κ kit.currentRep →
      ∀ (c : Vec d → Mat d) (k M : ℝ), RoughDrift.IsBoundedCoercive c U k M →
      ∀ (F G V : Vec d → ℝ) (DG DV : Vec d → Vec d),
        MemLp F 2 (volume.restrict U) →
        IsDirichletSolution U c 0 F G DG V DV →
        let qhat := constitutiveQhat kit H U (fun x => matVecMul (c x) (DV x)) F
        MemVectorL2On U qhat ∧
          ∀ t : H10Function U, (∫ x in U, vecDot (qhat x) (t.grad x)) = ∫ x in U, F x * t x := by
  obtain ⟨m₀, hm₀⟩ := exists_flatHyp_threshold hd hα hSep
  refine ⟨m₀, ?_⟩
  intro p hK hA hm N H hH U hU hUb κ kit hf c k M hc F G V DG DV hF hV
  obtain ⟨_, _, _, _, hDV, _, _, heq⟩ := hV
  refine constitutiveQhat_weak_equation hH hU hUb hf (hc.memVectorL2On_matVecMul hDV)
    hF (fun t => ?_) (hm₀ p hK hA hm N H hH U hUb)
  simpa only [Pi.zero_apply, add_zero] using (heq t).2.2

end IsotropicDrift.Foundations.DirichletCore
