/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdatePBound.ShellBound
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Foundations.UpdatePartition.CurrentK3
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.UpdatePBound.HoleCount165
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateResidual.Geometry

/-!
# The hierarchy-scale facts used for the bound of `P_{ν,D}` (Section 11)

One conjunction, valid at all large base scales for fixed constants: the bound
`S |𝐠_ν| ≤ C(1+n) M` (K3, Section 11), the geometry of the update, the shell bound off `𝒲_1`
(`shell_bound`), and the root radius `r_D = 3 C_rad r_β` of a hole.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The facts of the scale prefix needed for the bound of `P_{ν,D}`. -/
@[expose] def PScalesFacts (κ κ' : KitConstants d) (C₃ A : ℝ → ℝ) (K : DimensionalConstants d)
    (α : ℝ) (T : ScaleParameters K α) : Prop :=
  (∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
      (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
      (ν : Fin (nSub d)),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
      kit.mollifier = κ.mollifier →
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      1 ≤ Λ → Λ ≤ 1 + K.c0 → InRealizationSpace Λ ω →
      |σ - 1| ≤ 2 * K.cEff →
      (∀ x, 0 < st.fields.rho x) →
      (∀ᵐ x ∂volume, x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) * vecEuclideanNorm ξ) →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (6 * S)
        ContinuousOn (dat.phi ν z) B ∧
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) ∧
        IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z)) →
      IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) →
      (∀ x, matOpNorm (jjNu p kit dat n σ Pm st ω ν x) ≤ C₃ E.cCap * (1 + (n : ℝ)) * M) ∧
      ∀ᵐ x ∂volume, S * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤
        C₃ E.cCap * (1 + (n : ℝ)) * M) ∧
  (∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels →
      UpdResGeom (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n st) ∧
  ShellFacts κ κ' A K α T ∧
  (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy T n H → ∀ D ∈ holeSet H,
      ∃ β ∈ H, D.rootRadius = 3 * (cRad d * β.radius)) ∧
  (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy T n H →
      ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, D' ≠ D → holeRootGen H D' = holeRootGen H D →
        Disjoint (eBall D.rootCenter (1.65 * D.rootRadius))
          (eBall D'.rootCenter (1.65 * D'.rootRadius))) ∧
  (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy T n H →
      ∀ D ∈ holeSet H, holeRootGen H D ≤ n)

theorem pscales_exists (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ (κ' : KitConstants d) (C₃ A : ℝ → ℝ), (∀ a > 0, 0 ≤ C₃ a) ∧ (∀ a > 0, 0 ≤ A a) ∧
      ForHierarchyScales d (PScalesFacts κ κ' C₃ A) := by
  obtain ⟨C₃, hC₃, hK3⟩ := update_current_skew_gradient_bounds hd κ
  obtain ⟨κ', A, hA, hsh⟩ := shell_bound hd κ
  refine ⟨κ', C₃, A, hC₃, hA, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hK3 (ForHierarchyScales.and
    (updRes_geometry hd) (ForHierarchyScales.and hsh (ForHierarchyScales.and (hole_roots hd)
      (ForHierarchyScales.and (same_generation_balls_disjoint_165 hd) (holeRootGen_le hd))))))
  intro K α T ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, h2, h3, ?_, h5, h6⟩
  · intro E η Λ kit dat n σ Pm st ω ν
    dsimp only
    intro hmoll hlift hstand hH hΛ1 hΛ hω hσ hρ hH3 hdl hde hTrial hdiv
    exact (h1 E η Λ kit dat n σ Pm st ω ν hmoll hlift hstand hH hΛ1 hΛ hω hσ hρ hH3 hdl hde
      hTrial hdiv).2
  · intro n H hH D hD
    obtain ⟨⟨β, hβ, -, hR, -⟩, -⟩ := h4 n H hH D hD
    exact ⟨β, hβ, hR⟩

end IsotropicDrift.Construction

end
