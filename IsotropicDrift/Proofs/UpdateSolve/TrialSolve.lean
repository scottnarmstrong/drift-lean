/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.UpdateSolve.Unique
import IsotropicDrift.Proofs.UpdateSolve.Regularity
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateSolve.CloseOffMask
import IsotropicDrift.Proofs.UpdateSolve.CloseOnMask
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# Well-posedness of `d.update`, part 1: the trial solves (Section 11)

For each `ν`, `z`: the weak Dirichlet problem `-∇·(a_n^{Z,t} ∇φ*_z + f_ν) = 0` in
`B_{6S}(z)`, `φ*_z ∈ H¹₀`, has a solution, unique up to almost-everywhere equality, and
`∇φ*_z ∈ L^{2d}` on compact subsets of the ball if `f_ν ∈ L^{2d}_loc`.
-/

public section

open MeasureTheory Filter Topology
open PDE IsotropicDrift.Foundations IsotropicDrift.Foundations.RoughDrift
open scoped Matrix ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem aestronglyMeasurable_mat {μ : Measure (Vec d)} {A : Vec d → Mat d}
    (h : ∀ i j, AEStronglyMeasurable (fun x => A x i j) μ) : AEStronglyMeasurable A μ := by
  have : AEStronglyMeasurable (fun x => (fun i j => A x i j : Fin d → Fin d → ℝ)) μ :=
    aestronglyMeasurable_iff_aemeasurable.mpr
      (aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (h i j).aemeasurable)
  exact this

private theorem euclideanBall_subset_of_le (x : Vec d) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    euclideanBall x r ⊆ euclideanBall x R := by
  rw [← HarnackCore.eBall_eq_euclideanBall x hr,
    ← HarnackCore.eBall_eq_euclideanBall x (hr.trans_le hrR)]
  exact HarnackCore.eBall_mono_radius x hrR

/-- **Well-posedness of `d.update`, the trial solves** (Section 11). The constant `c₂` is that of
`l.rough`(ii); `p.K.cEff ≤ c₂ / 4` (Definition `d.parameters`). For `f ∈ L^{2d}_loc` and a
bounded open `B` (here `B = B_{6S}(z)`), the weak Dirichlet problem `-∇·(a_n^{Z,t}∇φ + f) = 0`,
`φ ∈ H¹₀(B)`, has a solution with `∇φ ∈ L^{2d}` on compact subsets of `B`, and any two solutions
agree almost everywhere (value and gradient).

Hypotheses: `𝒮(n)`(H3) (`ρ_n, h_n` continuous (`IsRepresentative`), `ρ_n > 0`, `h_n` skew, the
bound off the removed set, `|σ_n - 1| ≤ 2c_eff`), the realization (`λ = 1`, `Λ ≤ 1 + c₀`),
`𝒰_n ⊆ ⋃𝒟_n` (Section 7), and the mask facts used at Section 11: a hole meeting `𝒫_n^-` lies in it,
a hole missing it stays away from its closure, holes are locally finite. -/
theorem trial_solve_exists_unique_regular (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 2 ∧
    ∀ (p : ConstructionParams d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
      (ω : Realization d),
      4 * p.K.cEff ≤ c₂ →
      InRealizationSpace p.Lam ω → 1 ≤ p.Lam → p.Lam ≤ 1 + p.K.c0 →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      removedSet p n st.labels ⊆ holeUnion p st →
      (∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm) →
      LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) →
      (∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
        z ∉ closure D.carrier) →
      ∀ f : Vec d → Vec d, (∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f) →
      ∀ B : Set (Vec d), IsOpen B → Bornology.IsBounded B →
        (∃ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
          IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) f
            (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ ∧
          ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K dφ) ∧
        ∀ (φ φ' : Vec d → ℝ) (dφ dφ' : Vec d → Vec d),
          IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) f
            (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
          IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) f
            (fun _ => 0) (fun _ => 0) (fun _ => 0) φ' dφ' →
          φ =ᵐ[volume.restrict B] φ' ∧ dφ =ᵐ[volume.restrict B] dφ' := by
  classical
  obtain ⟨c₂, hc0, hc1, hreg⟩ := dirichlet_gradient_locally_Lp hd
  refine ⟨c₂, hc0, hc1, ?_⟩
  intro p n σ Pm st ω hcE hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hrem hG1 hG2 hG3 f hf B hBo hBb
  have hE := p.K.cEff_pos
  have hE1 := p.K.cEff_le
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, hE1]
  have hρc := hrep.1
  have hhc := hrep.2.1
  obtain ⟨μ, M, hμ, hA⟩ := trialCoeff_isBoundedCoercive hω hΛ1 hσpos hPm hρc hhc hρ hskew hBo hBb
  have hAm : AEStronglyMeasurable (fun x => (trialCoeff σ Pm st ω x).transpose)
      (volume.restrict B) :=
    aestronglyMeasurable_mat fun i j => by
      have := (trialCoeff_entry_aestronglyMeasurable (σ := σ) hω hPm hρc hhc j i).mono_measure
        (Measure.restrict_le_self (μ := volume) (s := B))
      simpa [Matrix.transpose_apply] using this
  have hfin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  have hF2 : MemVectorL2On B f := fun i =>
    ((hf _ hBb.isCompact_closure i).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)).mono_exponent
        (by exact_mod_cast (by omega : 2 ≤ 2 * d))
  obtain ⟨u, Du, hsol⟩ := exists_isDirichletSolution_zero hd hBo hBb hμ hA hF2
  refine ⟨⟨u, Du, hsol, ?_⟩, fun φ φ' dφ dφ' h h' =>
    isDirichletSolution_zero_unique hd hBo hBb hμ hA hAm hF2 h h'⟩
  refine hreg hBo hAm hsol hF2 hf ?_
  intro x hxB
  obtain ⟨rB, hrB, hrBsub⟩ := exists_euclideanBall_subset (hBo.mem_nhds hxB)
  by_cases hx : x ∈ closure Pm
  · obtain ⟨r, hr, hcl⟩ := close_of_mem_closure (σ := σ) (st := st) (ω := ω) (c₂ := c₂)
      (by omega) hcE hω hΛ1 hΛ hσ hρ hskew hH3 hrem hG1 hG2 hG3 hx
    refine ⟨min r rB, σ, lt_min hr hrB, hσpos, ?_, 0, by simp, ?_⟩
    · exact (euclideanBall_subset_of_le x (lt_min hr hrB) (min_le_right _ _)).trans hrBsub
    · exact ae_restrict_of_ae_restrict_of_subset
        (euclideanBall_subset_of_le x (lt_min hr hrB) (min_le_left _ _)) hcl
  · obtain ⟨r, hr, κ, hκ, k, hk, hcl⟩ := close_of_notMem_closure (σ := σ) (c₂ := c₂) hc0 hc1 hcE
      hω hΛ1 hΛ hρc hhc hρ hskew hx
    refine ⟨min r rB, κ, lt_min hr hrB, hκ, ?_, k, hk, ?_⟩
    · exact (euclideanBall_subset_of_le x (lt_min hr hrB) (min_le_right _ _)).trans hrBsub
    · exact ae_restrict_of_ae_restrict_of_subset
        (euclideanBall_subset_of_le x (lt_min hr hrB) (min_le_left _ _)) hcl

/-- The substep scale `s_ν` is positive. -/
theorem substepScale_pos (p : ConstructionParams d) (n ν : ℕ) : 0 < substepScale p n ν := by
  unfold substepScale ScaleParameters.r
  positivity

/-- **Well-posedness of `d.update`, part 1, in the form of `IsUpdateData` (i)** (Section 11):
for `B = B_{6S}(z)`, `S = s_{ν+1}`, and `f = f_ν ∈ L^{2d}_loc`, the trial solves exist with
`∇φ*_z ∈ L^{2d}` on compact subsets of `B`, and are unique up to almost-everywhere equality.
The hypotheses are those of `trial_solve_exists_unique_regular`. -/
theorem trial_solve_substep (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 2 ∧
    ∀ (p : ConstructionParams d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
      (ω : Realization d),
      4 * p.K.cEff ≤ c₂ →
      InRealizationSpace p.Lam ω → 1 ≤ p.Lam → p.Lam ≤ 1 + p.K.c0 →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      removedSet p n st.labels ⊆ holeUnion p st →
      (∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm) →
      LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) →
      (∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
        z ∉ closure D.carrier) →
      ∀ (f : Vec d → Vec d), (∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f) →
      ∀ (ν : ℕ) (z : Fin d → ℤ),
        let B := eBall (latticePoint z) (6 * substepScale p n (ν + 1))
        (∃ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
          IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) f
            (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ ∧
          ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K dφ) ∧
        ∀ (φ φ' : Vec d → ℝ) (dφ dφ' : Vec d → Vec d),
          IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) f
            (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
          IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) f
            (fun _ => 0) (fun _ => 0) (fun _ => 0) φ' dφ' →
          φ =ᵐ[volume.restrict B] φ' ∧ dφ =ᵐ[volume.restrict B] dφ' := by
  obtain ⟨c₂, h0, h1, H⟩ := trial_solve_exists_unique_regular hd
  refine ⟨c₂, h0, h1, ?_⟩
  intro p n σ Pm st ω hcE hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hrem hG1 hG2 hG3 f hf ν z
  have hpos : 0 < 6 * substepScale p n (ν + 1) := by
    have := substepScale_pos p n (ν + 1)
    positivity
  have hBb : Bornology.IsBounded (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
    have := (HarnackCore.eBall_closure_compact (latticePoint z) hpos).isBounded
    exact this.subset subset_closure
  exact H p n σ Pm st ω hcE hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hrem hG1 hG2 hG3 f hf _
    (HarnackCore.isOpen_eBall _ hpos) hBb

end IsotropicDrift.Construction

end
