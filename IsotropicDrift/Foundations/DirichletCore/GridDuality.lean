/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.RetainedCover
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.DirichletCore.DualNorm
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Poisson comparison in the constitutive translated grid

The paper, Section 15.
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

/-- The estimate from Section 15 before substituting the stage bounds.
The signed means are exactly the finitely supported sum in ConstitutiveConcl.
The exceptional factor is written as the volume to the power 1/d. -/
theorem exists_poisson_grid_comparison_norm_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (y₀ : Fin d → ℤ) {R l ρ σ : ℝ},
      0 < l → 3 * l ≤ R → Real.sqrt d * l < ρ → 1 / 2 ≤ σ → σ ≤ 2 →
      ∀ centers : Finset (Vec d),
      let U := cube z R
      let E := {x ∈ U | l < Metric.infDist x (frontier U)}
      let B₁ := ⋃ c ∈ centers, eBall c ρ
      let B₂ := U ∩ ⋃ c ∈ centers, eBall c (2 * ρ)
      let Q := fun k : Fin d → ℤ => cube (latticePoint y₀ + l • latticePoint k) l
      let I := {k | Q k ⊆ U ∧ Disjoint (Q k) (U ∩ closure B₁) ∧
        ∀ x ∈ Q k, ∀ b ∈ frontier U, 2 * l ≤ dist x b}
      ∀ {F : Vec d → ℝ}, MemLp F 2 (volume.restrict U) →
      ∀ {q : Vec d → Vec d}, MemVectorL2On U q →
      (∀ t : H10Function U, (∫ x in U, vecDot (q x) (t.grad x)) = ∫ x in U, F x * t x) →
      ∀ (Vflat w : H1Function U),
      (∀ t : H10Function U,
        σ * (∫ x in U, vecDot (w.grad x) (t.grad x)) = ∫ x in U, F x * t x) →
      (∃ t : H10Function U,
        t.toFun =ᵐ[volume.restrict U] (fun x => Vflat.toFun x - w.toFun x) ∧
        t.grad =ᵐ[volume.restrict U] (fun x => Vflat.grad x - w.grad x)) →
      let J := fun x => σ • Vflat.grad x - q x
      Real.sqrt (∫ x in U, (Vflat.toFun x - w.toFun x) ^ 2) ≤ C *
        (R * Real.sqrt (∑ᶠ i ∈ I, l ^ d * vecNormSq (⨍ x in Q i, q x - σ • Vflat.grad x)) +
          (Real.sqrt (l * R) + (volume B₂).toReal ^ (1 / (d : ℝ))) *
            Real.sqrt (∫ x in E, vecNormSq (J x)) +
          Real.sqrt (l * R) *
            (Real.sqrt (∫ x in U, vecNormSq (Vflat.grad x)) +
              l * Real.sqrt (∫ x in U, F x ^ 2))) := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, hC, h⟩ := exists_poisson_comparison_norm_le d hd
  refine ⟨C, hC, ?_⟩
  intro z y₀ R l ρ σ hl hlR hlρ hσ hσ₂ centers U E B₁ B₂ Q I F hF q hq heq Vf w hw ht J
  have hU : IsOpen U := PoincareForms.isOpen_cube z R
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube z R).isBoundedDomain.isBounded
  have hUf : U ≠ univ := by
    intro he
    have hh : (fun i => z i + R / 2) ∈ U := he.symm ▸ mem_univ _
    let i : Fin d := ⟨0, by omega⟩
    exact (lt_irrefl _) ((hh i (mem_univ _)).2)
  have hI : I.Finite := (finite_lattice_grid_subset y₀ hl hUb).subset fun _ hk => hk.1
  let : Fintype I := hI.fintype
  let zs := fun k : I => latticePoint y₀ + l • latticePoint k.1
  have hdisj : Pairwise (Disjoint on fun (k : I) => cube (zs k) l) :=
    fun i j hij => pairwise_disjoint_lattice_grid y₀ hl (Subtype.val_injective.ne hij)
  have hdepth (i : I) (x : Vec d) (hx : x ∈ Q i.1) :
      x ∈ U ∧ 2 * l ≤ Metric.infDist x (frontier U) := by
    have hxU := i.2.1 hx
    obtain ⟨b, hb, _⟩ := exists_mem_frontier_infDist_compl_eq_dist hxU hUf
    exact ⟨hxU, (Metric.le_infDist ⟨b, hb⟩).mpr (fun _ hy => i.2.2.2 x hx _ hy)⟩
  have hB₂ : MeasurableSet B₂ := hU.measurableSet.inter
    (isOpen_biUnion fun c (_ : c ∈ centers) => isOpen_eBall c _).measurableSet
  have hB₂U : B₂ ⊆ U := inter_subset_left
  let A := ⋃ i : I, Q i.1
  have hA : MeasurableSet A := MeasurableSet.iUnion fun i =>
    (PoincareForms.isOpen_cube (zs i) l).measurableSet
  have hE : MeasurableSet E := hU.measurableSet.inter
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt (frontier U))).measurableSet
  have hcover : ∀ᵐ x ∂volume.restrict (E \ A), x ∈ Strips.cubeBoundaryStrip z R (3 * l) ∪ B₂ := by
    filter_upwards [ae_restrict_mem (hE.diff hA),
      ae_restrict_of_ae (ae_mem_retained_of_not_strip_or_cover y₀ z R hl hlρ centers)]
      with x hx hret
    by_cases hS : x ∈ Strips.cubeBoundaryStrip z R (3 * l)
    · exact Or.inl hS
    · by_contra hb
      have hb₂ : x ∉ ⋃ c ∈ centers, eBall c (2 * ρ) := fun hmem => hb (Or.inr ⟨hx.1.1, hmem⟩)
      obtain ⟨i, hi, hqu, hqB, hqd⟩ := hret hx.1.1 hS hb₂
      exact hx.2 (mem_iUnion.mpr ⟨⟨i, hqu, hqB, hqd⟩, hi⟩)
  have hh := h z hl hlR hσ hσ₂ zs hdisj hdepth hB₂ hB₂U hcover hF hq heq Vf w hw ht
  have hmean (i : I) :
      vecNormSq (⨍ x in Q i.1, J x) = vecNormSq (⨍ x in Q i.1, q x - σ • Vf.grad x) := by
    have he : J = fun x => -(q x - σ • Vf.grad x) := by
      funext x j
      exact (neg_sub _ _).symm
    rw [he, show (fun x => -(q x - σ • Vf.grad x)) = -(fun x => q x - σ • Vf.grad x) from rfl,
      average_neg, vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq]
    simp only [Pi.neg_apply, neg_sq]
  have hsum : (∑ i : I, l ^ d * vecNormSq (⨍ x in Q i.1, J x)) =
      ∑ᶠ i ∈ I, l ^ d * vecNormSq (⨍ x in Q i, q x - σ • Vf.grad x) := by
    simp only [hmean]
    rw [finsum_mem_eq_finite_toFinset_sum _ hI]
    exact (Finset.sum_subtype hI.toFinset (fun _ => hI.mem_toFinset)
      (fun i => l ^ d * vecNormSq (⨍ x in Q i, q x - σ • Vf.grad x))).symm
  change _ ≤ C * (R * Real.sqrt (∑ i : I, l ^ d * vecNormSq (⨍ x in Q i.1, J x)) + _ + _) at hh
  rwa [hsum] at hh

end IsotropicDrift.Foundations.DirichletCore
