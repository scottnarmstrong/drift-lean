/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.TrialValue
public import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# `p.update`, Step 2: `|ψ_ν| ≤ C_cap M` (Section 11)

By the cap test and the convex partition `e.upd.pou` (Section 11), `|𝒲φ_z| ≤ C_cap M` on
`supp η_z` (the annuli `A_i⁺` meeting it lie in `B_{2S}(z)`), hence `|ψ_ν| ≤ C_cap M`.
The bound holds almost everywhere: the trials `φ*_z` are only determined almost everywhere, and
the cap test controls their essential supremum.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem lamAnn_nonneg (p : ConstructionParams d) (st : State d) (i : Label d) (x : PDE.Vec d) :
    0 ≤ lamAnn p st i x :=
  mul_nonneg ((annularRamp_continuous_and_mem_Icc p st i).2 x).1
    (finprod_nonneg fun j => finprod_nonneg fun _ => finprod_nonneg fun _ =>
      sub_nonneg.mpr ((annularRamp_continuous_and_mem_Icc p st j).2 x).2)

/-- The convex combination `𝒲φ_z = Π φ_z + Σ_{i ∈ I_z} λ_i c_{zi}` obeys the bound of its
terms (Section 11). -/
theorem wPhi_abs_le (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ)
    (x : PDE.Vec d) {A : ℝ}
    (hφ : |trialPhi p dat n σ Pm st ω ν z x| ≤ A)
    (hmean : ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z, lamAnn p st i x ≠ 0 →
      |meanPhiAnn p dat n σ Pm st ω ν z i| ≤ A)
    (hfin : (annIndex p st (substepScale p n (ν + 1)) z).Finite)
    (hπ : 0 ≤ piAnn p st x)
    (hunity : piAnn p st x + ∑ᶠ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      lamAnn p st i x = 1) :
    |wPhi p dat n σ Pm st ω ν z x| ≤ A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hφ
  unfold wPhi
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hunity ⊢
  set I := hfin.toFinset
  have hterm : ∀ i ∈ I, |lamAnn p st i x * meanPhiAnn p dat n σ Pm st ω ν z i| ≤
      lamAnn p st i x * A := by
    intro i hi
    rw [abs_mul, abs_of_nonneg (lamAnn_nonneg p st i x)]
    by_cases h0 : lamAnn p st i x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hmean i (hfin.mem_toFinset.mp hi) h0)
        (lamAnn_nonneg p st i x)
  calc |piAnn p st x * trialPhi p dat n σ Pm st ω ν z x +
        ∑ i ∈ I, lamAnn p st i x * meanPhiAnn p dat n σ Pm st ω ν z i|
      ≤ |piAnn p st x * trialPhi p dat n σ Pm st ω ν z x| +
        |∑ i ∈ I, lamAnn p st i x * meanPhiAnn p dat n σ Pm st ω ν z i| := abs_add_le _ _
    _ ≤ piAnn p st x * A + ∑ i ∈ I, lamAnn p st i x * A := by
        refine add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
        rw [abs_mul, abs_of_nonneg hπ]
        exact mul_le_mul_of_nonneg_left hφ hπ
    _ = A := by
        rw [← Finset.sum_mul]
        calc _ = (piAnn p st x + ∑ i ∈ I, lamAnn p st i x) * A := by ring
          _ = A := by rw [hunity, one_mul]

/-- **`p.update`, Step 2, first bound** (Section 11): `|ψ_ν| ≤ C_cap M` almost everywhere, with
`M = L^{1/n_sub} ε_n L^{-5/4}`; the cap test is part of the definition of the trials, so only
admissibility of the hierarchy is used. -/
theorem psiNu_bound (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (dat : UpdateData d)
      (n : ℕ) (σ : ℝ) (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      IsAdmissibleHierarchy T n st.labels →
      ∀ᵐ x ∂volume, |psiNu p dat n σ Pm st ω ν x| ≤
        p.E.cCap * (T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))) := by
  obtain ⟨C, hC, hw⟩ := etaPart_weight_bounds hd
  apply ForHierarchyScales.mono (ForHierarchyScales.and (updRes_geometry hd)
    (ForHierarchyScales.and hw (ForHierarchyScales.and (piAnn_continuous_and_bounds hd)
      (update_partition_scale_margins hd))))
  intro K α T ⟨hgeo, hweights, hpi, hmargin⟩ E η Λ dat n σ Pm st ω ν
  dsimp only
  intro hH
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hG : UpdResGeom p n st := hgeo E η Λ n st hH
  set S := substepScale p n (ν + 1) with hSdef
  obtain ⟨hS1, hSr, hcap⟩ := hG.scale ν
  have hS : 0 < S := by linarith only [hS1]
  have hmarg := hmargin E η Λ n st hH ν
  have hcapeq : capThreshold p n =
      p.E.cCap * (T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))) := by
    unfold capThreshold
    ring
  rw [← hcapeq]
  set A := capThreshold p n with hAdef
  have hA : 0 ≤ A := capThreshold_nonneg p n
  have hae : ∀ᵐ x ∂volume, ∀ z : Fin d → ℤ, x ∈ eBall (latticePoint z) (2 * S) →
      |trialPhi p dat n σ Pm st ω ν z x| ≤ A := by
    refine ae_all_iff.mpr fun z => ?_
    exact (ae_restrict_iff' (Foundations.ConstitutiveCore.isOpen_eBall _ _).measurableSet).mp
      (trialPhi_ae_le p dat n σ Pm st ω ν z)
  filter_upwards [hae] with x hx
  obtain ⟨hηnn, hηsum⟩ : (∀ z, 0 ≤ etaPart st S z x) ∧
      ∑ᶠ z : Fin d → ℤ, etaPart st S z x = 1 :=
    ⟨fun z => etaPart_nonneg st S z x,
      (hweights n st S hH hSr hcap x).2⟩
  have hsuppfin : (Function.support fun z : Fin d → ℤ => etaPart st S z x).Finite := by
    by_contra hinf
    rw [finsum_of_infinite_support hinf] at hηsum
    exact zero_ne_one hηsum
  have hwP : ∀ z : Fin d → ℤ, etaPart st S z x ≠ 0 →
      |wPhi p dat n σ Pm st ω ν z x| ≤ A := by
    intro z hz
    have hxs : x ∈ eBall (latticePoint z) (1.02 * S) :=
      hG.eta_support ν z (subset_tsupport _ hz)
    have hx2 : x ∈ eBall (latticePoint z) (2 * S) := by
      have h : PDE.vecEuclideanNorm (x - latticePoint z) < 1.02 * S := hxs
      show PDE.vecEuclideanNorm (x - latticePoint z) < 2 * S
      linarith only [h, hS]
    have hx11 : x ∈ eBall (latticePoint z) (1.1 * S) := by
      have h : PDE.vecEuclideanNorm (x - latticePoint z) < 1.02 * S := hxs
      show PDE.vecEuclideanNorm (x - latticePoint z) < 1.1 * S
      linarith only [h, hS]
    have hmean : ∀ i ∈ annIndex p st S z, lamAnn p st i x ≠ 0 →
        |meanPhiAnn p dat n σ Pm st ω ν z i| ≤ A := by
      intro i hi hlam
      have hramp : annularRamp p st i x ≠ 0 := fun h0 => hlam (by rw [lamAnn, h0, zero_mul])
      have hxi : PDE.vecEuclideanNorm (x - i.center) < 1.39 * i.radius :=
        (hG.root i hi.1).2.2 (subset_tsupport _ hramp)
      have hrad : i.radius ≤ S / 1000 := (((hmarg.2.2.2 i hi.1).2.2).trans hmarg.2.1)
      apply meanPhiAnn_abs_le
      intro y hy
      have hy1 : PDE.vecEuclideanNorm (y - i.center) < 1.60 * i.radius := hy.1.2
      have hx1 : PDE.vecEuclideanNorm (x - latticePoint z) < 1.02 * S := hxs
      have h₁ := euclidean_dist_triangle y i.center (latticePoint z)
      have h₂ := euclidean_dist_triangle i.center x (latticePoint z)
      rw [PDE.vecEuclideanNorm_sub_comm i.center x] at h₂
      show PDE.vecEuclideanNorm (y - latticePoint z) < 2 * S
      linarith only [h₁, h₂, hy1, hxi, hx1, hrad, hS]
    exact wPhi_abs_le p dat n σ Pm st ω ν z x (hx z hx2) hmean (hG.index_finite S z)
      ((hpi n st hH p).2.1 x).1 (hG.unity ν z x hx11)
  have hψ : psiNu p dat n σ Pm st ω ν x =
      ∑ z ∈ hsuppfin.toFinset, etaPart st S z x * wPhi p dat n σ Pm st ω ν z x := by
    unfold psiNu
    rw [← hSdef]
    apply finsum_eq_sum_of_support_subset
    intro z hz
    refine hsuppfin.mem_toFinset.mpr ?_
    intro h0
    exact hz (by simp [h0])
  rw [hψ]
  calc |∑ z ∈ hsuppfin.toFinset, etaPart st S z x * wPhi p dat n σ Pm st ω ν z x|
      ≤ ∑ z ∈ hsuppfin.toFinset, |etaPart st S z x * wPhi p dat n σ Pm st ω ν z x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ hsuppfin.toFinset, etaPart st S z x * A := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [abs_mul, abs_of_nonneg (hηnn z)]
        exact mul_le_mul_of_nonneg_left (hwP z (hsuppfin.mem_toFinset.mp hz)) (hηnn z)
    _ = A := by
        have hs1 : ∑ z ∈ hsuppfin.toFinset, etaPart st S z x = 1 := by
          rw [← hηsum]
          exact (finsum_eq_sum_of_support_subset _ (by simp)).symm
        rw [← Finset.sum_mul, hs1, one_mul]

end IsotropicDrift.Construction

end
