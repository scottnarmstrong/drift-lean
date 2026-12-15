/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.PsiCap
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# `p.update`, Step 2: `|v| ≤ 2 C_cap M` for the datum of the linear correction (Section 11)

`v = Σ_z η_z(x_D) Σ_{i ∈ I_z, B_i ⊆ D} λ_i (φ_z - c_{zi})` is a convex combination of the values
`φ_z - c_{zi}`, each of size at most `2 C_cap M` by the cap test.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The inner convex combination of one lattice point. -/
theorem abs_finsum_mul_sub_le {ι : Type*} {I : Set ι} (hfin : I.Finite) {lam c : ι → ℝ}
    {φ A : ℝ} (hA : 0 ≤ A) (hlam : ∀ i, 0 ≤ lam i)
    (hsum : (∃ i ∈ I, lam i ≠ 0) → ∑ᶠ i ∈ I, lam i ≤ 1)
    (hc : ∀ i ∈ I, lam i ≠ 0 → |φ - c i| ≤ A) :
    |∑ᶠ i ∈ I, lam i * (φ - c i)| ≤ A := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ hfin.toFinset, |lam i * (φ - c i)| ≤ lam i * A := by
    intro i hi
    rw [abs_mul, abs_of_nonneg (hlam i)]
    by_cases h0 : lam i = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hc i (hfin.mem_toFinset.mp hi) h0) (hlam i)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  by_cases h : ∃ i ∈ I, lam i ≠ 0
  · have := hsum h
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at this
    exact mul_le_of_le_one_left hA this
  · have : ∑ i ∈ hfin.toFinset, lam i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        by_contra h0
        exact h ⟨i, hfin.mem_toFinset.mp hi, h0⟩
    rw [this, zero_mul]
    exact hA

/-- **`p.update`, Step 2** (Section 11): `|v| ≤ 2 C_cap M` almost everywhere, for the datum `v` of
the linear correction on a hole `D` (the cap test; `D` any hole of the hierarchy). -/
theorem vLin_bound (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (dat : UpdateData d)
      (n : ℕ) (σ : ℝ) (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      IsAdmissibleHierarchy T n st.labels → ∀ D ∈ holes p st.labels,
      ∀ᵐ x ∂volume, |vLin p dat n σ Pm st ω ν D x| ≤
        2 * (p.E.cCap * (T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n *
          T.bigL n ^ (-(5 / 4 : ℝ)))) := by
  obtain ⟨C, hC, hw⟩ := etaPart_weight_bounds hd
  apply ForHierarchyScales.mono (ForHierarchyScales.and (updRes_geometry hd)
    (ForHierarchyScales.and hw (ForHierarchyScales.and (piAnn_continuous_and_bounds hd)
      (update_partition_scale_margins hd))))
  intro K α T ⟨hgeo, hweights, hpi, hmargin⟩ E η Λ dat n σ Pm st ω ν
  dsimp only
  intro hH D hD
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
  obtain ⟨hDopen, hDc, hRpos, hRle, hDsub, -⟩ := hG.hole D hD
  have hR1000 : D.rootRadius ≤ S / 1000 := hRle.trans hSr
  have hae : ∀ᵐ x ∂volume, ∀ z : Fin d → ℤ, x ∈ eBall (latticePoint z) (2 * S) →
      |trialPhi p dat n σ Pm st ω ν z x| ≤ A := by
    refine ae_all_iff.mpr fun z => ?_
    exact (ae_restrict_iff' (Foundations.ConstitutiveCore.isOpen_eBall _ _).measurableSet).mp
      (trialPhi_ae_le p dat n σ Pm st ω ν z)
  filter_upwards [hae] with x hx
  obtain ⟨hηnn, hηsum⟩ : (∀ z, 0 ≤ etaPart st S z D.rootCenter) ∧
      ∑ᶠ z : Fin d → ℤ, etaPart st S z D.rootCenter = 1 :=
    ⟨fun z => etaPart_nonneg st S z _, (hweights n st S hH hSr hcap D.rootCenter).2⟩
  have hsuppfin : (Function.support fun z : Fin d → ℤ => etaPart st S z D.rootCenter).Finite := by
    by_contra hinf
    rw [finsum_of_infinite_support hinf] at hηsum
    exact zero_ne_one hηsum
  have hinner : ∀ z : Fin d → ℤ, etaPart st S z D.rootCenter ≠ 0 →
      |∑ᶠ i ∈ annInHole p st S z D, lamAnn p st i x *
        (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i)| ≤ 2 * A := by
    intro z hz
    have hxD : PDE.vecEuclideanNorm (D.rootCenter - latticePoint z) < 1.02 * S :=
      hG.eta_support ν z (subset_tsupport _ hz)
    -- the geometry at a point `x` where some `λ_i(x) ≠ 0`, `i ∈ I_z` with `B_i ⊆ D`
    have hgeom : ∀ i ∈ annInHole p st S z D, lamAnn p st i x ≠ 0 →
        PDE.vecEuclideanNorm (x - i.center) < 1.39 * i.radius ∧ i.radius ≤ S / 1000 ∧
        PDE.vecEuclideanNorm (x - latticePoint z) < 1.1 * S := by
      intro i hi hlam
      have hramp : annularRamp p st i x ≠ 0 := fun h0 => hlam (by rw [lamAnn, h0, zero_mul])
      have hxi : PDE.vecEuclideanNorm (x - i.center) < 1.39 * i.radius :=
        (hG.root i hi.1.1).2.2 (subset_tsupport _ hramp)
      have hrad : i.radius ≤ S / 1000 := (((hmarg.2.2.2 i hi.1.1).2.2).trans hmarg.2.1)
      have hbpos : 0 < i.radius := (hG.root i hi.1.1).1
      have hpD : i.center ∈ D.carrier := hi.2 (eBall_center_mem hbpos)
      have hpx : PDE.vecEuclideanNorm (i.center - D.rootCenter) < 1.01 * D.rootRadius := hDsub hpD
      have h₁ := euclidean_dist_triangle x i.center D.rootCenter
      have h₂ := euclidean_dist_triangle x D.rootCenter (latticePoint z)
      refine ⟨hxi, hrad, ?_⟩
      linarith only [h₁, h₂, hxi, hpx, hxD, hrad, hR1000, hS]
    have hfin : (annInHole p st S z D).Finite :=
      (hG.index_finite S z).subset fun i hi => hi.1
    refine abs_finsum_mul_sub_le hfin (by linarith only [hA]) (fun i => lamAnn_nonneg p st i x) ?_ ?_
    · rintro ⟨i₀, hi₀, hl₀⟩
      have hx11 : x ∈ eBall (latticePoint z) (1.1 * S) := (hgeom i₀ hi₀ hl₀).2.2
      have hu := hG.unity ν z x hx11
      have hπ := ((hpi n st hH p).2.1 x).1
      have hle : ∑ᶠ i ∈ annInHole p st S z D, lamAnn p st i x ≤
          ∑ᶠ i ∈ annIndex p st S z, lamAnn p st i x := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
          finsum_mem_eq_finite_toFinset_sum _ (hG.index_finite S z)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => lamAnn_nonneg p st i x
        intro i hi
        exact (hG.index_finite S z).mem_toFinset.mpr (hfin.mem_toFinset.mp hi).1
      linarith only [hle, hu, hπ]
    · intro i hi hl
      obtain ⟨hxi, hrad, hx11⟩ := hgeom i hi hl
      have hx2 : x ∈ eBall (latticePoint z) (2 * S) := by
        show PDE.vecEuclideanNorm (x - latticePoint z) < 2 * S
        linarith only [hx11, hS]
      have hφ := hx z hx2
      have hmean : |meanPhiAnn p dat n σ Pm st ω ν z i| ≤ A := by
        apply meanPhiAnn_abs_le
        intro y hy
        have hy1 : PDE.vecEuclideanNorm (y - i.center) < 1.60 * i.radius := hy.1.2
        have h₁ := euclidean_dist_triangle y i.center x
        have h₂ := euclidean_dist_triangle y x (latticePoint z)
        rw [PDE.vecEuclideanNorm_sub_comm i.center x] at h₁
        show PDE.vecEuclideanNorm (y - latticePoint z) < 2 * S
        linarith only [h₁, h₂, hy1, hxi, hx11, hrad, hS]
      calc |trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i|
          ≤ |trialPhi p dat n σ Pm st ω ν z x| + |meanPhiAnn p dat n σ Pm st ω ν z i| :=
            abs_sub _ _
        _ ≤ 2 * A := by linarith only [hφ, hmean]
  have hψ : vLin p dat n σ Pm st ω ν D x =
      ∑ z ∈ hsuppfin.toFinset, etaPart st S z D.rootCenter *
        ∑ᶠ i ∈ annInHole p st S z D, lamAnn p st i x *
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) := by
    unfold vLin
    rw [← hSdef]
    apply finsum_eq_sum_of_support_subset
    intro z hz
    refine hsuppfin.mem_toFinset.mpr ?_
    intro h0
    exact hz (by simp [h0])
  rw [hψ]
  calc _ ≤ ∑ z ∈ hsuppfin.toFinset, |etaPart st S z D.rootCenter *
        ∑ᶠ i ∈ annInHole p st S z D, lamAnn p st i x *
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ hsuppfin.toFinset, etaPart st S z D.rootCenter * (2 * A) := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [abs_mul, abs_of_nonneg (hηnn z)]
        exact mul_le_mul_of_nonneg_left (hinner z (hsuppfin.mem_toFinset.mp hz)) (hηnn z)
    _ = 2 * A := by
        have hs1 : ∑ z ∈ hsuppfin.toFinset, etaPart st S z D.rootCenter = 1 := by
          rw [← hηsum]
          exact (finsum_eq_sum_of_support_subset _ (by simp)).symm
        rw [← Finset.sum_mul, hs1, one_mul]

end IsotropicDrift.Construction

end
