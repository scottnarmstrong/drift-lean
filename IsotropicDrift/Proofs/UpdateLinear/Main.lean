/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateLinear.Closure
import IsotropicDrift.Proofs.UpdateLinear.BlockData
import IsotropicDrift.Proofs.UpdateLinear.HoleGeometry
import IsotropicDrift.Proofs.UpdateLinear.CoeffBound
import IsotropicDrift.Proofs.UpdateLinear.GNu
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.HoleRoots

/-!
# `patchData_linear`: the linear corrections on the selected holes are admissible data for
`l.patch`(a) (Section 11)

For a selected hole `D`, the data `(𝐠_ν, v, ξ)` of the linear correction (formulas `e.upd.pou`,
`e.upd.shell`) satisfy `PatchData`: `𝐠_ν ∈ L^{2d}(D)` (Section 11), `v ∈ W^{1,2d}`, `ξ ∈ L^{2d}`
with compact support in `D`, and `a_nᵗ∇v + ξ = Σ_z η_z(x_D) Σ_i (λ_i 𝐪_z + 𝐰_{zi})` divergence
free term by term (Section 11).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **`l.patch`(a) applies to the linear corrections** (Section 11). For a selected hole `D` and
the data of the substep `ν` (trials solving their equations, `∇·𝐉_ν = divJ` as at Section 11, the
weak gradients of the cutoffs bounded), `(𝐠_ν, v, ξ)` is `PatchData` for `a_n`. The hypotheses
`hf0` is the conclusion of `IsUpdateData.f_ae_zero_on_mask_and_holes`. -/
theorem patchData_linear (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ) (D : Hole d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      KitSpec κ p kit → κ.Standing p → IsAdmissibleHierarchy T n st.labels → 1 ≤ Λ →
      InRealizationSpace Λ ω → st.fields.IsRepresentative →
      D ∈ selectedHoles p n Pm st ω →
      (∀ᵐ x ∂volume, x ∈ Pm ∪ holeUnion p st → dat.f ν x = 0) →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ z : Fin d → ℤ,
        IsDirichletSolution (eBall (latticePoint z) (6 * S))
          (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) ∧
        ∀ K : Set (Vec d), IsCompact K → K ⊆ eBall (latticePoint z) (6 * S) →
          VecMemLp (2 * d : ℕ) K (dat.dphi ν z)) →
      (∀ z : Fin d → ℤ, ContinuousOn (dat.phi ν z) (eBall (latticePoint z) (6 * S))) →
      (∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z)) →
      IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) →
      (∀ K : Set (Vec d), IsCompact K →
        VecMemLp (2 * d : ℕ) K (jNu p kit dat n σ Pm st ω ν) ∧
        MemLp (dat.divJ ν) (2 * d : ℕ) (volume.restrict K)) →
      PatchData D (st.coeff ω) (gNu p kit dat n σ Pm st ω ν) (vLin p dat n σ Pm st ω ν D)
        (dvLin p dat n σ Pm st ω ν D) (xiLin p kit dat n σ Pm st ω ν D) := by
  classical
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (annIndex_finite hd)
    (ForHierarchyScales.and (etaPart_tsupport_subset hd)
    (ForHierarchyScales.and (oldRoot_closedBall_subset_hole hd)
    (ForHierarchyScales.and (hole_subset_trial_ball hd)
    (ForHierarchyScales.and (linPart_annulus hd κ) (gNu_memLp hd))))))))
  intro K α T ⟨hscale, hroots, hfin, hetaS, hClosed, hHoleBall, hAnn, hGNu⟩ E η Λ kit dat n σ Pm st ω ν D
  dsimp only
  intro hKit hstand hH hΛ1 hΛ hF hDsel hf0 hdlam hdeta htrial hcont hq hJ hJloc
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  have hDsel' : IsSelectedHole p n Pm st ω D := hDsel
  obtain ⟨hDhole, hDPm, _, _⟩ := hDsel'
  have hDholeU : D.carrier ⊆ holeUnion p st := subset_iUnion₂ (s := fun D (_ : D ∈ holes p st.labels) =>
    D.carrier) D hDhole
  obtain ⟨hs, hr, hcap, hR⟩ := hscale E η Λ n st hH ν
  obtain ⟨_, _, _, hDsub⟩ := hroots n st.labels hH D hDhole
  have hDbdd : Bornology.IsBounded D.carrier :=
    (Metric.isBounded_ball (x := D.rootCenter) (r := 1.01 * D.rootRadius)).subset
      (fun x hx => by
        have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hDsub hx
        rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_le_vecEuclideanNorm (x - D.rootCenter)).trans_lt h1)
  have hcoef := coeff_measurable_bounded hΛ1 hΛ hF hDbdd
  have hZsub : {z | etaPart st S z D.rootCenter ≠ 0} ⊆
      {z | vecEuclideanNorm (D.rootCenter - latticePoint z) < 1.02 * S} := fun z hz =>
    hetaS n st S hH hr hcap z (subset_tsupport _ hz)
  have hZfin := (finite_lattice_near D.rootCenter (1.02 * S)).subset hZsub
  have hIfin (z : Fin d → ℤ) : (annInHole p st S z D).Finite :=
    (hfin n st hH p S z).subset (fun i hi => hi.1)
  have hd0 : 0 < d := by omega
  let Zf := hZfin.toFinset
  let If (z : Fin d → ℤ) := (hIfin z).toFinset
  let Kc (i : Label d) : Set (Vec d) := euclideanClosedBall i.center (1.62 * i.radius)
  let V (z : Fin d → ℤ) (i : Label d) (x : Vec d) : ℝ :=
    lamAnn p st i x * (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i)
  let DV (z : Fin d → ℤ) (i : Label d) (x : Vec d) : Vec d :=
    (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) • dat.dlam i x +
      lamAnn p st i x • trialDPhi p dat n σ Pm st ω ν z x
  let XI (z : Fin d → ℤ) (i : Label d) (x : Vec d) : Vec d :=
    liftZI p kit dat n σ Pm st ω ν z i x -
      (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
        matTVec (st.coeff ω x) (dat.dlam i x)
  have hrad : ∀ z ∈ Zf, ∀ i ∈ If z, 0 < i.radius := fun z _ i hi =>
    (hR i ((hIfin z).mem_toFinset.mp hi).1.1).1
  have hKcD : ∀ z ∈ Zf, ∀ i ∈ If z, Kc i ⊆ D.carrier := by
    intro z hz i hi x hx
    have hiA : i ∈ annInHole p st S z D := (hIfin z).mem_toFinset.mp hi
    have hiR := hrad z hz i hi
    have h1 := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hx
    refine hClosed E η Λ n st hH D hDhole i hiA.1.1 hiA.2 ?_
    change vecEuclideanNorm (x - i.center) ≤ 1.7 * i.radius
    linarith only [h1, hiR]
  have hblock : ∀ z ∈ Zf, ∀ i ∈ If z,
      LinPart (Kc i) (st.coeff ω) (V z i) (DV z i) (XI z i) := by
    intro z hz i hi
    have hzne : etaPart st S z D.rootCenter ≠ 0 := hZfin.mem_toFinset.mp hz
    have hiA : i ∈ annInHole p st S z D := (hIfin z).mem_toFinset.mp hi
    exact hAnn E η Λ kit dat n σ Pm st ω ν z D hKit.1 hstand hH hdlam (hq z) (htrial z).1
      (htrial z).2 (hcont z) (hHoleBall E η Λ n st hH ν D hDhole z hzne) hDPm hDholeU hf0
      hcoef.1 hcoef.2 i hiA.1 (hKcD z hz i hi) _
  have hLin : LinPart (⋃ z ∈ Zf, ⋃ i ∈ If z, Kc i) (st.coeff ω)
      (fun x => ∑ z ∈ Zf, etaPart st S z D.rootCenter * ∑ i ∈ If z, V z i x)
      (fun x => ∑ z ∈ Zf, etaPart st S z D.rootCenter • ∑ i ∈ If z, DV z i x)
      (fun x => ∑ z ∈ Zf, etaPart st S z D.rootCenter • ∑ i ∈ If z, XI z i x) := by
    refine LinPart.sum hd0 Zf (fun z => ⋃ i ∈ If z, Kc i)
      (fun z x => etaPart st S z D.rootCenter * ∑ i ∈ If z, V z i x)
      (fun z x => etaPart st S z D.rootCenter • ∑ i ∈ If z, DV z i x)
      (fun z x => etaPart st S z D.rootCenter • ∑ i ∈ If z, XI z i x) fun z hz => ?_
    exact LinPart.smul _ (LinPart.sum hd0 (If z) Kc (V z) (DV z) (XI z) fun i hi => hblock z hz i hi)
  have hsupp (z : Fin d → ℤ) (hz : z ∉ Zf) :
      etaPart st (substepScale p n (ν + 1)) z D.rootCenter = 0 := by
    by_contra h
    exact hz (hZfin.mem_toFinset.mpr h)
  have hvEq : vLin p dat n σ Pm st ω ν D =
      fun x => ∑ z ∈ Zf, etaPart st S z D.rootCenter * ∑ i ∈ If z, V z i x := by
    funext x
    unfold vLin
    rw [finsum_eq_sum_of_support_subset (s := Zf)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [finsum_mem_eq_finite_toFinset_sum _ (hIfin z)]
    · intro z hz
      by_contra hzn
      exact hz (by beta_reduce; rw [hsupp z hzn, zero_mul])
  have hdvEq : dvLin p dat n σ Pm st ω ν D =
      fun x => ∑ z ∈ Zf, etaPart st S z D.rootCenter • ∑ i ∈ If z, DV z i x := by
    funext x
    unfold dvLin
    rw [finsum_eq_sum_of_support_subset (s := Zf)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [finsum_mem_eq_finite_toFinset_sum _ (hIfin z)]
    · intro z hz
      by_contra hzn
      exact hz (by beta_reduce; rw [hsupp z hzn, zero_smul])
  have hxiEq : xiLin p kit dat n σ Pm st ω ν D =
      fun x => ∑ z ∈ Zf, etaPart st S z D.rootCenter • ∑ i ∈ If z, XI z i x := by
    funext x
    unfold xiLin
    rw [finsum_eq_sum_of_support_subset (s := Zf)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [finsum_mem_eq_finite_toFinset_sum _ (hIfin z)]
    · intro z hz
      by_contra hzn
      exact hz (by beta_reduce; rw [hsupp z hzn, zero_smul])
  have hKcompact : IsCompact (⋃ z ∈ Zf, ⋃ i ∈ If z, Kc i) :=
    Finset.isCompact_biUnion _ fun z hz => Finset.isCompact_biUnion _ fun i hi =>
      isCompact_euclideanClosedBall _ (by have := hrad z hz i hi; positivity)
  have hKsub : (⋃ z ∈ Zf, ⋃ i ∈ If z, Kc i) ⊆ D.carrier := by
    refine iUnion₂_subset fun z hz => iUnion₂_subset fun i hi => hKcD z hz i hi
  have hΦ : MollifierSpec kit.mollifier := by
    rw [hKit.2.2.2.2.2.2.2.1]
    exact κ.mollifier_spec
  have hG := hGNu E η Λ kit dat n σ Pm st ω ν D hΦ hH hΛ1 hΛ hF hDhole hDPm hdeta hcont hJ hJloc
  rw [hvEq, hdvEq, hxiEq]
  exact ⟨hG, hLin.1, hLin.2.1, hLin.2.2.1, hLin.2.2.2.1, ⟨_, hKcompact, hKsub, hLin.2.2.2.2.1⟩,
    hLin.2.2.2.2.2⟩

end IsotropicDrift.Construction

end
