/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentSolution
import IsotropicDrift.Foundations.ConstitutiveCore.SamplingCutoff
import IsotropicDrift.Proofs.UpdateStage3.Tools
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Analysis.Convex.Measure

/-!
# Lemma `l.flattening`(ii) against fields that are gradients on the sampling balls (Section 11)

Ported from `IsotropicDrift.Foundations.ConstitutiveCore.CurrentPairing` and `CurrentGluing`
(library in this repository), where the test field is the gradient `∇w` of an `H¹` function.
Here the test field is a vector field `τ ∈ L²` which, on every sampling ball, coincides almost
everywhere with the gradient of an `H¹` function of that ball (as `(ṽ - c)∇π_W` does, `ṽ` being
constant on every sampling ball):

* `stage3_corrections_pairing`: the sampling-ball corrections `R_β` pair to zero with `τ`.
* `stage3_qhat_pairing`: `∫_E 𝐪̂·τ = ∫_E 𝐪·τ` for every saturated measurable `E ⊆ U`.
-/

public section

open Filter Function MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ} {U E : Set (Vec d)}

private theorem st3_eBall_eq (c : Vec d) {r : ℝ} (hr : 0 < r) :
    eBall c r = euclideanBall c r := by
  ext x
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

private theorem st3_correction_eq_zero (hEU : E ⊆ U) {τ : Vec d → Vec d}
    {c : Vec d} {r : ℝ} (hr : 0 < r) {R : Vec d → Vec d}
    (hR : ∀ᵐ x ∂volume.restrict U, x ∉ closure (eBall c r) → R x = 0)
    (hL : eBall c r ⊆ E ∨ Disjoint (eBall c r) E)
    (hτ : ∃ ψ : H1Function (eBall c r),
      ∀ᵐ x ∂volume.restrict (eBall c r), τ x = ψ.grad x)
    (hpair : ∀ w : H1Function (eBall c r),
      ∫ x in eBall c r, vecDot (R x) (w.grad x) = 0) :
    ∫ x in E, vecDot (R x) (τ x) = 0 := by
  classical
  let L := eBall c r
  have he : L = euclideanBall c r := st3_eBall_eq c hr
  have ho : IsOpen L := he.symm ▸ isOpen_euclideanBall c r
  have hν : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ frontier L := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq, he]
    exact (convex_euclideanBall c r).addHaar_frontier volume
  have heq :
      (fun x => vecDot (R x) (τ x)) =ᵐ[volume.restrict E]
        L.indicator (fun x => vecDot (R x) (τ x)) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hEU) hR,
      ae_mono Measure.restrict_le_self hν] with x hx hxn
    by_cases h : x ∈ L
    · rw [indicator_of_mem h]
    · have hx' : x ∉ closure L := by
        intro hm
        apply hxn
        rw [ho.frontier_eq]
        exact ⟨hm, h⟩
      rw [hx hx', indicator_of_notMem h]
      exact zero_dotProduct _
  rw [integral_congr_ae heq, setIntegral_indicator ho.measurableSet]
  rcases hL with hL | hL
  · rw [inter_eq_right.mpr hL]
    obtain ⟨ψ, hψ⟩ := hτ
    rw [← hpair ψ]
    exact integral_congr_ae (hψ.mono fun x hx => by simp only [hx])
  · rw [disjoint_iff_inter_eq_empty.mp hL.symm, setIntegral_empty]

/-- The sampling-ball corrections pair to zero with `τ` on any region that includes each sampling
ball it meets. -/
theorem stage3_corrections_pairing {ι : Type*} (I : Finset ι) (hEU : E ⊆ U)
    {τ : Vec d → Vec d} {qhat q : Vec d → Vec d} (hqhat : MemVectorL2On U qhat)
    (hq : MemVectorL2On U q) (hτ : MemVectorL2On U τ)
    (c : ι → Vec d) (r : ι → ℝ) (R : ι → Vec d → Vec d)
    (hdecomp : (fun x => qhat x - q x) =ᵐ[volume.restrict E] fun x => ∑ i ∈ I, R i x)
    (hR : ∀ i ∈ I, 0 < r i ∧ MemVectorL2On U (R i) ∧
      (∀ᵐ x ∂volume.restrict U, x ∉ closure (eBall (c i) (r i)) → R i x = 0) ∧
      (eBall (c i) (r i) ⊆ E ∨ Disjoint (eBall (c i) (r i)) E) ∧
      (∃ ψ : H1Function (eBall (c i) (r i)),
        ∀ᵐ x ∂volume.restrict (eBall (c i) (r i)), τ x = ψ.grad x) ∧
      ∀ w : H1Function (eBall (c i) (r i)),
        ∫ x in eBall (c i) (r i), vecDot (R i x) (w.grad x) = 0) :
    (∫ x in E, vecDot (qhat x) (τ x)) = ∫ x in E, vecDot (q x) (τ x) := by
  have hmono (f : Vec d → ℝ) (hf : IntegrableOn f U) : IntegrableOn f E := hf.mono_set hEU
  have hqhatInt := hmono _ (integrableOn_vecDot_of_memVectorL2On hqhat hτ)
  have hqInt := hmono _ (integrableOn_vecDot_of_memVectorL2On hq hτ)
  have hmem (i : ι) (hi : i ∈ I) : IntegrableOn (fun x => vecDot (R i x) (τ x)) E :=
    hmono _ (integrableOn_vecDot_of_memVectorL2On (hR i hi).2.1 hτ)
  apply sub_eq_zero.mp
  rw [← integral_sub hqhatInt hqInt]
  have hsum : ∀ᵐ x ∂volume.restrict E,
      vecDot (qhat x) (τ x) - vecDot (q x) (τ x) = ∑ i ∈ I, vecDot (R i x) (τ x) := by
    filter_upwards [hdecomp] with x hx
    change (qhat x) ⬝ᵥ τ x - q x ⬝ᵥ τ x = _
    rw [← sub_dotProduct, hx, sum_dotProduct]
    rfl
  rw [integral_congr_ae hsum, integral_finsetSum _ hmem]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hr, _, hsup, hL, hτi, hpair⟩ := hR i hi
  exact st3_correction_eq_zero hEU hr hsup hL hτi (hpair)

private theorem st3_sample_subset_ten {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S N H) {β : Label d} (hβ : β ∈ H) :
    eBall (sampLabel β).center (sampLabel β).radius ⊆
      eBall β.center (10 * (cRad d * β.radius)) := by
  intro y hy
  have h : vecEuclideanNorm (y - β.center) < 3 / 4 * (cRad d * β.radius) := hy
  exact h.trans_le (mul_le_mul_of_nonneg_right (by norm_num)
    (IsotropicDrift.Foundations.ConstitutiveCore.expanded_radius_pos hH hβ).le)

private theorem st3_finite_sample_labels {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S N H) (hU : Bornology.IsBounded U) {C : Set (Vec d)}
    (hC : C ⊆ U) : (sampLabel '' labelsInside H 10 C).Finite := by
  apply Set.Finite.image
  refine (IsotropicDrift.Foundations.ConstitutiveCore.finite_labels_meeting_ten hH hU).subset ?_
  rintro β ⟨hβ, hB⟩
  have hmem : β.center ∈ eBall β.center (10 * (cRad d * β.radius)) := by
    change vecEuclideanNorm (β.center - β.center) < _
    rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
    exact mul_pos (by norm_num)
      (IsotropicDrift.Foundations.ConstitutiveCore.expanded_radius_pos hH hβ)
  exact ⟨hβ, β.center, hmem, hC (hB hmem)⟩

/-- **`l.flattening`(ii) against a field that is a gradient on the sampling balls**: the
constitutive current representative `𝐪̂` may replace `𝐪` against `τ` on every saturated set. -/
theorem stage3_qhat_pairing {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S N H) (hUb : Bornology.IsBounded U)
    (kit : Kit d) {q : Vec d → Vec d} {f : Vec d → ℝ} (hq : MemVectorL2On U q)
    (hlocal : ∀ x ∈ fillBalls H 10, closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
      let C := connectedComponentIn (fillBalls H 10) x
      let Ls := sampLabel '' labelsInside H 10 C
      let qc := kit.currentRep C Ls (sampCutoff H) q f
      MemVectorL2On C qc ∧
        ∃ R : Label d → Vec d → Vec d,
          (∀ᵐ y ∂volume.restrict C, qc y - q y = ∑ᶠ β ∈ Ls, R β y) ∧
          ∀ β ∈ Ls, MemVectorL2On C (R β) ∧
            (∀ᵐ y ∂volume.restrict C, y ∉ closure (eBall β.center β.radius) → R β y = 0) ∧
            ∀ w : H1Function (eBall β.center β.radius),
              ∫ y in eBall β.center β.radius, vecDot (R β y) (w.grad y) = 0)
    (hqhat : MemVectorL2On U (constitutiveQhat kit H U q f))
    {E : Set (Vec d)} (hE : MeasurableSet E) (hEU : E ⊆ U)
    (hSat : ∀ x ∈ E, x ∈ fillBalls H 10 → closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
      connectedComponentIn (fillBalls H 10) x ⊆ E)
    {τ : Vec d → Vec d} (hτ : MemVectorL2On U τ)
    (hτb : ∀ γ ∈ H, eBall γ.center (10 * (cRad d * γ.radius)) ⊆ E →
      ∃ ψ : H1Function (eBall (sampLabel γ).center (sampLabel γ).radius),
        ∀ᵐ x ∂volume.restrict (eBall (sampLabel γ).center (sampLabel γ).radius),
          τ x = ψ.grad x) :
    (∫ x in E, vecDot (constitutiveQhat kit H U q f x) (τ x)) =
      ∫ x in E, vecDot (q x) (τ x) := by
  classical
  set qhat := constitutiveQhat kit H U q f with hqhat_def
  let Cs : Set (Set (Vec d)) := {C | ∃ x ∈ fillBalls H 10,
    C = connectedComponentIn (fillBalls H 10) x ∧ closure C ⊆ U}
  have hFinite : Cs.Finite := by
    refine (IsotropicDrift.Foundations.ConstitutiveCore.finite_components_meeting
      (by norm_num : 0 < (10 : ℝ)) le_rfl hH hUb).subset ?_
    rintro C ⟨x, hx, hC, hCU⟩
    exact ⟨x, ⟨hx, hCU (subset_closure (hC.symm ▸ mem_connectedComponentIn hx))⟩, hC⟩
  let _ : Fintype Cs := hFinite.fintype
  let C (i : Cs) : Set (Vec d) := i.val
  let A := ⋃ i, C i
  have ho : IsOpen (fillBalls H 10) := isOpen_biUnion fun β _ => stage3_isOpen_eBall β.center _
  have hCo (i : Cs) : IsOpen (C i) := by
    obtain ⟨x, _, hx, _⟩ := i.property
    change IsOpen i.val
    rw [hx]
    exact ho.connectedComponentIn
  have hCU (i : Cs) : C i ⊆ U := by
    obtain ⟨_, _, _, h⟩ := i.property
    exact subset_closure.trans h
  have hA : MeasurableSet A := (isOpen_iUnion hCo).measurableSet
  have hAU : A ⊆ U := iUnion_subset hCU
  have hdisj : Pairwise (Disjoint on C) := by
    intro i j hne
    obtain ⟨x, _, hi, _⟩ := i.property
    obtain ⟨y, _, hj, _⟩ := j.property
    change C i = _ at hi
    change C j = _ at hj
    refine disjoint_left.mpr fun z hzi hzj => hne (Subtype.ext ?_)
    exact hi.trans ((connectedComponentIn_eq (hi ▸ hzi)).trans
      ((connectedComponentIn_eq (hj ▸ hzj)).symm.trans hj.symm))
  have heq (i : Cs) :
      EqOn qhat (kit.currentRep (C i) (sampLabel '' labelsInside H 10 (C i)) (sampCutoff H) q f)
        (C i) := by
    obtain ⟨x, _, he, hc⟩ := i.property
    change C i = _ at he
    change closure (C i) ⊆ U at hc
    rw [he] at hc ⊢
    exact IsotropicDrift.Foundations.ConstitutiveCore.constitutiveQhat_eqOn_component kit hc q f
  have hOut : EqOn qhat q (U \ A) := by
    intro y hy
    apply IsotropicDrift.Foundations.ConstitutiveCore.constitutiveQhat_eq_of_not_interior
    intro hh
    let i : Cs := ⟨connectedComponentIn (fillBalls H 10) y, ⟨y, hh.1, rfl, hh.2⟩⟩
    exact hy.2 (mem_iUnion.mpr ⟨i, mem_connectedComponentIn hh.1⟩)
  have hpInt {J : Vec d → Vec d} (hJ : MemVectorL2On U J) {S : Set (Vec d)} (hSU : S ⊆ U) :
      IntegrableOn (fun x => vecDot (J x) (τ x)) S :=
    integrableOn_vecDot_of_memVectorL2On
      (fun i => (hJ i).mono_measure (Measure.restrict_mono_set volume hSU))
      (fun i => (hτ i).mono_measure (Measure.restrict_mono_set volume hSU))
  have hpLocal (i : Cs) : (∫ x in E ∩ C i, vecDot (qhat x) (τ x)) =
      ∫ x in E ∩ C i, vecDot (q x) (τ x) := by
    by_cases hm : (E ∩ C i).Nonempty
    · obtain ⟨y, hyE, hyC⟩ := hm
      obtain ⟨x, hx, hC, hclosure⟩ := i.property
      change C i = _ at hC
      change closure (C i) ⊆ U at hclosure
      have heC : C i = connectedComponentIn (fillBalls H 10) y :=
        hC.trans (connectedComponentIn_eq (hC ▸ hyC))
      have hy : y ∈ fillBalls H 10 := connectedComponentIn_subset _ _ (hC ▸ hyC)
      have hCE : C i ⊆ E := heC.symm ▸ hSat y hyE hy (heC ▸ hclosure)
      rw [inter_eq_right.mpr hCE]
      have hC' : C i = connectedComponentIn (fillBalls H 10) x := hC
      let Ls := sampLabel '' labelsInside H 10 (C i)
      have hLs := st3_finite_sample_labels hH hUb (hCU i)
      have hlocal' := hlocal x hx (hC ▸ hclosure)
      rw [← hC'] at hlocal'
      obtain ⟨hqC, R, hsum, hR⟩ := hlocal'
      have hqC' : MemVectorL2On (C i) qhat := by
        intro j
        refine (hqC j).ae_eq ?_
        filter_upwards [ae_restrict_mem (hCo i).measurableSet] with t ht
        exact congrFun (heq i ht).symm j
      have heqsum : (fun y => qhat y - q y) =ᵐ[volume.restrict (C i)]
          fun y => ∑ β ∈ hLs.toFinset, R β y := by
        filter_upwards [hsum, ae_restrict_mem (hCo i).measurableSet] with t ht hti
        rw [heq i hti, ht, finsum_mem_eq_finite_toFinset_sum _ hLs]
      refine stage3_corrections_pairing hLs.toFinset Subset.rfl hqC'
        (fun j => (hq j).mono_measure (Measure.restrict_mono_set volume (hCU i)))
        (fun j => (hτ j).mono_measure (Measure.restrict_mono_set volume (hCU i)))
        Label.center Label.radius R heqsum ?_
      intro β hβ
      have hβ' : β ∈ Ls := hLs.mem_toFinset.mp hβ
      obtain ⟨γ, hγ, rfl⟩ := hβ'
      have hγ' : γ ∈ H := hγ.1
      have hRpos : 0 < (sampLabel γ).radius := mul_pos (by norm_num)
        (IsotropicDrift.Foundations.ConstitutiveCore.expanded_radius_pos hH hγ')
      obtain ⟨hMem, hSupport, hPair⟩ := hR (sampLabel γ) (mem_image_of_mem _ hγ)
      have hball : eBall (sampLabel γ).center (sampLabel γ).radius ⊆ C i :=
        (st3_sample_subset_ten hH hγ').trans hγ.2
      exact ⟨hRpos, hMem, hSupport, Or.inl hball, hτb γ hγ' (hγ.2.trans hCE), hPair⟩
    · rw [not_nonempty_iff_eq_empty.mp hm, setIntegral_empty, setIntegral_empty]
  have hEA : E ∩ A = ⋃ i, E ∩ C i := inter_iUnion E C
  have hAEInt (J : Vec d → Vec d) (hJ : MemVectorL2On U J) :
      (∫ x in E ∩ A, vecDot (J x) (τ x)) =
        ∑ i, ∫ x in E ∩ C i, vecDot (J x) (τ x) := by
    rw [hEA]
    exact integral_iUnion_fintype (fun i => hE.inter (hCo i).measurableSet)
      (fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right)
      (fun i => hpInt hJ (inter_subset_left.trans hEU))
  have hOut' : EqOn (fun x => vecDot (qhat x) (τ x))
      (fun x => vecDot (q x) (τ x)) (E \ A) :=
    fun _ ht => congrArg (fun z => vecDot z _) (hOut ⟨hEU ht.1, ht.2⟩)
  have hPart (J : Vec d → Vec d) (hJ : MemVectorL2On U J) :
      (∫ x in E, vecDot (J x) (τ x)) =
      (∫ x in E ∩ A, vecDot (J x) (τ x)) + ∫ x in E \ A, vecDot (J x) (τ x) :=
    (integral_inter_add_sdiff hA (hpInt hJ hEU)).symm
  rw [hPart qhat hqhat, hPart q hq, hAEInt qhat hqhat, hAEInt q hq,
    setIntegral_congr_fun (hE.diff hA) hOut']
  congr 1
  exact Finset.sum_congr rfl fun i _ => hpLocal i

/-- **`l.flattening`(ii) for the constitutive current** (Section 11): `𝐪̂` may replace the
solenoidal current `𝐪` against any field `τ` that is a gradient on the sampling balls. -/
theorem stage3_qhat_pairing_of_flat {κ : KitConstants d} {p : ConstructionParams d} {N : ℕ}
    {H : Set (Label d)} {kit : Kit d} (hH : IsAdmissibleHierarchy p.S N H) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U)
    (hsupp : ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius)))
    (hflat : FlatSpec κ kit.currentRep) {q : Vec d → Vec d}
    (hq2 : VecMemLp 2 U q)
    (heq : ∀ φ : H10Function U, ∫ x in U, vecDot (q x) (φ.grad x) = ∫ x in U, (0 : ℝ) * φ x)
    {E : Set (Vec d)} (hE : MeasurableSet E) (hEU : E ⊆ U)
    (hSat : ∀ x ∈ E, x ∈ fillBalls H 10 → closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
      connectedComponentIn (fillBalls H 10) x ⊆ E)
    {τ : Vec d → Vec d} (hτ : VecMemLp 2 U τ)
    (hτb : ∀ γ ∈ H, eBall γ.center (10 * (cRad d * γ.radius)) ⊆ E →
      ∃ ψ : H1Function (eBall (sampLabel γ).center (sampLabel γ).radius),
        ∀ᵐ x ∂volume.restrict (eBall (sampLabel γ).center (sampLabel γ).radius),
          τ x = ψ.grad x) :
    (∫ x in E, vecDot (constitutiveQhat kit H U q (fun _ => 0) x) (τ x)) =
      ∫ x in E, vecDot (q x) (τ x) := by
  have hlocal : ∀ x ∈ fillBalls H 10, closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
      let C := connectedComponentIn (fillBalls H 10) x
      let Ls := sampLabel '' labelsInside H 10 C
      let qc := kit.currentRep C Ls (sampCutoff H) q (fun _ => 0)
      MemVectorL2On C qc ∧
        ∃ R : Label d → Vec d → Vec d,
          (∀ᵐ y ∂volume.restrict C, qc y - q y = ∑ᶠ β ∈ Ls, R β y) ∧
          ∀ β ∈ Ls, MemVectorL2On C (R β) ∧
            (∀ᵐ y ∂volume.restrict C, y ∉ closure (eBall β.center β.radius) → R β y = 0) ∧
            ∀ w : H1Function (eBall β.center β.radius),
              ∫ y in eBall β.center β.radius, vecDot (R β y) (w.grad y) = 0 := by
    intro x _ hxU
    let C := connectedComponentIn (fillBalls H 10) x
    let Ls := sampLabel '' labelsInside H 10 C
    have hCU : C ⊆ U := subset_closure.trans hxU
    have ho : IsOpen C := (isOpen_biUnion fun β (_ : β ∈ H) =>
      stage3_isOpen_eBall β.center (10 * (cRad d * β.radius))).connectedComponentIn
    have hC := IsotropicDrift.Foundations.ConstitutiveCore.sampCutoff_flatHyp hH ho
      (hUb.subset hCU) hsupp
    have hres := (hflat C Ls (sampCutoff H) hC).1 q (fun _ => 0)
      ⟨fun i => (hq2 i).mono_measure (Measure.restrict_mono_set volume hCU),
        MemLp.zero.mono_measure (Measure.restrict_mono_set volume hCU),
        IsotropicDrift.Foundations.ConstitutiveCore.setIntegral_weak_current_restrict hU ho hCU heq⟩
    obtain ⟨hqc, ⟨R, hR, hRp⟩, _⟩ := hres
    refine ⟨hqc, R, hR, fun β hβ => ?_⟩
    obtain ⟨hMem, hSupp, hOrt⟩ := hRp β hβ
    refine ⟨fun i => ?_, Eventually.of_forall hSupp, hOrt⟩
    exact (hMem i).mono_measure (Measure.restrict_mono_set volume (subset_univ C))
  have hqhat : MemVectorL2On U (constitutiveQhat kit H U q (fun _ => 0)) := by
    obtain ⟨h1, -, -⟩ :=
      IsotropicDrift.Foundations.ConstitutiveCore.constitutiveQhat_weak_and_local_pairing hH hU hUb
        hsupp hflat hq2 (f := fun _ => 0) MemLp.zero heq
    exact h1
  exact stage3_qhat_pairing hH hUb kit hq2 hlocal hqhat hE hEU hSat hτ hτb

end IsotropicDrift.UpdateStage3
