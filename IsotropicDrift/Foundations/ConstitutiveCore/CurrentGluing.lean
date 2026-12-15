/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentPairing
import IsotropicDrift.Foundations.Neumann.RoundGradientLp

/-!
# Assembling the current representative on the comparison cube

The paper, Section 11.
-/

public section

open Filter Function MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)}

private theorem sample_subset_ten (hH : IsAdmissibleHierarchy p.S N H)
    {β : Label d} (hβ : β ∈ H) :
    eBall (sampLabel β).center (sampLabel β).radius ⊆
      eBall β.center (10 * (cRad d * β.radius)) := by
  intro y hy
  have h : vecEuclideanNorm (y - β.center) < 3 / 4 * (cRad d * β.radius) := hy
  exact h.trans_le (mul_le_mul_of_nonneg_right (by norm_num) (expanded_radius_pos hH hβ).le)

private theorem finite_sample_labels (hH : IsAdmissibleHierarchy p.S N H)
    (hU : Bornology.IsBounded U) {C : Set (Vec d)} (hC : C ⊆ U) :
    (sampLabel '' labelsInside H 10 C).Finite := by
  apply Set.Finite.image
  refine (finite_labels_meeting_ten hH hU).subset ?_
  rintro β ⟨hβ, hB⟩
  have hmem : β.center ∈ eBall β.center (10 * (cRad d * β.radius)) := by
    change vecEuclideanNorm (β.center - β.center) < _
    rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
    exact mul_pos (by norm_num) (expanded_radius_pos hH hβ)
  exact ⟨hβ, β.center, hmem, hC (hB hmem)⟩

/-- The constitutive current belongs to `L²(U)`, and the local corrections cancel
against gradients on every region that contains each whole component of `H(10)` it
meets. Applied to `E = U`, with the condition imposed only on components with closure
in `U`, this preserves the weak equation (Section 11).
Applied to the interior of a retained cube away from the strip, it gives the current
cancellation at Section 11.

The explicit local input comprises the decomposition and orthogonality of
`l.flattening(ii)` (Section 8), with the (L^2) property of the
constructed corrections at Section 8. -/
theorem constitutiveQhat_memL2_and_pairing (hH : IsAdmissibleHierarchy p.S N H)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (kit : Kit d)
    {q : Vec d → Vec d} {f : Vec d → ℝ} (hq : MemVectorL2On U q)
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
              ∫ y in eBall β.center β.radius, vecDot (R β y) (w.grad y) = 0) :
    let qhat := constitutiveQhat kit H U q f
    MemVectorL2On U qhat ∧
    ∀ {E D : Set (Vec d)}, MeasurableSet E → E ⊆ U → E ⊆ D →
      (∀ x ∈ E, x ∈ fillBalls H 10 → closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
        connectedComponentIn (fillBalls H 10) x ⊆ E) →
      ∀ w : H1Function D,
        (∫ x in E, vecDot (qhat x) (w.grad x)) = ∫ x in E, vecDot (q x) (w.grad x) := by
  classical
  intro qhat
  let Cs : Set (Set (Vec d)) := {C | ∃ x ∈ fillBalls H 10,
    C = connectedComponentIn (fillBalls H 10) x ∧ closure C ⊆ U}
  have hFinite : Cs.Finite := by
    refine (finite_components_meeting (by norm_num : 0 < (10 : ℝ)) le_rfl hH hUb).subset ?_
    rintro C ⟨x, hx, hC, hCU⟩
    exact ⟨x, ⟨hx, hCU (subset_closure (hC.symm ▸ mem_connectedComponentIn hx))⟩, hC⟩
  let _ : Fintype Cs := hFinite.fintype
  let C (i : Cs) : Set (Vec d) := i.val
  let A := ⋃ i, C i
  have ho : IsOpen (fillBalls H 10) := isOpen_biUnion fun β _ => isOpen_eBall β.center _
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
      EqOn qhat (kit.currentRep (C i) (sampLabel '' labelsInside H 10 (C i)) (sampCutoff H) q f) (C i) := by
    obtain ⟨x, _, he, hc⟩ := i.property
    change C i = _ at he
    change closure (C i) ⊆ U at hc
    rw [he] at hc ⊢
    exact constitutiveQhat_eqOn_component kit hc q f
  have hOut : EqOn qhat q (U \ A) := by
    intro y hy
    apply constitutiveQhat_eq_of_not_interior
    intro hh
    let i : Cs := ⟨connectedComponentIn (fillBalls H 10) y, ⟨y, hh.1, rfl, hh.2⟩⟩
    exact hy.2 (mem_iUnion.mpr ⟨i, mem_connectedComponentIn hh.1⟩)
  have hqC (i : Cs) : MemVectorL2On (C i) qhat := by
    obtain ⟨x, hx, hc, hcu⟩ := i.property
    have h := (hlocal x hx (hc ▸ hcu)).1
    intro j
    refine ((show MemVectorL2On (C i)
      (kit.currentRep (C i) (sampLabel '' labelsInside H 10 (C i)) (sampCutoff H) q f)
      by rw [show C i = _ from hc]; exact h) j).ae_eq ?_
    filter_upwards [ae_restrict_mem (hCo i).measurableSet] with t ht
    exact congrFun (heq i ht).symm j
  have hqhat : MemVectorL2On U qhat := by
    intro j
    have hmA : MemLp (fun x => qhat x j) 2 (volume.restrict A) := by
      apply (memLp_two_iff_integrable_sq (AEStronglyMeasurable.iUnion fun i =>
        (hqC i j).aestronglyMeasurable)).mpr
      exact integrableOn_finite_iUnion.mpr fun i => (hqC i j).integrable_sq
    have hmO : MemLp (fun x => qhat x j) 2 (volume.restrict (U \ A)) :=
      ((hq j).mono_measure (Measure.restrict_mono_set volume sdiff_subset)).ae_eq (by
        filter_upwards [ae_restrict_mem (hU.measurableSet.diff hA)] with t ht
        exact congrFun (hOut ht).symm j)
    rw [← union_sdiff_cancel hAU]
    exact Neumann.memLpOn_union hA (hU.measurableSet.diff hA) hmA hmO
  refine ⟨hqhat, ?_⟩
  intro E D hE hEU hED hSat w
  have hpInt {J : Vec d → Vec d} (hJ : MemVectorL2On U J) {S : Set (Vec d)}
      (hSU : S ⊆ U) (hSD : S ⊆ D) : IntegrableOn (fun x => vecDot (J x) (w.grad x)) S :=
    integrableOn_vecDot_of_memVectorL2On
      (fun i => (hJ i).mono_measure (Measure.restrict_mono_set volume hSU))
      (fun i => (w.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hSD))
  have hpLocal (i : Cs) : (∫ x in E ∩ C i, vecDot (qhat x) (w.grad x)) =
      ∫ x in E ∩ C i, vecDot (q x) (w.grad x) := by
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
      have hLs := finite_sample_labels hH hUb (hCU i)
      have hlocal' := hlocal x hx (hC ▸ hclosure)
      rw [← hC'] at hlocal'
      obtain ⟨_, R, hsum, hR⟩ := hlocal'
      have heqsum : (fun y => qhat y - q y) =ᵐ[volume.restrict (C i)]
          fun y => ∑ β ∈ hLs.toFinset, R β y := by
        filter_upwards [hsum, ae_restrict_mem (hCo i).measurableSet] with t ht hti
        rw [heq i hti, ht, finsum_mem_eq_finite_toFinset_sum _ hLs]
      let wC := w.restrict (hCo i) (hCE.trans hED)
      have hw := setIntegral_vecDot_eq_of_current_corrections hLs.toFinset Subset.rfl wC
        (hqC i) (fun j => (hq j).mono_measure (Measure.restrict_mono_set volume (hCU i)))
        Label.center Label.radius R heqsum ?_
      · simpa only [wC, H1Function.restrict_grad] using hw
      · intro β hβ
        have hβ' : β ∈ Ls := hLs.mem_toFinset.mp hβ
        obtain ⟨γ, hγ, rfl⟩ := hβ'
        have hγ' : γ ∈ H := hγ.1
        have hRpos : 0 < (sampLabel γ).radius := mul_pos (by norm_num) (expanded_radius_pos hH hγ')
        obtain ⟨hMem, hSupport, hPair⟩ := hR (sampLabel γ) (mem_image_of_mem _ hγ)
        exact ⟨hRpos, hMem, hSupport, Or.inl ((sample_subset_ten hH hγ').trans hγ.2), hPair⟩
    · rw [not_nonempty_iff_eq_empty.mp hm, setIntegral_empty, setIntegral_empty]
  have hEA : E ∩ A = ⋃ i, E ∩ C i := inter_iUnion E C
  have hAEInt (J : Vec d → Vec d) (hJ : MemVectorL2On U J) :
      (∫ x in E ∩ A, vecDot (J x) (w.grad x)) =
        ∑ i, ∫ x in E ∩ C i, vecDot (J x) (w.grad x) := by
    rw [hEA]
    exact integral_iUnion_fintype (fun i => hE.inter (hCo i).measurableSet)
      (fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right)
      (fun i => hpInt hJ (inter_subset_left.trans hEU) (inter_subset_left.trans hED))
  have hOut' : EqOn (fun x => vecDot (qhat x) (w.grad x))
      (fun x => vecDot (q x) (w.grad x)) (E \ A) :=
    fun _ ht => congrArg (fun z => vecDot z _) (hOut ⟨hEU ht.1, ht.2⟩)
  have hPart (J : Vec d → Vec d) (hJ : MemVectorL2On U J) :
      (∫ x in E, vecDot (J x) (w.grad x)) =
      (∫ x in E ∩ A, vecDot (J x) (w.grad x)) + ∫ x in E \ A, vecDot (J x) (w.grad x) :=
    (integral_inter_add_sdiff hA (hpInt hJ hEU hED)).symm
  rw [hPart qhat hqhat, hPart q hq, hAEInt qhat hqhat, hAEInt q hq,
    setIntegral_congr_fun (hE.diff hA) hOut']
  congr 1
  exact Finset.sum_congr rfl fun i _ => hpLocal i

end IsotropicDrift.Foundations.ConstitutiveCore
