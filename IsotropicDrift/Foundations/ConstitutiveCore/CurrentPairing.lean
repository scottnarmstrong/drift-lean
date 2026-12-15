/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Analysis.Convex.Measure

/-!
# Testing the current corrections on a union of sampling balls

The paper, Section 8 and
Section 11.
-/

public section

open Filter MeasureTheory Set PDE

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {U E : Set (Vec d)}

private theorem eBall_eq_euclideanBall (c : Vec d) {r : ℝ} (hr : 0 < r) :
    eBall c r = euclideanBall c r := by
  ext x
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

private theorem setIntegral_current_correction_eq_zero (hEU : E ⊆ U) (v : H1Function U)
    {c : Vec d} {r : ℝ} (hr : 0 < r) {R : Vec d → Vec d}
    (hR : ∀ᵐ x ∂volume.restrict U, x ∉ closure (eBall c r) → R x = 0)
    (hL : eBall c r ⊆ E ∨ Disjoint (eBall c r) E)
    (hpair : ∀ w : H1Function (eBall c r),
      ∫ x in eBall c r, vecDot (R x) (w.grad x) = 0) :
    ∫ x in E, vecDot (R x) (v.grad x) = 0 := by
  classical
  let L := eBall c r
  have he : L = euclideanBall c r := eBall_eq_euclideanBall c hr
  have ho : IsOpen L := he.symm ▸ isOpen_euclideanBall c r
  have hν : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ frontier L := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq, he]
    exact (convex_euclideanBall c r).addHaar_frontier volume
  have heq :
      (fun x => vecDot (R x) (v.grad x)) =ᵐ[volume.restrict E]
        L.indicator (fun x => vecDot (R x) (v.grad x)) := by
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
    simpa only [H1Function.restrict_grad] using hpair (v.restrict ho (hL.trans hEU))
  · rw [disjoint_iff_inter_eq_empty.mp hL.symm, setIntegral_empty]

/-- The sum of the sampling-ball corrections pairs to zero with the gradient on any
region that includes each sampling ball it meets
(Section 11). The (L^2) membership of each correction
is the one in Section 8. -/
theorem setIntegral_vecDot_eq_of_current_corrections
    {ι : Type*} (I : Finset ι) (hEU : E ⊆ U) (v : H1Function U)
    {qhat q : Vec d → Vec d} (hqhat : MemVectorL2On U qhat) (hq : MemVectorL2On U q)
    (c : ι → Vec d) (r : ι → ℝ) (R : ι → Vec d → Vec d)
    (hdecomp : (fun x => qhat x - q x) =ᵐ[volume.restrict E] fun x => ∑ i ∈ I, R i x)
    (hR : ∀ i ∈ I, 0 < r i ∧ MemVectorL2On U (R i) ∧
      (∀ᵐ x ∂volume.restrict U, x ∉ closure (eBall (c i) (r i)) → R i x = 0) ∧
      (eBall (c i) (r i) ⊆ E ∨ Disjoint (eBall (c i) (r i)) E) ∧
      ∀ w : H1Function (eBall (c i) (r i)), ∫ x in eBall (c i) (r i), vecDot (R i x) (w.grad x) = 0) :
    (∫ x in E, vecDot (qhat x) (v.grad x)) = ∫ x in E, vecDot (q x) (v.grad x) := by
  have hmono (f : Vec d → ℝ) (hf : IntegrableOn f U) : IntegrableOn f E := hf.mono_set hEU
  have hqhatInt := hmono _ (integrableOn_vecDot_of_memVectorL2On hqhat v.gradMemL2)
  have hqInt := hmono _ (integrableOn_vecDot_of_memVectorL2On hq v.gradMemL2)
  have hmem (i : ι) (hi : i ∈ I) : IntegrableOn (fun x => vecDot (R i x) (v.grad x)) E :=
    hmono _ (integrableOn_vecDot_of_memVectorL2On (hR i hi).2.1 v.gradMemL2)
  apply sub_eq_zero.mp
  rw [← integral_sub hqhatInt hqInt]
  have hsum : ∀ᵐ x ∂volume.restrict E,
      vecDot (qhat x) (v.grad x) - vecDot (q x) (v.grad x) =
        ∑ i ∈ I, vecDot (R i x) (v.grad x) := by
    filter_upwards [hdecomp] with x hx
    change (qhat x) ⬝ᵥ v.grad x - q x ⬝ᵥ v.grad x = _
    rw [← sub_dotProduct, hx, sum_dotProduct]
    rfl
  rw [integral_congr_ae hsum, integral_finsetSum _ hmem]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hr, _, hsup, hL, hpair⟩ := hR i hi
  exact setIntegral_current_correction_eq_zero hEU v hr hsup hL hpair

end IsotropicDrift.Foundations.ConstitutiveCore
