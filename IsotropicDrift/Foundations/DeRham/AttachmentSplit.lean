/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.CurrentCutoff
public import IsotropicDrift.Foundations.DeRham.ConnectedScalarLift

/-!
# Quantitative splitting of a compact current at one attachment
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- For fixed compact source support, a connected overlap suffices
to split every solenoidal source into two supported solenoidal pieces.
The output support sets and norm constants are independent of the source. -/
theorem exists_solenoidal_attachment_split {d : ℕ} (hd : 2 ≤ d)
    {A B K : Set (Vec d)} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : IsPreconnected (A ∩ B)) (hABn : (A ∩ B).Nonempty)
    (hK : IsCompact K) (hKU : K ⊆ A ∪ B)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ K₁ K₂ : Set (Vec d), IsCompact K₁ ∧ IsCompact K₂ ∧ K₁ ⊆ A ∧ K₂ ⊆ B ∧
      ∃ C₁ C₂ : ℝ≥0∞, C₁ < ⊤ ∧ C₂ < ⊤ ∧
        ∀ {J : Vec d → Vec d}, Measurable J → tsupport J ⊆ K → is_solenoidal J →
          MemLp (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p) volume →
          ∃ J₁ J₂ : Vec d → Vec d, (∀ x, J₁ x + J₂ x = J x) ∧
            Measurable J₁ ∧ Measurable J₂ ∧
            tsupport J₁ ⊆ K₁ ∧ tsupport J₂ ⊆ K₂ ∧
            is_solenoidal J₁ ∧ is_solenoidal J₂ ∧
            MemLp (fun x => vecEuclideanNorm (J₁ x)) (ENNReal.ofReal p) volume ∧
            MemLp (fun x => vecEuclideanNorm (J₂ x)) (ENNReal.ofReal p) volume ∧
            eLpNorm (fun x => vecEuclideanNorm (J₁ x)) (ENNReal.ofReal p) volume ≤
              C₁ * eLpNorm (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p) volume ∧
            eLpNorm (fun x => vecEuclideanNorm (J₂ x)) (ENNReal.ofReal p) volume ≤
              C₂ * eLpNorm (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p) volume := by
  obtain ⟨χ, hχ, hχc, hχA, hχB, hχD⟩ := exists_attachment_cutoff hK hA hB hKU
  let D := K ∩ tsupport (fderiv ℝ χ)
  have hD : IsCompact D := hK.inter_right isClosed_closure
  obtain ⟨S, hS, hSAB, E, hE, hb⟩ :=
    exists_supported_scalar_lift_of_isPreconnected hd (hA.inter hB) hAB hABn hD hχD hp
  let K₁ := (K ∩ tsupport χ) ∪ S
  let K₂ := (K ∩ tsupport (fun x => 1 - χ x)) ∪ S
  have hK₁ : IsCompact K₁ := (hK.inter_right isClosed_closure).union hS
  have hK₂ : IsCompact K₂ := (hK.inter_right isClosed_closure).union hS
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨C, F, hC, hF, hχb⟩ := exists_eLpNorm_cutoff_fields_le hχ₁ hχc
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let A₁ := C + E * F
  let A₂ := 1 + C + E * F
  refine ⟨K₁, K₂, hK₁, hK₂, union_subset hχA (hSAB.trans inter_subset_left),
    union_subset hχB (hSAB.trans inter_subset_right), A₁, A₂, ?_, ?_, ?_⟩
  · exact ENNReal.add_lt_top.2 ⟨hC, ENNReal.mul_lt_top hE hF⟩
  · exact ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC⟩, ENNReal.mul_lt_top hE hF⟩
  intro J hJm hJK hdiv hJp
  let f := cutoffDivergence χ J
  let P := fun x => χ x • J x
  let Q := fun x => (1 - χ x) • J x
  have Pm : Measurable P := hχ.continuous.measurable.smul hJm
  have Qm : Measurable Q := (measurable_const.sub hχ.continuous.measurable).smul hJm
  have hfs : tsupport f ⊆ D := (tsupport_cutoffDivergence_subset χ J).trans
    (inter_subset_inter hJK subset_rfl)
  have hfm : Measurable f := by
    unfold f cutoffDivergence
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hJm).mul
      ((hχ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  let N := eLpNorm (fun x => vecEuclideanNorm (J x)) q volume
  have hN : N < ⊤ := hJp.eLpNorm_lt_top
  have hχJ := hχb hJm q
  have hfp : MemLp f q volume := hχJ.2.2.trans_lt (ENNReal.mul_lt_top hF hN)
  obtain ⟨W, hWm, hWs, hdivW, hWp, hWb⟩ := hb hfm hfs hfp
    (integral_cutoffDivergence_eq_zero hχ hχc hdiv)
  let J₁ := fun x => P x - W x
  let J₂ := fun x => Q x + W x
  have hWc : HasCompactSupport W := hS.of_isClosed_subset isClosed_closure hWs
  have hJc : HasCompactSupport J := hK.of_isClosed_subset isClosed_closure hJK
  have hsol := corrected_cutoff_fields_solenoidal hχ hdiv
    (fun i => (integrable_coordinate_of_memLp_compact hp hJm hJc hJp i).locallyIntegrable)
    (fun i => (integrable_coordinate_of_memLp_compact hp hWm hWc hWp i).locallyIntegrable)
    hdivW
  have hPs : tsupport P ⊆ K ∩ tsupport χ :=
    (tsupport_smul_field_subset χ J).trans (inter_subset_inter hJK subset_rfl)
  have hQs : tsupport Q ⊆ K ∩ tsupport (fun x => 1 - χ x) :=
    (tsupport_smul_field_subset _ J).trans (inter_subset_inter hJK subset_rfl)
  have hWns : tsupport (fun x => -W x) ⊆ S := by
    change tsupport (-W) ⊆ S
    rwa [tsupport_neg]
  have hJ₁s : tsupport J₁ ⊆ K₁ := by
    simp only [J₁, sub_eq_add_neg]
    exact tsupport_add_subset_closed (hK.isClosed.inter isClosed_closure) hS.isClosed hPs hWns
  have hJ₂s : tsupport J₂ ⊆ K₂ :=
    tsupport_add_subset_closed (hK.isClosed.inter isClosed_closure) hS.isClosed hQs hWs
  have hWbound : eLpNorm (fun x => vecEuclideanNorm (W x)) q volume ≤ E * F * N := by
    rw [mul_assoc]
    exact hWb.trans (mul_le_mul_right hχJ.2.2 _)
  have hJ₁b : eLpNorm (fun x => vecEuclideanNorm (J₁ x)) q volume ≤ A₁ * N := by
    have h := eLpNorm_vec_add_le (V := fun x => -W x) hq Pm hWm.neg
    dsimp only [A₁]
    rw [add_mul]
    exact (by simpa only [J₁, sub_eq_add_neg, vecEuclideanNorm_neg] using h :
      eLpNorm (fun x => vecEuclideanNorm (J₁ x)) q volume ≤
        eLpNorm (fun x => vecEuclideanNorm (P x)) q volume +
        eLpNorm (fun x => vecEuclideanNorm (W x)) q volume).trans (add_le_add hχJ.1 hWbound)
  have hJ₂b : eLpNorm (fun x => vecEuclideanNorm (J₂ x)) q volume ≤ A₂ * N := by
    simpa only [A₂, add_mul] using (eLpNorm_vec_add_le hq Qm hWm).trans
      (add_le_add hχJ.2.1 hWbound)
  refine ⟨J₁, J₂, ?_, Pm.sub hWm, Qm.add hWm, hJ₁s, hJ₂s, hsol.1, hsol.2,
    hJ₁b.trans_lt (ENNReal.mul_lt_top (by finiteness) hN),
    hJ₂b.trans_lt (ENNReal.mul_lt_top (by finiteness) hN), hJ₁b, hJ₂b⟩
  intro x
  dsimp only [J₁, J₂, P, Q]
  rw [sub_smul, one_smul]
  abel

end IsotropicDrift.Foundations.DeRham
