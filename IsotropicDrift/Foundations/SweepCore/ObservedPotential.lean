/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.SkewCorrection
import IsotropicDrift.Foundations.SweepCore.Riesz
import IsotropicDrift.Foundations.SweepCore.ZeroBoundarySum

/-!
# Adding the observed potential

The observed potential is the homotopy of the swept current plus
(Q), as in Section 8. Outside the active union the added matrix
vanishes, giving the kernel bound in Section 8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE Bogovskii DeRham NeumannForms NewtonGreen IsotropicDrift.Construction

variable {d : ℕ}

/-- Column divergence adds when the weak-gradient families are added. -/
theorem colDiv_add (D E : Fin d → Fin d → Vec d → Vec d) :
    colDiv (fun i j x => D i j x + E i j x) = fun x => colDiv D x + colDiv E x := by
  funext x j
  simp only [colDiv, Pi.add_apply, Finset.sum_add_distrib]

/-- The sum of two skew matrices is skew. -/
theorem isSkew_add {A B : Mat d} (hA : IsSkew A) (hB : IsSkew B) :
    IsSkew (A + B) := by
  unfold IsSkew at hA hB ⊢
  rw [Matrix.transpose_add, hA, hB, neg_add]

private theorem twoDim_one_le (hd : 2 ≤ d) : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) :=
  by exact_mod_cast (show 1 ≤ 2 * d by omega)

/-- The inward potential formula in Section 8 gives (i) and the
pointwise kernel estimate once the supported correction is supplied. -/
theorem exists_inward_observation_bound (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ (VA : Set (Vec d)),
      ∀ (Q : Vec d → Mat d) (DQ : Fin d → Fin d → Vec d → Vec d) (J : Vec d → Vec d),
      let U := euclideanBall c R
      let F := fun x => J x - colDiv DQ x
      let θ := scaledRoundDensity c R (radialMollifier (d := d) (1 / 8))
      let Θ := fun x => inwardHomotopy c R θ F x + Q x
      IsW1pMat (2 * d : ℕ) U Q DQ → (∀ x, IsSkew (Q x)) → (∀ x ∉ VA, Q x = 0) →
      VecMemLp (2 * d : ℕ) U F → IsDivFreeOn U F →
      (∃ DΘ, IsW1pMat (2 * d : ℕ) U Θ DΘ ∧ (∀ x ∈ U, IsSkew (Θ x)) ∧
        colDiv DΘ =ᵐ[volume.restrict U] J) ∧
      ∀ x ∈ U \ VA, matNorm (Θ x) ≤ C * ∫ y in U,
        vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) * vecEuclideanNorm (F y) := by
  obtain ⟨hθ, hθc, hθs, hθ₁⟩ := sweep_radialDensity_spec d
  have hθs' : tsupport (radialMollifier (d := d) (1 / 8)) ⊆ euclideanBall 0 1 :=
    hθs.trans (euclideanBall_mono (by norm_num) (by norm_num))
  obtain ⟨C, hC, hRZ⟩ := exists_sweep_homotopy_riesz_bound hd hθ hθc hθs' hθ₁
  refine ⟨C, hC, ?_⟩
  intro c R hR VA Q DQ J U F θ Θ hQ hskew hzero hF hFsol
  obtain ⟨DI, hI, hIs, hId⟩ := inwardHomotopy_sobolev_div hd hθ hθc hθs' hθ₁ c hR hF hFsol
  let : Fact (1 ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨twoDim_one_le hd⟩
  refine ⟨⟨_, isW1pMat_add hI hQ, fun x _ => isSkew_add (hIs x) (hskew x), ?_⟩, ?_⟩
  · rw [colDiv_add]
    filter_upwards [hId] with x hx
    simp only [hx, F, sub_add_cancel]
  · intro x hx
    change matNorm (inwardHomotopy c R θ F x + Q x) ≤ _
    rw [hzero x hx.2, add_zero]
    exact (hRZ c hR x hx.1 hF).1

/-- Add two zero-boundary Sobolev matrix representatives. -/
theorem isW10pMat_add {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec d)}
    (hU : IsOpen U) {A B : Vec d → Mat d} {DA DB : Fin d → Fin d → Vec d → Vec d}
    (hA : IsW10pMat p U A DA) (hB : IsW10pMat p U B DB) :
    IsW10pMat p U (fun x => A x + B x) (fun i j x => DA i j x + DB i j x) := by
  let Q : Fin 2 → Vec d → Mat d := ![A, B]
  let D : Fin 2 → Fin d → Fin d → Vec d → Vec d := ![DA, DB]
  have h (i : Fin 2) : IsW10pMat p U (Q i) (D i) := by
    fin_cases i
    · exact hA
    · exact hB
  simpa only [Fin.sum_univ_two, Q, D, Matrix.cons_val_zero, Matrix.cons_val_one] using
    isW10pMat_sum hU h

/-- The outward potential formula in Section 8 gives (i) and the
pointwise kernel estimate once the supported correction is supplied. -/
theorem exists_outward_observation_bound (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ (VA : Set (Vec d)),
      ∀ (Q : Vec d → Mat d) (DQ : Fin d → Fin d → Vec d → Vec d) (J : Vec d → Vec d),
      let U := euclideanBall c R
      let F := fun x => J x - colDiv DQ x
      let θ := scaledRoundDensity c R (radialMollifier (d := d) (1 / 8))
      let Θ := fun x => roundHomotopy c R θ F x + Q x
      IsW10pMat (2 * d : ℕ) U Q DQ → IsW1pMat (2 * d : ℕ) U Q DQ →
      (∀ x, IsSkew (Q x)) → (∀ x ∉ VA, Q x = 0) →
      VecMemLp (2 * d : ℕ) U F → is_solenoidal (U.indicator F) →
      (∃ DΘ, IsW1pMat (2 * d : ℕ) U Θ DΘ ∧ IsW10pMat (2 * d : ℕ) U Θ DΘ ∧
        (∀ x ∈ U, IsSkew (Θ x)) ∧ colDiv DΘ =ᵐ[volume.restrict U] J) ∧
      ∀ x ∈ U \ VA, matNorm (Θ x) ≤ C * ∫ y in U,
        vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) * vecEuclideanNorm (F y) := by
  obtain ⟨hθ, hθc, hθs, hθ₁⟩ := sweep_radialDensity_spec d
  have hθs' : tsupport (radialMollifier (d := d) (1 / 8)) ⊆ euclideanBall 0 1 :=
    hθs.trans (euclideanBall_mono (by norm_num) (by norm_num))
  obtain ⟨C, hC, hRZ⟩ := exists_sweep_homotopy_riesz_bound hd hθ hθc hθs' hθ₁
  refine ⟨C, hC, ?_⟩
  intro c R hR VA Q DQ J U F θ Θ hQ₀ hQ hskew hzero hF hFsol
  obtain ⟨_, DR, hR1, hR0, hRs, hRd⟩ :=
    roundHomotopy_sobolev_div hd hθ hθc hθs' hθ₁ c hR hF hFsol
  let : Fact (1 ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨twoDim_one_le hd⟩
  refine ⟨⟨_, isW1pMat_add hR1 hQ, isW10pMat_add (isOpen_euclideanBall c R) hR0 hQ₀,
    fun x _ => isSkew_add (hRs x) (hskew x), ?_⟩, ?_⟩
  · rw [colDiv_add]
    filter_upwards [hRd] with x hx
    simp only [hx, F, sub_add_cancel]
  · intro x hx
    change matNorm (roundHomotopy c R θ F x + Q x) ≤ _
    rw [hzero x hx.2, add_zero]
    exact (hRZ c hR x hx.1 hF).2

/-- Compact support strictly inside the observation ball in the
outward case of Section 8. -/
theorem outward_observation_compact_support {c : Vec d} {R : ℝ} (hR : 0 < R)
    {VA : Set (Vec d)} (hVA : closure VA ⊆ euclideanBall c R)
    {Q : Vec d → Mat d} (hQ : ∀ x ∉ VA, Q x = 0)
    {DQ : Fin d → Fin d → Vec d → Vec d} (hDQ : ∀ i j x, x ∉ VA → DQ i j x = 0)
    {J : Vec d → Vec d} {K : Set (Vec d)} (hK : IsCompact K) (hKU : K ⊆ euclideanBall c R)
    (hJ : ∀ᵐ x ∂volume, x ∉ K → J x = 0) :
    let F := fun x => J x - colDiv DQ x
    let θ := scaledRoundDensity c R (radialMollifier (d := d) (1 / 8))
    let Θ := fun x => roundHomotopy c R θ F x + Q x
    ∃ S : Set (Vec d), IsCompact S ∧ S ⊆ euclideanBall c R ∧ ∀ x, x ∉ S → Θ x = 0 := by
  intro F θ Θ
  have hVAc : IsCompact (closure VA) :=
    (isCompact_euclideanClosedBall c hR.le).of_isClosed_subset isClosed_closure
      (hVA.trans (euclideanBall_subset_euclideanClosedBall c R))
  have hF : ∀ᵐ x ∂volume, x ∉ K ∪ closure VA → F x = 0 := by
    filter_upwards [hJ] with x hx hxS
    have hxV : x ∉ VA := fun ht => hxS (Or.inr (subset_closure ht))
    have hz : colDiv DQ x = 0 := by
      funext j
      unfold colDiv
      exact Finset.sum_eq_zero (fun i _ => congrFun (hDQ i j x hxV) i)
    change J x - colDiv DQ x = 0
    rw [hx (fun ht => hxS (Or.inl ht)), hz, sub_zero]
  obtain ⟨hθ, hθc, hθs, hθ₁⟩ := sweep_radialDensity_spec d
  have hθs' := hθs.trans (euclideanBall_mono (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1))
  obtain ⟨_, hθR, hθRU, _⟩ := scaledRoundDensity_properties c hR hθ hθc hθs' hθ₁
  obtain ⟨hPc, hPs⟩ := roundHomotopy_hasCompactSupport_inside hθR hθRU (hK.union hVAc)
    (union_subset hKU hVA) hF
  refine ⟨tsupport (roundHomotopy c R θ F) ∪ closure VA, hPc.isCompact.union hVAc,
    union_subset hPs hVA, fun x hx => ?_⟩
  have hPz := image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h))
  have hQz := hQ x (fun h => hx (Or.inr (subset_closure h)))
  change roundHomotopy c R θ F x + Q x = 0
  rw [hPz, hQz, add_zero]

end IsotropicDrift.Foundations.SweepCore
