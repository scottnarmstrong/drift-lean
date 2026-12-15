/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Foundations.Blackwell.Coordinates
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded

/-!
# The data `a`, `b_k` as measurable random fields (Section 11)

For a family `g : Ω → RealSpace d Λ` of realizations which is measurable for the σ-algebra
`F_m(ℝ^d)` (`realSigmaOn`), the coefficient `a` and the drifts `b_k`, `k ≤ m`, are measurable
random fields in the sense of `Foundations.MeasFields` (locally integrable for each parameter,
with measurable integrals over bounded Borel sets).  This is the first input of the Borel clause
of the update: every object built from `(a, b_0, …, b_m)` by the toolkit is then a measurable
random field of the realization.

* `measField_realSpace_a`, `measMatField_realSpace_a`
* `measField_realSpace_b`, `measVecField_realSpace_b`
-/

public section

open MeasureTheory Set PDE IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasurable

variable {d : ℕ} {Lam : ℝ} {m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The entries of an elliptic matrix are bounded by the upper constant. -/
private theorem abs_entry_le_of_elliptic {A : Mat d} {Λ : ℝ} (h : IsEllipticMatrix 1 Λ A)
    (i j : Fin d) : |A i j| ≤ Λ := by
  have h1 := vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix h (Pi.single j (1 : ℝ) : Vec d)
  have hone : vecEuclideanNorm (Pi.single j (1 : ℝ) : Vec d) = 1 := by
    have : vecNormSq (Pi.single j (1 : ℝ) : Vec d) = 1 := by
      rw [vecNormSq_eq_sum_sq, Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    rw [vecEuclideanNorm, this, Real.sqrt_one]
  rw [hone, mul_one] at h1
  have hcol : matVecMul A (Pi.single j 1) i = A i j := by
    change A.mulVec (Pi.single j 1) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← hcol]
  exact (Real.abs_le_sqrt (sq_apply_le_vecNormSq _ i)).trans h1

/-- The entries of `a` are bounded by `Λ` almost everywhere. -/
theorem ae_abs_realSpace_a_le (hΛ : 1 ≤ Lam) (ω : RealSpace d Lam) (i j : Fin d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), |ω.1.a x i j| ≤ Lam := by
  filter_upwards [ω.2.ae_isEllipticMatrix hΛ] with x hx using abs_entry_le_of_elliptic hx i j

/-- Each entry of the coefficient of a realization is locally integrable. -/
theorem locallyIntegrable_realSpace_a (hΛ : 1 ≤ Lam) (ω : RealSpace d Lam) (i j : Fin d) :
    LocallyIntegrable (fun x => ω.1.a x i j) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hell := ω.2.ae_isEllipticMatrix hΛ
  refine Measure.integrableOn_of_bounded (M := Lam) hK.measure_lt_top.ne
    (((continuous_id.matrix_elem i j).comp_aestronglyMeasurable ω.2.1)) ?_
  filter_upwards [ae_restrict_of_ae hell] with x hx
  rw [Real.norm_eq_abs]
  exact abs_entry_le_of_elliptic hx i j

/-- Each component of a drift `b_k` of a realization is locally integrable. -/
theorem locallyIntegrable_realSpace_b (ω : RealSpace d Lam) (k : ℕ) (i : Fin d) :
    LocallyIntegrable (fun x => ω.1.b k x i) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hd : 0 < d := Fin.pos i
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    have : (1 : ℕ) ≤ 2 * d := by omega
    exact_mod_cast this
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (memLp_one_iff_integrable.1 ((ω.2.2.2 k K hK i).mono_exponent hp))

/-- The entries of `a` are measurable random fields on a parameter space measurable for
`F_m(ℝ^d)`. -/
theorem measField_realSpace_a (hΛ : 1 ≤ Lam) {g : Ω → RealSpace d Lam}
    (hg : Measurable[mΩ, realSigmaOn Lam m univ] g) (i j : Fin d) :
    MeasField (fun ω x => (g ω).1.a x i j) := by
  refine ⟨fun ω => locallyIntegrable_realSpace_a hΛ (g ω) i j, fun E hE hEb => ?_⟩
  exact (measurable_realSigmaOn_integral_a (m := m) (Lam := Lam) ⟨E, hE, hEb, subset_univ _⟩
    i j).comp hg

/-- The coefficient `a` as a measurable random matrix field. -/
theorem measMatField_realSpace_a (hΛ : 1 ≤ Lam) {g : Ω → RealSpace d Lam}
    (hg : Measurable[mΩ, realSigmaOn Lam m univ] g) :
    MeasMatField (fun ω x => (g ω).1.a x) :=
  fun i j => measField_realSpace_a hΛ hg i j

/-- The components of `b_k`, `k ≤ m`, are measurable random fields. -/
theorem measField_realSpace_b {g : Ω → RealSpace d Lam}
    (hg : Measurable[mΩ, realSigmaOn Lam m univ] g) {k : ℕ} (hk : k ≤ m) (i : Fin d) :
    MeasField (fun ω x => (g ω).1.b k x i) := by
  refine ⟨fun ω => locallyIntegrable_realSpace_b (g ω) k i, fun E hE hEb => ?_⟩
  exact (measurable_realSigmaOn_integral_b (m := m) (Lam := Lam) ⟨E, hE, hEb, subset_univ _⟩
    hk i).comp hg

/-- The drift `b_k`, `k ≤ m`, as a measurable random vector field. -/
theorem measVecField_realSpace_b {g : Ω → RealSpace d Lam}
    (hg : Measurable[mΩ, realSigmaOn Lam m univ] g) {k : ℕ} (hk : k ≤ m) :
    MeasVecField (fun ω x => (g ω).1.b k x) :=
  fun i => measField_realSpace_b hg hk i

end IsotropicDrift.Proofs.UpdateMeasurable

end
