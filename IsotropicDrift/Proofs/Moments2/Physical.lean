/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RepairBasics
public import PDEFoundation.Sobolev.WeakDerivative
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
import IsotropicDrift.Foundations.Gauge.Skew

/-!
# The physical equation where the residual vanishes (Section 14)

By the second identity of `l.gauge`(i), if `e_{ρ,h}(b) = 0` a.e. on an open set `Q` and `h` is
skew with `h ∈ W^{1,2d}_loc`, then `∇·(aᵗ∇ρ + ρ b) = 0` weakly in `Q`. No bound on `a` is used,
because the flux equals the column divergence of `h` a.e. on `Q`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **The physical equation** (second identity of `l.gauge`(i), Section 6, as used at
Section 14): on an open `Q` where the residual of the pair `F` at truncation level `m`
vanishes a.e., `ρ` solves `∇·(aᵗ∇ρ + ρ b_m) = 0`, tested against `C_c^∞(Q)`, with integrable
pairing. -/
theorem mom_physical_equation (hd : 0 < d) {Q : Set (Vec d)} (hQ : IsOpen Q) (F : FieldPair d)
    (ω : Realization d) (m : ℕ)
    (hh : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => F.h x i j) (F.dh i j))
    (hskew : ∀ x, (F.h x).transpose = -F.h x)
    (hres : ∀ᵐ x ∂volume.restrict Q, F.residual ω m x = 0)
    (φ : WeakTestFunction Q) :
    IntegrableOn (fun x => vecDot
        (matVecMul (ω.a x).transpose (F.drho x) + F.rho x • ω.b m x)
        (fun i => φ.partialDeriv i x)) Q ∧
      ∫ x in Q, vecDot (matVecMul (ω.a x).transpose (F.drho x) + F.rho x • ω.b m x)
        (fun i => φ.partialDeriv i x) = 0 := by
  have hp : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hDloc (i j : Fin d) : LocallyIntegrableOn (fun x => F.dh i j x i) Q volume := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ Q
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
    exact ((hh i j).2.2 K hK i).integrable hp
  have hint (i j : Fin d) :
      IntegrableOn (fun x => F.dh i j x i * φ.partialDeriv j x) Q := by
    have hc : Continuous (fun x => φ.partialDeriv j x) :=
      (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport (fun x => φ.partialDeriv j x) :=
      φ.hasCompactSupport.fderiv_apply ℝ (basisVec j)
    have hsub : tsupport (fun x => φ.partialDeriv j x) ⊆ Q :=
      (tsupport_fderiv_apply_subset ℝ (basisVec j)).trans φ.tsupport_subset
    have h1 := (hDloc i j).integrableOn_compact_subset hsub hs
    have h2 : IntegrableOn (fun x => F.dh i j x i * φ.partialDeriv j x)
        (tsupport (fun x => φ.partialDeriv j x)) :=
      h1.mul_continuousOn hc.continuousOn hs
    have h3 : Integrable (fun x => F.dh i j x i * φ.partialDeriv j x) := by
      refine h2.integrable_of_forall_notMem_eq_zero fun x hx => ?_
      have h0 : φ.partialDeriv j x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0, mul_zero]
    exact h3.integrableOn
  have hsum : IntegrableOn
      (fun x => ∑ j, (∑ i, F.dh i j x i) * φ.partialDeriv j x) Q := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hint i j
  have he : (fun x => vecDot (matVecMul (ω.a x).transpose (F.drho x) + F.rho x • ω.b m x)
        (fun i => φ.partialDeriv i x)) =ᵐ[volume.restrict Q]
      fun x => ∑ j, (∑ i, F.dh i j x i) * φ.partialDeriv j x := by
    filter_upwards [hres] with x hx
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := congrFun hx j
    change matVecMul (ω.a x).transpose (F.drho x) j + F.rho x * ω.b m x j -
      ∑ i, F.dh i j x i = 0 at hj
    have hj' : matVecMul (ω.a x).transpose (F.drho x) j + F.rho x * ω.b m x j =
        ∑ i, F.dh i j x i := sub_eq_zero.mp hj
    change (matVecMul (ω.a x).transpose (F.drho x) j + F.rho x * ω.b m x j) *
      φ.partialDeriv j x = _
    rw [hj']
  refine ⟨hsum.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  refine Foundations.integral_columnDivergence_dot_grad_eq_zero hQ
    (H := F.h) (D := F.dh) (fun i j => ?_) (ae_of_all _ fun x i j => ?_) hDloc φ
  · exact (hh i j).2.1.restrict hQ (subset_univ _)
  · have := congrFun (congrFun (hskew x) j) i
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using this

end IsotropicDrift.Construction

end
