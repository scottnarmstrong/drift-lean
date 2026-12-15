/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Sobolev.W1p.Local
import IsotropicDrift.Foundations.RoughGradient.Estimate
import IsotropicDrift.Foundations.Gauge.Representative
import IsotropicDrift.Foundations.Neumann.RoundGradientLp
import PDEFoundation.PDE.DGNM.Bridge
import PDEFoundation.Sobolev.WeakDerivative.Congruence

/-!
# Interior regularity for the trace-one adjoint equation

Apply l.rough(ii) on the small balls in Section 13, then apply
the local Morrey embedding. The representative has the original weak
gradient and requires no regularity at the outer boundary.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

/-- The perturbative hypotheses for the coefficient field on arbitrarily
located interior balls give the continuous, locally W¹,²ᵈ representative
in Section 13. -/
theorem exists_continuous_rep_of_small_local_perturbations (d : ℕ) (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 2 ∧
    ∀ W : Set (Vec d), IsOpen W → Bornology.IsBounded W →
    ∀ (a : CoeffField d) (F : Vec d → Vec d),
      AEStronglyMeasurable a (volumeOn W) →
      (∀ i : Fin d, MemLp (fun x => F x i) (2 * d : ℕ) (volumeOn W)) →
      (∀ x ∈ W, ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ euclideanBall x r ⊆ W ∧
        ∃ k : Mat d, k.transpose = -k ∧
          ∀ᵐ y ∂volumeOn (euclideanBall x r), ∀ ξ : Vec d,
            vecEuclideanNorm (matVecMul (a y - κ • (1 + k)) ξ) ≤
              c₂ * κ * vecEuclideanNorm ξ) →
    ∀ u : H1Function W, MemLp u.toFun ∞ (volumeOn W) →
      IsWeakDivergenceFormSolutionOn (fun x => (a x).transpose) W u 0 (fun x => u x • F x) →
      ∃ v : H1Function W, v.toFun =ᵐ[volumeOn W] u.toFun ∧ v.grad = u.grad ∧
        ContinuousOn v.toFun W ∧ W1pLoc W (2 * d : ℕ) v.toFun ∧
        ∀ K : Set (Vec d), IsCompact K → K ⊆ W → ∀ i : Fin d,
          MemLp (fun x => v.grad x i) (2 * d : ℕ) (volumeOn K) := by
  obtain ⟨c₂, hc₂, hc₂', hrough⟩ := RoughGradient.exists_rough_gradient d hd
  refine ⟨c₂, hc₂, hc₂', ?_⟩
  intro W hW hWb a F ha hF hnear u hbounded hsol
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
  have hlocal (x : Vec d) (hx : x ∈ W) :
      ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
        ∀ i : Fin d, MemLp (fun y => u.grad y i) (2 * d : ℕ) (volumeOn V) := by
    obtain ⟨r, κ, hr, hκ, hBW, k, hk, hclose⟩ := hnear x hx
    let B := euclideanBall x r
    have hB : IsOpen B := isOpen_euclideanBall _ _
    let b := u.restrict hB hBW
    let μ := volumeOn B
    have hμ : μ ≤ volumeOn W := Measure.restrict_mono_set _ hBW
    have hb := hsol.restrict hW hB hBW
    have heq (φ : WeakTestFunction B) :
        (∫ y in B, vecDot (matVecMul (a y).transpose (b.grad y) + b y • F y) (φ.grad y)) =
          -(∫ y in B, vecDot ((0 : Vec d → Vec d) y) (φ.grad y)) +
            ∫ y in B, (0 : ℝ) * φ y := by
      obtain ⟨hi, h⟩ := hb φ
      simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] at h
      simp only [DGNM.vecDot_add_left, Pi.zero_apply, DGNM.vecDot_zero_left, integral_zero,
        zero_mul, neg_zero, add_zero]
      have hforce : IntegrableOn (fun y => vecDot (b y • F y) (φ.grad y)) B :=
        hi.forcing_integrable
      rw [integral_add hi.flux_integrable hforce, h]
      simp only [b, H1Function.restrict_toFun, neg_add_cancel]
    refine ⟨euclideanBall x (r / 2), isOpen_euclideanBall _ _,
      center_mem_euclideanBall x (half_pos hr), ?_⟩
    exact (hrough x r κ hr hκ k hk a (ha.mono_measure hμ) hclose
      F 0 (fun i => (hF i).mono_measure hμ) (fun _ => by
        change MemLp (0 : Vec d → ℝ) _ μ
        exact MemLp.zero)
      0 MemLp.zero b).2 (hbounded.mono_measure hμ) heq
  have hgrad (V : Set (Vec d)) (hV : IsOpen V) (hVC : IsCompact (closure V))
      (hVW : closure V ⊆ W) (i : Fin d) :
      MemLp (fun x => u.grad x i) (2 * d : ℕ) (volumeOn V) := by
    apply Neumann.memLpOn_of_local_on_closure hV (hVC.isBounded.subset subset_closure)
    intro x hx
    obtain ⟨B, hB, hxB, hmem⟩ := hlocal x (hVW hx)
    exact ⟨B, hB, hxB, memLpOn_mono inter_subset_right (hmem i)⟩
  have hW1 : W1pLoc W (2 * d : ℕ) u.toFun := by
    intro V hV hVC hVW
    have hVU : V ⊆ W := subset_closure.trans hVW
    let v := u.restrict hV hVU
    refine ⟨⟨v.toFun, v.grad, memLpOn_mono hVU (hbounded.mono_exponent le_top),
      hgrad V hV hVC hVW, v.hasWeakGradient⟩, Eventually.of_forall fun _ => rfl⟩
  have he : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨v, hv, hvcont⟩ := IsotropicDrift.Foundations.exists_continuousOn_of_w1pLoc (by omega) hW
    (show (d : ℝ) < 2 * d by linarith only [hd']) (he ▸ hW1)
  have hv₂ := u.memL2.ae_eq hv.symm
  have hloc {f : Vec d → ℝ} (hf : MemL2On W f) : LocallyIntegrableOn f W volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))
  let w : H1Function W :=
    { toFun := v
      grad := u.grad
      memL2 := hv₂
      gradMemL2 := u.gradMemL2
      hasWeakGradient := fun i => (u.hasWeakPartialDerivOn i).congr_value_ae hW.measurableSet
        (hloc u.memL2) (hloc hv₂) (hloc (u.gradMemL2 i)) hv.symm }
  refine ⟨w, hv, rfl, hvcont, hW1.congr_ae hv.symm, ?_⟩
  intro K hK hKW i
  obtain ⟨V, hV, hKV, hVW, hVC⟩ := exists_open_between_and_isCompact_closure hK hW hKW
  exact memLpOn_mono hKV (hgrad V hV hVC hVW i)

end IsotropicDrift.Foundations.UnitCore
