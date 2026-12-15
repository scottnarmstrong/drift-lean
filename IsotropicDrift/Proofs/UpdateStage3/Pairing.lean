/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.CauchySchwarz
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import IsotropicDrift.Proofs.UpdateStage3.Norms

/-!
# Stage 3: the pairing with `f_ν` (Section 11)

* `stage3_l2_add`: Minkowski's inequality in the squared-integral form;
* `stage3_pairing_cs`: for `f ∈ L²(U)` vanishing off `S₀ ⊆ U`,
  `|∫_U f·E| ≤ ‖f‖_{L²(U)} ‖E‖_{L²(S₀)}`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **Minkowski** for `L²` vector fields. -/
theorem stage3_l2_add {S : Set (Vec d)} {a b : Vec d → Vec d} (ha : VecMemLp 2 S a)
    (hb : VecMemLp 2 S b) :
    Real.sqrt (∫ x in S, vecNormSq (a x + b x)) ≤
      Real.sqrt (∫ x in S, vecNormSq (a x)) + Real.sqrt (∫ x in S, vecNormSq (b x)) := by
  set A := ∫ x in S, vecNormSq (a x) with hA
  set B := ∫ x in S, vecNormSq (b x) with hB
  have hA0 : 0 ≤ A := integral_nonneg fun x => vecNormSq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun x => vecNormSq_nonneg _
  have hia := stage3_integrableOn_vecNormSq ha
  have hib := stage3_integrableOn_vecNormSq hb
  have hiab := stage3_integrableOn_vecDot ha hb
  have hcs := stage3_cs ha hb
  have hpt : ∀ x, vecNormSq (a x + b x) =
      vecNormSq (a x) + 2 * vecDot (a x) (b x) + vecNormSq (b x) := by
    intro x
    change vecDot (a x + b x) (a x + b x) = vecDot (a x) (a x) + 2 * vecDot (a x) (b x) +
      vecDot (b x) (b x)
    rw [stage3_vecDot_add_left, stage3_vecDot_add_right, stage3_vecDot_add_right]
    have : vecDot (b x) (a x) = vecDot (a x) (b x) := by
      unfold vecDot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this]; ring
  have hint : ∫ x in S, vecNormSq (a x + b x) = A + 2 * (∫ x in S, vecDot (a x) (b x)) + B := by
    simp only [hpt]
    have i1 : IntegrableOn (fun x => vecNormSq (a x) + 2 * vecDot (a x) (b x)) S :=
      hia.add (hiab.const_mul 2)
    have e1 := integral_add (μ := volume.restrict S) i1 hib
    have e2 := integral_add (μ := volume.restrict S) hia (hiab.const_mul 2)
    have e3 := integral_const_mul (μ := volume.restrict S) (2 : ℝ) (fun x => vecDot (a x) (b x))
    linarith only [e1, e2, e3]
  have h0 : 0 ≤ ∫ x in S, vecNormSq (a x + b x) := integral_nonneg fun x => vecNormSq_nonneg _
  rw [hint] at h0 ⊢
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have := (abs_le.mp hcs).2
  nlinarith only [this, Real.sq_sqrt hA0, Real.sq_sqrt hB0]

/-- **The pairing with a field vanishing off `S₀`.** -/
theorem stage3_pairing_cs {U S0 : Set (Vec d)} (hU : MeasurableSet U) (hS0 : S0 ⊆ U)
    (hS0m : MeasurableSet S0) {f E : Vec d → Vec d} (hf : VecMemLp 2 U f)
    (hE : VecMemLp 2 S0 E) (hf0 : ∀ᵐ x ∂volume.restrict (U \ S0), f x = 0) :
    |∫ x in U, vecDot (f x) (E x)| ≤
      Real.sqrt (∫ x in U, vecNormSq (f x)) * Real.sqrt (∫ x in S0, vecNormSq (E x)) := by
  have hfS : VecMemLp 2 S0 f := fun i => (hf i).mono_measure (Measure.restrict_mono_set volume hS0)
  have hmU : MeasurableSet (U \ S0) := hU.diff hS0m
  have e : ∫ x in U, vecDot (f x) (E x) = ∫ x in S0, vecDot (f x) (E x) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU.nullMeasurableSet hS0 ?_
    have h0 := (ae_restrict_iff' hmU).mp hf0
    filter_upwards [h0] with x hx hxm
    rw [hx hxm, stage3_vecDot_zero_left]
  rw [e]
  refine (stage3_cs hfS hE).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  exact setIntegral_mono_set (stage3_integrableOn_vecNormSq hf)
    (ae_of_all _ fun x => vecNormSq_nonneg _) (ae_of_all _ hS0)

/-- The sum of two `L²` fields is `L²`. -/
theorem stage3_vecMemLp_add {S : Set (Vec d)} {a b : Vec d → Vec d} (ha : VecMemLp 2 S a)
    (hb : VecMemLp 2 S b) : VecMemLp 2 S (fun x => a x + b x) := fun i => (ha i).add (hb i)

/-- **The pairing estimate**: if `V = M + E₁ + ⋯ + E₅` on `S₀`, `f` vanishes off `S₀`, then
`|∫_U f·V - ∫_U f·M| ≤ ‖f‖_{L²(U)} Σ ‖E_i‖_{L²(S₀)}`. -/
theorem stage3_pairing_estimate {U S0 : Set (Vec d)} (hU : MeasurableSet U) (hS0 : S0 ⊆ U)
    (hS0m : MeasurableSet S0) {f V M E1 E2 E3 E4 E5 : Vec d → Vec d} (hf : VecMemLp 2 U f)
    (hV : VecMemLp 2 U V) (hM : VecMemLp 2 U M)
    (h1 : VecMemLp 2 S0 E1) (h2 : VecMemLp 2 S0 E2) (h3 : VecMemLp 2 S0 E3)
    (h4 : VecMemLp 2 S0 E4) (h5 : VecMemLp 2 S0 E5)
    (hf0 : ∀ᵐ x ∂volume.restrict (U \ S0), f x = 0)
    (hdec : ∀ᵐ x ∂volume.restrict S0,
      V x = M x + E1 x + E2 x + E3 x + E4 x + E5 x) {ε1 ε2 ε3 ε4 ε5 : ℝ}
    (hε1 : Real.sqrt (∫ x in S0, vecNormSq (E1 x)) ≤ ε1)
    (hε2 : Real.sqrt (∫ x in S0, vecNormSq (E2 x)) ≤ ε2)
    (hε3 : Real.sqrt (∫ x in S0, vecNormSq (E3 x)) ≤ ε3)
    (hε4 : Real.sqrt (∫ x in S0, vecNormSq (E4 x)) ≤ ε4)
    (hε5 : Real.sqrt (∫ x in S0, vecNormSq (E5 x)) ≤ ε5) :
    |(∫ x in U, vecDot (f x) (V x)) - ∫ x in U, vecDot (f x) (M x)| ≤
      Real.sqrt (∫ x in U, vecNormSq (f x)) * (ε1 + ε2 + ε3 + ε4 + ε5) := by
  have hD : VecMemLp 2 U (fun x => V x - M x) := fun i => (hV i).sub (hM i)
  have hDS : VecMemLp 2 S0 (fun x => V x - M x) := fun i =>
    (hD i).mono_measure (Measure.restrict_mono_set volume hS0)
  have hsplit : (∫ x in U, vecDot (f x) (V x)) - ∫ x in U, vecDot (f x) (M x) =
      ∫ x in U, vecDot (f x) (V x - M x) := by
    rw [← integral_sub (stage3_integrableOn_vecDot hf hV) (stage3_integrableOn_vecDot hf hM)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [stage3_vecDot_sub_right])
  rw [hsplit]
  refine (stage3_pairing_cs hU hS0 hS0m hf hDS hf0).trans ?_
  have hn : ∫ x in S0, vecNormSq (V x - M x) =
      ∫ x in S0, vecNormSq (E1 x + E2 x + E3 x + E4 x + E5 x) := by
    refine integral_congr_ae (hdec.mono fun x hx => ?_)
    simp only [hx]
    congr 1
    abel
  have m2 := stage3_l2_add h1 h2
  have h12 := stage3_vecMemLp_add h1 h2
  have m3 := stage3_l2_add h12 h3
  have h123 := stage3_vecMemLp_add h12 h3
  have m4 := stage3_l2_add h123 h4
  have h1234 := stage3_vecMemLp_add h123 h4
  have m5 := stage3_l2_add h1234 h5
  rw [hn]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  linarith only [m2, m3, m4, m5, hε1, hε2, hε3, hε4, hε5]

end IsotropicDrift.UpdateStage3
