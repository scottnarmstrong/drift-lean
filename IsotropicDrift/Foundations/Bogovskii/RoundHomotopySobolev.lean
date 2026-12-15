/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RayGraph
public import IsotropicDrift.Foundations.Bogovskii.LpPatchInverse

/-!
# Zero-boundary Sobolev estimate for the round skew homotopy

For the Bogovskiĭ operators and Section 4 of an earlier version. The two scalar ray terms use the
same averaging density and have controlled weak first derivatives.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- At finite exponents above the dimension, the actual round kernel
gives a zero-boundary (W^{1,q}) skew potential and its weak first
derivatives satisfy a uniform bound for the given density and ball. -/
theorem exists_roundHomotopy_sobolev {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q)
    {c : Vec d} {R : ℝ} (hR : 0 < R)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c R) :
    let U := euclideanBall c R
    let p := ENNReal.ofReal q
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {J : Vec d → Vec d},
      (∀ i : Fin d, MemLp (fun x => J x i) p (volumeOn U)) →
      ∃ H : Fin d → Fin d → W1pFunction U p,
        (∀ i j, (H i j).HasSupportedSmoothApproximation) ∧
        (∀ i j, (⇑(H i j) : Vec d → ℝ) =ᵐ[volumeOn U] fun x => roundHomotopy c R θ J x i j) ∧
        ∀ i j k, eLpNorm (fun x => (H i j).grad x k) p (volumeOn U) ≤
          C * (eLpNorm (fun x => J x i) p (volumeOn U) + eLpNorm (fun x => J x j) p (volumeOn U)) := by
  let U := euclideanBall c R
  let hU := isOpen_euclideanBall c R
  let p := ENNReal.ofReal q
  have hq₂ : 2 < q := (show (2 : ℝ) ≤ d by exact_mod_cast hd).trans_lt hq
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  choose C T hC hT hAgree using fun i =>
    exists_roundRayValue_graph hd hq hR hθ hθc hθs i
  let B := ∑ i, C i
  have hCB (i : Fin d) : C i ≤ B :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, ?_⟩
  intro J hJ
  let F (i : Fin d) := (hJ i).toLp (fun x => J x i)
  let K (i j : Fin d) := T i (F j) - T j (F i)
  choose H hHA hH using fun (ij : Fin d × Fin d) =>
    exists_w10pGraphRepresentative hU (K ij.1 ij.2)
  refine ⟨fun i j => H (i, j), fun i j => hHA (i, j), ?_, ?_⟩
  · intro i j
    have hi := hAgree i (F j)
    have hj := hAgree j (F i)
    have hrep := (H (i, j)).coeFn_toW1pGraph_fst
    rw [hH (i, j)] at hrep
    have hsub := Lp.coeFn_sub (T i (F j)).1.1.1 (T j (F i)).1.1.1
    obtain ⟨Aᵢ, _, haᵢ⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs i
    obtain ⟨Aⱼ, _, haⱼ⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs j
    filter_upwards [hrep, hsub, hi, hj, ae_restrict_mem hU.measurableSet] with x hx hs hxi hxj hxu
    change (K i j).1.1.1 x = H (i, j) x at hx
    have he : (K i j).1.1.1 = (T i (F j)).1.1.1 - (T j (F i)).1.1.1 := rfl
    rw [← hx, he, hs, Pi.sub_apply, hxi, hxj]
    have hFi : (∫ z in U, roundHomotopyKernel θ x z i * F j z) =
        ∫ z in U, roundHomotopyKernel θ x z i * J z j := by
      apply integral_congr_ae
      filter_upwards [(hJ j).coeFn_toLp] with z hz
      rw [hz]
    have hFj : (∫ z in U, roundHomotopyKernel θ x z j * F i z) =
        ∫ z in U, roundHomotopyKernel θ x z j * J z i := by
      apply integral_congr_ae
      filter_upwards [(hJ i).coeFn_toLp] with z hz
      rw [hz]
    rw [hFi, hFj, ← integral_sub (haᵢ x hxu (hJ j)).1 (haⱼ x hxu (hJ i)).1]
    rfl
  · intro i j k
    have hbound := gradCoord_eLpNorm_toReal_le_graph (H (i, j)) k
    rw [hH (i, j)] at hbound
    have hnorm (i : Fin d) :
        ‖F i‖ = (eLpNorm (fun x => J x i) p (volumeOn U)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hJ i).coeFn_toLp]
    have h := hbound.trans ((norm_sub_le (T i (F j)) (T j (F i))).trans
      (add_le_add ((hT i (F j)).trans (mul_le_mul_of_nonneg_right (hCB i) (norm_nonneg _)))
        ((hT j (F i)).trans (mul_le_mul_of_nonneg_right (hCB j) (norm_nonneg _)))))
    rw [hnorm i, hnorm j] at h
    have hf := ((H (i, j)).gradMemLp k).eLpNorm_ne_top
    have hsum := ENNReal.add_ne_top.mpr ⟨(hJ i).eLpNorm_ne_top, (hJ j).eLpNorm_ne_top⟩
    apply (ENNReal.toReal_le_toReal hf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_add (hJ i).eLpNorm_ne_top (hJ j).eLpNorm_ne_top,
      mul_add, add_comm]
    exact h

end IsotropicDrift.Foundations.Bogovskii
