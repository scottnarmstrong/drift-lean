/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.ConnectedBallCover
public import IsotropicDrift.Foundations.DeRham.ScalarCutoffSplit

/-!
# Scalar divergence correction on connected open sets

On the overlaps in the skew-potential construction the only obstruction is mean zero. Split the
compact scalar error on a finite connected ball cover, transfer
masses through overlaps, and add the local Bogovskii currents.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem has_divergence_add {d : ℕ} {V W : Vec d → Vec d} {f g : Vec d → ℝ}
    (hV : has_divergence V f) (hW : has_divergence W g)
    (hVi : ∀ i, Integrable (fun x => V x i)) (hWi : ∀ i, Integrable (fun x => W x i))
    (hfi : Integrable f) (hgi : Integrable g) :
    has_divergence (fun x => V x + W x) (f + g) := by
  intro φ
  have ht (F : Vec d → Vec d) (hF : ∀ i, Integrable (fun x => F x i)) :
      Integrable (fun x => ∑ i, F x i * φ.partialDeriv i x) := by
    apply integrable_finsetSum
    intro i _
    exact (hF i).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
  have hfφ : Integrable (fun x => f x * φ x) :=
    hfi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  have hgφ : Integrable (fun x => g x * φ x) :=
    hgi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [integral_add (ht V hVi) (ht W hWi), integral_add hfφ hgφ, hV φ, hW φ, neg_add]

private theorem integrable_of_memLp_compact {d : ℕ} {f : Vec d → ℝ} {K : Set (Vec d)} (hK : IsCompact K)
    (hfK : tsupport f ⊆ K) {q : ℝ≥0∞} (hq : 1 ≤ q) (hf : MemLp f q volume) :
    Integrable f :=
  memLp_one_iff_integrable.mp (hf.mono_exponent_of_measure_support_ne_top
    (s := K) (fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))) hK.measure_lt_top.ne hq)

private theorem exists_scalar_lift_on_ballUnion {d : ℕ} (hd : 2 ≤ d) {U : Set (Vec d)}
    (hU : ConnectedBallUnion U) {K : Set (Vec d)} (hK : IsCompact K) (hKU : K ⊆ U)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ S : Set (Vec d), IsCompact S ∧ S ⊆ U ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {f : Vec d → ℝ}, Measurable f → tsupport f ⊆ K → MemLp f (ENNReal.ofReal p) volume →
        (∫ x, f x) = 0 →
        ∃ V : Vec d → Vec d, Measurable V ∧ tsupport V ⊆ S ∧ has_divergence V f ∧
          MemLp (fun x => vecEuclideanNorm (V x)) (ENNReal.ofReal p) volume ∧
          eLpNorm (fun x => vecEuclideanNorm (V x)) (ENNReal.ofReal p) volume ≤
            C * eLpNorm f (ENNReal.ofReal p) volume := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  induction hU generalizing K with
  | @ball c R hR =>
    obtain ⟨θ, hθ, hθc, hθB, _, hθone⟩ := exists_smooth_probability_density
      (isOpen_euclideanBall c R) ⟨c, center_mem_euclideanBall c hR⟩
    let S := segmentRegion (tsupport θ) K
    have hS : IsCompact S := isCompact_segmentRegion hθc.isCompact hK
    have hSB : S ⊆ euclideanBall c R := by
      rintro x ⟨y, hy, z, hz, hx⟩
      exact (convex_euclideanBall c R).segment_subset (hθB hy) (hKU hz) hx
    obtain ⟨C, hC, hb⟩ := exists_eLpNorm_bogovskiiCurrent_le hd hθ.continuous hθc hR hθB hp
    refine ⟨S, hS, hSB, C, hC, ?_⟩
    intro f hfm hfK hfp hfzero
    have hfi := integrable_of_memLp_compact hK hfK hq hfp
    have hfc : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hfK
    obtain ⟨hVm, hVp, hVb⟩ := hb hfi hfc (hfK.trans hKU) hfp
    exact ⟨bogovskiiCurrent θ f, hVm, tsupport_bogovskiiCurrent_subset hθc hK hfK,
      has_divergence_bogovskiiCurrent (by omega) hθ.continuous hθc hθone hfi hfm hfc hfzero, hVp, hVb⟩
  | @union A B hA hB hAB ihA ihB =>
    obtain ⟨K₁, K₂, hK₁, hK₂, hK₁A, hK₂B, P, Q, hP, hQ, hsplit⟩ :=
      exists_meanZero_attachment_split hA.isOpen hB.isOpen hAB hK hKU hq ENNReal.ofReal_ne_top
    obtain ⟨S₁, hS₁, hS₁A, C₁, hC₁, hleft⟩ := ihA hK₁ hK₁A
    obtain ⟨S₂, hS₂, hS₂B, C₂, hC₂, hright⟩ := ihB hK₂ hK₂B
    let C := C₁ * P + C₂ * Q
    have hC : C < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hC₁ hP, ENNReal.mul_lt_top hC₂ hQ⟩
    refine ⟨S₁ ∪ S₂, hS₁.union hS₂, union_subset_union hS₁A hS₂B, C, hC, ?_⟩
    intro f hfm hfK hfp hfzero
    obtain ⟨f₁, f₂, hfadd, hf₁m, hf₂m, hf₁K, hf₂K, hf₁zero, hf₂zero, hf₁p, hf₂p, hf₁b, hf₂b⟩ :=
      hsplit hfm hfK hfp hfzero
    obtain ⟨V, hVm, hVs, hVdiv, hVp, hVb⟩ := hleft hf₁m hf₁K hf₁p hf₁zero
    obtain ⟨W, hWm, hWs, hWdiv, hWp, hWb⟩ := hright hf₂m hf₂K hf₂p hf₂zero
    have hVc : HasCompactSupport V := hS₁.of_isClosed_subset isClosed_closure hVs
    have hWc : HasCompactSupport W := hS₂.of_isClosed_subset isClosed_closure hWs
    have hD := has_divergence_add hVdiv hWdiv
      (integrable_coordinate_of_memLp_compact hp hVm hVc hVp)
      (integrable_coordinate_of_memLp_compact hp hWm hWc hWp)
      (integrable_of_memLp_compact hK₁ hf₁K hq hf₁p)
      (integrable_of_memLp_compact hK₂ hf₂K hq hf₂p)
    have hf : f₁ + f₂ = f := funext hfadd
    rw [hf] at hD
    let N := eLpNorm f q volume
    have hbound : eLpNorm (fun x => vecEuclideanNorm (V x + W x)) q volume ≤ C * N := by
      refine (eLpNorm_vec_add_le hq hVm hWm).trans ?_
      calc
        _ ≤ C₁ * (P * N) + C₂ * (Q * N) :=
          add_le_add (hVb.trans (mul_le_mul_right hf₁b _)) (hWb.trans (mul_le_mul_right hf₂b _))
        _ = _ := by dsimp only [C]; rw [add_mul, mul_assoc, mul_assoc]
    exact ⟨fun x => V x + W x, hVm.add hWm, tsupport_add_subset_closed hS₁.isClosed hS₂.isClosed hVs hWs,
      hD, hbound.trans_lt (ENNReal.mul_lt_top hC hfp.eLpNorm_lt_top), hbound⟩

/-- For data supported in a fixed compact subset of a connected open set,
there is a scalar divergence lift in finite Lp with support in a fixed
compact subset of the same set. -/
theorem exists_supported_scalar_lift_of_isPreconnected {d : ℕ} (hd : 2 ≤ d)
    {W K : Set (Vec d)} (hWo : IsOpen W) (hW : IsPreconnected W) (hWn : W.Nonempty)
    (hK : IsCompact K) (hKW : K ⊆ W) {p : ℝ} (hp : 1 ≤ p) :
    ∃ S : Set (Vec d), IsCompact S ∧ S ⊆ W ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {f : Vec d → ℝ}, Measurable f → tsupport f ⊆ K → MemLp f (ENNReal.ofReal p) volume →
        (∫ x, f x) = 0 →
        ∃ V : Vec d → Vec d, Measurable V ∧ tsupport V ⊆ S ∧ has_divergence V f ∧
          MemLp (fun x => vecEuclideanNorm (V x)) (ENNReal.ofReal p) volume ∧
          eLpNorm (fun x => vecEuclideanNorm (V x)) (ENNReal.ofReal p) volume ≤
            C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨U, hU, hKU, hUW⟩ := exists_connectedBallUnion_between_compact_open hK hKW hWo hW hWn
  obtain ⟨S, hS, hSU, C, hC, h⟩ := exists_scalar_lift_on_ballUnion hd hU hK hKU hp
  exact ⟨S, hS, hSU.trans hUW, C, hC, h⟩

end IsotropicDrift.Foundations.DeRham
