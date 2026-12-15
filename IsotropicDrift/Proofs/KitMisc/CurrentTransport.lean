/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.KitMisc.Sampling
public import IsotropicDrift.Foundations.Flattening.CurrentOrthogonality
import PDEFoundation.Analysis.HilbertDictionary

/-!
# Transport of flattened currents to native field representatives

The Hilbert-valued quotient is used for the adjoint. The kit reads its
native coordinates and uses zero-extended corrections on individual balls.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal BigOperators

namespace IsotropicDrift.Proofs.KitMisc

open Construction Foundations.Flattening

variable {d : ℕ} {Ω : Set (Vec d)} {Ls : Set (Label d)} {ζ : Label d → Vec d → ℝ}

theorem native_ae {q : Vec d → Vec d} (hq : GradMemLpOn Ω 2 q) :
    (fun x => (hq.toHilbertVectorLp x).toVec) =ᵐ[volumeOn Ω] q :=
  hq.coeFn_toHilbertVectorLp.mono fun _ hx => congrArg HilbertVec.toVec hx

theorem vecMemLp_native (Q : HilbertVectorLp Ω 2) :
    VecMemLp 2 Ω (fun x => (Q x).toVec) := by
  apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
  exact (Lp.memLp Q).ae_eq (ae_of_all _ fun x => (Vec.toHilbertVec_toVec (Q x)).symm)

theorem satisfiesCurrentEquation {q : Vec d → Vec d} {f : Vec d → ℝ}
    (hq : GradMemLpOn Ω 2 q) (hf : MemLp f 2 (volumeOn Ω))
    (hw : ∀ h : H10Function Ω, ∫ x in Ω, vecDot (q x) (h.grad x) = ∫ x in Ω, f x * h x) :
    SatisfiesCurrentEquation hq.toHilbertVectorLp (hf.toLp f) := by
  intro h
  calc
    _ = ∫ x in Ω, vecDot (q x) (h.grad x) :=
      integral_congr_ae ((native_ae hq).mono fun _ hx => congrArg (vecDot · _) hx)
    _ = ∫ x in Ω, f x * h x := hw h
    _ = _ := integral_congr_ae (hf.coeFn_toLp.symm.mono fun _ hx => congrArg (· * _) hx)

private theorem vecLpNorm_eq_hilbert {E : Set (Vec d)} (hE : E ⊆ Ω)
    {q : Vec d → Vec d} (Q : HilbertVectorLp Ω 2)
    (hq : (fun x => (Q x).toVec) =ᵐ[volumeOn E] q) :
    vecLpNorm 2 E q = eLpNorm ⇑Q 2 (volumeOn E) := by
  rw [vecLpNorm, ← eLpNorm_norm _ ((Lp.memLp Q).aestronglyMeasurable.mono_measure
    (Measure.restrict_mono_set _ hE))]
  exact eLpNorm_congr_ae (hq.mono fun x hx => by
    change vecEuclideanNorm (q x) = ‖Q x‖
    rw [← show (Q x).toVec = q x from hx, HilbertVec.norm_eq_vecEuclideanNorm])

private theorem ennreal_bound_of_toReal {C : ℝ} (hC : 0 < C) {a b c : ℝ≥0∞}
    (ha : a ≠ ∞) (hb : b ≠ ∞) (h : a.toReal ≤ C * (b.toReal + c.toReal)) :
    a ≤ ENNReal.ofReal C * (b + c) := by
  by_cases hc : c = ∞
  · rw [hc, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  · apply (ENNReal.toReal_le_toReal ha (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hb, hc⟩))).mp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ENNReal.toReal_add hb hc]

theorem currentEstimate [Fintype Ls] (h : FlatHyp Ω Ls ζ)
    {q : Vec d → Vec d} {f : Vec d → ℝ}
    (hq : GradMemLpOn Ω 2 q) (hf : MemLp f 2 (volumeOn Ω))
    (Q : HilbertVectorLp Ω 2) {C C' : ℝ} (hC : 0 < C) (hCC' : C ≤ C')
    (hest : ∀ E : Set (Vec d), MeasurableSet E → E ⊆ Ω → (samplingFamily h).ContainsMeetingBalls E →
      (eLpNorm ⇑Q 2 (volumeOn E)).toReal ≤ C *
        ((eLpNorm ⇑hq.toHilbertVectorLp 2 (volumeOn (E \ (samplingFamily h).coreUnion))).toReal +
          (eLpNorm (fun x => (samplingFamily h).radiusWeight x * hf.toLp f x) 2 (volumeOn E)).toReal))
    (E : Set (Vec d)) (hE : MeasurableSet E) (hEΩ : E ⊆ Ω)
    (hball : ∀ β ∈ Ls, (eBall β.center β.radius ∩ E).Nonempty → eBall β.center β.radius ⊆ E) :
    vecLpNorm 2 E (fun x => (Q x).toVec) ≤ ENNReal.ofReal C' *
      (vecLpNorm 2 (E \ flatK Ls ζ) q + eLpNorm (flatLambda Ls ζ * f) 2 (volumeOn E)) := by
  have hmeet : (samplingFamily h).ContainsMeetingBalls E := by
    intro i hi
    rw [samplingFamily_ball] at hi ⊢
    exact hball i i.property (inter_comm E _ ▸ hi)
  have he := hest E hE hEΩ hmeet
  rw [samplingFamily_coreUnion, samplingFamily_radiusWeight] at he
  have hfE : ⇑(hf.toLp f) =ᵐ[volumeOn E] f :=
    ae_mono (Measure.restrict_mono_set _ hEΩ) hf.coeFn_toLp
  have hw : (fun x => flatLambda Ls ζ x * hf.toLp f x) =ᵐ[volumeOn E] flatLambda Ls ζ * f :=
    hfE.mono fun x hx => congrArg (flatLambda Ls ζ x * ·) hx
  rw [eLpNorm_congr_ae hw] at he
  let E₀ := E \ flatK Ls ζ
  have hE₀ : E₀ ⊆ Ω := sdiff_subset.trans hEΩ
  have hμ : volumeOn E ≤ volumeOn Ω := Measure.restrict_mono_set _ hEΩ
  have hμ₀ : volumeOn E₀ ≤ volumeOn Ω := Measure.restrict_mono_set _ hE₀
  rw [vecLpNorm_eq_hilbert hEΩ Q EventuallyEq.rfl,
    vecLpNorm_eq_hilbert hE₀ hq.toHilbertVectorLp (ae_mono hμ₀ (native_ae hq))]
  exact (ennreal_bound_of_toReal hC ((Lp.memLp Q).mono_measure hμ).eLpNorm_ne_top
    ((Lp.memLp hq.toHilbertVectorLp).mono_measure hμ₀).eLpNorm_ne_top he).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCC') _)

theorem currentDecomposition [Fintype Ls] (h : FlatHyp Ω Ls ζ)
    {q : Vec d → Vec d} (hq : GradMemLpOn Ω 2 q) (Q : HilbertVectorLp Ω 2)
    (r : Ls → HilbertVectorLp Ω 2) (hsum : Q - hq.toHilbertVectorLp = ∑ i, r i)
    (hr : ∀ i, VanishesOff (volumeOn Ω) (closure ((samplingFamily h).ball i)) ⇑(r i) ∧
      ∀ v : H1Function ((samplingFamily h).ball i),
        (∫ x in (samplingFamily h).ball i, vecDot ((r i x).toVec) (v.grad x)) = 0) :
    ∃ R : Label d → Vec d → Vec d,
      (∀ᵐ x ∂volume.restrict Ω, (Q x).toVec - q x = ∑ᶠ β ∈ Ls, R β x) ∧
      ∀ β ∈ Ls, VecMemLp 2 univ (R β) ∧
        (∀ x, x ∉ closure (eBall β.center β.radius) → R β x = 0) ∧
        ∀ v : H1Function (eBall β.center β.radius),
          ∫ x in eBall β.center β.radius, vecDot (R β x) (v.grad x) = 0 := by
  classical
  let R (β : Label d) : Vec d → Vec d :=
    if hi : β ∈ Ls then (closure (eBall β.center β.radius)).indicator
      (fun x => (r ⟨β, hi⟩ x).toVec) else 0
  have hR (i : Ls) : R i.val =ᵐ[volumeOn Ω] fun x => (r i x).toVec := by
    have hvan := (hr i).1
    rw [samplingFamily_ball] at hvan
    filter_upwards [hvan] with x hx
    by_cases hmem : x ∈ closure (eBall i.val.center i.val.radius)
    · simp only [R, dite_eq_left i.property, indicator_of_mem hmem]
    · simp only [R, dite_eq_left i.property, indicator_of_notMem hmem, hx hmem]
      rfl
  refine ⟨R, ?_, ?_⟩
  · have hLp := Lp.coeFn_sub Q hq.toHilbertVectorLp
    rw [hsum] at hLp
    filter_upwards [hLp, Lp.coeFn_finsetSum Finset.univ r, native_ae hq, ae_all_iff.mpr hR]
      with x hx hxsum hqx hRx
    have hpoint : Q x - hq.toHilbertVectorLp x = ∑ i, r i x := by
      exact hx.symm.trans (hxsum.trans (Finset.sum_apply x _ _))
    rw [← finsum_subtype_eq_finsum_cond (fun β => β ∈ Ls), finsum_eq_sum_of_fintype]
    simp_rw [hRx]
    rw [← hqx]
    simpa only [Internal.toHilbert_symm_apply, map_sum, map_sub] using
      congrArg (Internal.toHilbert (d := d)).symm hpoint
  · intro β hβ
    let i : Ls := ⟨β, hβ⟩
    let L := eBall β.center β.radius
    have hclosure : closure L ⊆ Ω := (h.2.2.1 β hβ).2
    have hL : MeasurableSet L := by
      change MeasurableSet (eBall i.val.center i.val.radius)
      rw [← samplingFamily_ball h i]
      exact measurableSet_euclideanBall _ _
    simp only [R, dite_eq_left hβ]
    refine ⟨?_, fun x hx => indicator_of_notMem hx _, ?_⟩
    · intro j
      rw [Measure.restrict_univ, show (fun x => (closure L).indicator
        (fun x => (r i x).toVec) x j) = (closure L).indicator (fun x => (r i x).toVec j) by
          funext x
          by_cases hx : x ∈ closure L
          · rw [indicator_of_mem hx, indicator_of_mem hx]
          · rw [indicator_of_notMem hx, indicator_of_notMem hx]
            rfl, memLp_indicator_iff_restrict isClosed_closure.measurableSet]
      exact (vecMemLp_native (r i) j).mono_measure (Measure.restrict_mono_set _ hclosure)
    · have horth := (hr i).2
      rw [samplingFamily_ball] at horth
      intro v
      refine (integral_congr_ae ?_).trans (horth v)
      filter_upwards [ae_restrict_mem hL] with x hx
      rw [indicator_of_mem (subset_closure hx)]

end IsotropicDrift.Proofs.KitMisc
