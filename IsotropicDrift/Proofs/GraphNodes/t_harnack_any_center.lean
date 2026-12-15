/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Proofs.CloseExtension.Harnack
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UnitB.HarnackCenter
import PDEFoundation.Measure.AffineVolume

/-!
# Graph node `t.harnack#any-center`

Section 4: by translating the ball and the hierarchy together, Theorem `t.harnack`
holds for a ball with any center.  `Construction.harnack_center` states this for a solution in
`H¹(B_{2s}(x))`; here the solution is in `H¹_loc(B_{2s}(x))`, as in `t.harnack`, with the same
constant `C_H(d)` for every center.

* `graphNode_isW1pLocOn_translate` translates a local Sobolev pair from `B_r(x)` to `B_r(0)`;
* `graphNode_harnack_any_center` is the theorem.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The test function `w ↦ φ (w - x)` on `B_r(x)`. -/
private noncomputable def graphNodeShiftTest (x : Vec d) {r : ℝ}
    (φ : WeakTestFunction (eBall (0 : Vec d) r)) : WeakTestFunction (eBall x r) where
  toFun := fun w => φ (w - x)
  contDiff := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport := by
    show HasCompactSupport (φ.toFun ∘ Homeomorph.subRight x)
    exact φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x)
  tsupport_subset := by
    intro w hw
    have hw' : w - x ∈ tsupport φ.toFun := by
      rw [show (fun w => φ (w - x)) = φ.toFun ∘ Homeomorph.subRight x by rfl,
        tsupport_comp_eq_preimage φ.toFun (Homeomorph.subRight x)] at hw
      exact hw
    have h := (harnack_mem_eBall_zero_iff_add (x := x)).mp (φ.tsupport_subset hw')
    simpa only [sub_add_cancel] using h

private theorem graphNodeShiftTest_apply (x : Vec d) {r : ℝ}
    (φ : WeakTestFunction (eBall (0 : Vec d) r)) (y : Vec d) :
    graphNodeShiftTest x φ (y + x) = φ y := by
  change φ (y + x - x) = φ y
  rw [add_sub_cancel_right]

private theorem graphNodeShiftTest_partialDeriv (x : Vec d) {r : ℝ}
    (φ : WeakTestFunction (eBall (0 : Vec d) r)) (i : Fin d) (y : Vec d) :
    (graphNodeShiftTest x φ).partialDeriv i (y + x) = φ.partialDeriv i y := by
  unfold WeakTestFunction.partialDeriv
  rw [show (graphNodeShiftTest x φ).toFun = fun w => φ.toFun (w - x) by rfl,
    fderiv_comp_sub, add_sub_cancel_right]

private theorem graphNode_integral_shift (x : Vec d) (r : ℝ) (f : Vec d → ℝ) :
    ∫ y in eBall (0 : Vec d) r, f (y + x) = ∫ w in eBall x r, f w :=
  (harnack_measurePreserving_add_eBall x r).integral_comp
    (Homeomorph.addRight x).measurableEmbedding f

/-- Translation by `x` carries a local Sobolev pair on `B_r(x)` to one on `B_r(0)`. -/
theorem graphNode_isW1pLocOn_translate {x : Vec d} {r : ℝ} {p : ℝ≥0∞} {h : Vec d → ℝ}
    {Dh : Vec d → Vec d} (hh : IsW1pLocOn (eBall x r) p h Dh) :
    IsW1pLocOn (eBall (0 : Vec d) r) p (fun y => h (y + x)) (fun y => Dh (y + x)) := by
  refine ⟨fun i => hasWeakPartialDerivOn_iff_forall_testFunction.mpr fun φ => ?_,
    fun K hK hKU => ?_⟩
  · have hold := hasWeakPartialDerivOn_iff_forall_testFunction.mp (hh.1 i)
      (graphNodeShiftTest x φ)
    rw [← graphNode_integral_shift, ← graphNode_integral_shift x r] at hold
    simpa only [graphNodeShiftTest_partialDeriv, graphNodeShiftTest_apply] using hold
  · have hmp := measurePreserving_addRight_restrict_translateSet x K
    have hK' : IsCompact (translateSet x K) := by
      rw [← image_addRight_eq_translateSet]
      exact hK.image (Homeomorph.addRight x).continuous
    have hKU' : translateSet x K ⊆ eBall x r := by
      intro w hw
      rw [mem_translateSet_iff_sub_mem] at hw
      simpa only [sub_add_cancel] using (harnack_mem_eBall_zero_iff_add (x := x)).mp (hKU hw)
    obtain ⟨h1, h2⟩ := hh.2 _ hK' hKU'
    exact ⟨h1.comp_measurePreserving hmp, fun i => (h2 i).comp_measurePreserving hmp⟩

/-- The weak adjoint equation translated from `B_r(x)` to `B_r(0)`. -/
private theorem graphNode_flux_shift {x : Vec d} {r : ℝ} {F : Vec d → Vec d}
    (hF : ∀ φ : WeakTestFunction (eBall x r),
      IntegrableOn (fun w => vecDot (F w) (fun i => φ.partialDeriv i w)) (eBall x r) ∧
        ∫ w in eBall x r, vecDot (F w) (fun i => φ.partialDeriv i w) = 0)
    (φ : WeakTestFunction (eBall (0 : Vec d) r)) :
    IntegrableOn (fun y => vecDot (F (y + x)) (fun i => φ.partialDeriv i y))
        (eBall (0 : Vec d) r) ∧
      ∫ y in eBall (0 : Vec d) r, vecDot (F (y + x)) (fun i => φ.partialDeriv i y) = 0 := by
  obtain ⟨hint, heq⟩ := hF (graphNodeShiftTest x φ)
  have he : (fun y => vecDot (F (y + x)) (fun i => φ.partialDeriv i y)) =
      fun y => (fun w => vecDot (F w)
        (fun i => (graphNodeShiftTest x φ).partialDeriv i w)) (y + x) := by
    funext y
    simp only [graphNodeShiftTest_partialDeriv]
  rw [he]
  refine ⟨?_, (graphNode_integral_shift x r _).trans heq⟩
  exact (harnack_measurePreserving_add_eBall x r).integrable_comp_of_integrable hint

/-- **`t.harnack` at an arbitrary center** (Section 4).  There is `C_H(d)` such
that for every admissible hierarchy `ℋ`, every center `x`, every `s > 0` with
`r̃_β ≤ 10^{-3} s` for the labels whose ball `B_{2.10 r̃_β}(x_β)` meets `U = B_{2s}(x)`, and every
positive `h ∈ H¹_loc(U)` solving `∇·(aᵗ∇h + h b) = 0` weakly in `U`, the essential oscillation of
`log h` over `B_{s/2}(x)` satisfies `e.harnack`. -/
theorem graphNode_harnack_any_center (hd : 3 ≤ d) :
    ∃ CH : ℝ, EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    EventuallyScales (K := K) (α := α) fun S _ =>
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ (x : Vec d) (s : ℝ), 0 < s →
      (∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall x (2 * s)).Nonempty →
        β.radius ≤ s / 10 ^ 3) →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
    ∀ (a : Vec d → Mat d) (b : Vec d → Vec d) (h : Vec d → ℝ) (Dh : Vec d → Vec d),
      AEStronglyMeasurable a (volume.restrict (eBall x (2 * s))) →
      (∃ M : ℝ, ∀ᵐ w ∂volume.restrict (eBall x (2 * s)), matOpNorm (a w) ≤ M) →
      (∀ᵐ w ∂volume.restrict (eBall x (2 * s)), ∀ ξ : Vec d,
        lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a w)) ξ)) →
      (∀ᵐ w ∂volume.restrict (eBall x (2 * s)),
        w ∈ (closure (ballUnion 1.60 H))ᶜ → matOpNorm (a w) ≤ 2 ∧ ∀ ξ : Vec d,
          1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a w)) ξ)) →
      (∀ i, MemLp (fun w => b w i) (2 * d : ℕ) (volume.restrict (eBall x (2 * s)))) →
      IsW1pLocOn (eBall x (2 * s)) 2 h Dh →
      (∀ᵐ w ∂volume.restrict (eBall x (2 * s)), 0 < h w) →
      (∀ φ : WeakTestFunction (eBall x (2 * s)),
        IntegrableOn (fun w => vecDot (matVecMul (a w).transpose (Dh w) + h w • b w)
            (fun i => φ.partialDeriv i w)) (eBall x (2 * s)) ∧
          ∫ w in eBall x (2 * s), vecDot (matVecMul (a w).transpose (Dh w) + h w • b w)
            (fun i => φ.partialDeriv i w) = 0) →
    ∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 ≤ N₂ →
      avgLpNorm (2 * d : ℕ) (eBall x (2 * s))
          ((closure (ballUnion 2.10 H))ᶜ.indicator fun w => vecEuclideanNorm (b w)) ≤
        ENNReal.ofReal N₁ →
      avgLpNorm (2 * d : ℕ) (eBall x (2 * s))
          ((eBall x (2 * s) \ (closure (ballUnion 2.10 H))ᶜ).indicator fun w =>
            Real.sqrt (vecDot (b w) (matVecMul (symmPart (a w))⁻¹ (b w)))) ≤
        ENNReal.ofReal N₂ →
      ∃ lo hi : ℝ,
        hi - lo ≤ CH * (1 + s * N₁ +
          lam ^ (-((4 * (d : ℝ) - 3) / (8 * d - 12))) * s * N₂) ∧
        ∀ᵐ w ∂volume.restrict (eBall x (s / 2)),
          lo ≤ Real.log (h w) ∧ Real.log (h w) ≤ hi := by
  obtain ⟨CH, hCH⟩ := harnack hd
  refine ⟨CH, ForHierarchyScales.mono (d := d) hCH ?_⟩
  intro _ _ S hS n H hH x s hs hrad lam hlam hlam1 a b h Dh hmeas hM hell hsharp hb hloc hpos
    hsol N₁ N₂ hN₁ hN₂ hN₁b hN₂b
  have hmp := harnack_measurePreserving_add_eBall x (2 * s)
  have hT : translateSet x (eBall (0 : Vec d) (2 * s)) = eBall x (2 * s) := by
    rw [harnack_translateSet_eBall, zero_add]
  have hae := fun {P : Vec d → Prop} (hP : ∀ᵐ w ∂volume.restrict (eBall x (2 * s)), P w) =>
    hmp.quasiMeasurePreserving.ae hP
  obtain ⟨M, hM'⟩ := hM
  obtain ⟨lo, hi, hband, hlog⟩ := hS n (harnack_shiftHier x H)
    (harnack_isAdmissibleHierarchy_shift x hH) s hs
    (by
      intro β' hβ' hne
      obtain ⟨β, hβ, rfl⟩ := harnack_shiftHier_mem_iff.mp hβ'
      obtain ⟨w, hw1, hw2⟩ := hne
      refine hrad β hβ ⟨w + x, ?_, harnack_mem_eBall_zero_iff_add.mp hw2⟩
      rw [harnack_mem_eBall_iff] at hw1 ⊢
      simpa [harnack_shiftLabel, sub_sub_eq_add_sub, add_sub_right_comm] using hw1)
    lam hlam hlam1 (fun w => a (w + x)) (fun w => b (w + x)) (fun w => h (w + x))
    (fun w => Dh (w + x))
    (hmeas.comp_measurePreserving hmp) ⟨M, hae hM'⟩ (hae hell)
    ((hae hsharp).mono fun w hw hmem => hw (by
      intro hcl
      exact hmem (harnack_mem_closure_ballUnion_shift.mpr hcl)))
    (fun i => (hb i).comp_measurePreserving hmp) (graphNode_isW1pLocOn_translate hloc)
    (hae hpos)
    (graphNode_flux_shift (F := fun w => matVecMul (a w).transpose (Dh w) + h w • b w) hsol)
    N₁ N₂ hN₁ hN₂
    (by
      have e2 := harnack_avgLpNorm_translateSet x (eBall (0 : Vec d) (2 * s))
        ((closure (ballUnion 2.10 H))ᶜ.indicator fun w => vecEuclideanNorm (b w)) (2 * d : ℕ)
      rw [hT] at e2
      rw [e2] at hN₁b
      exact (congrArg (avgLpNorm (2 * d : ℕ) (eBall (0 : Vec d) (2 * s)))
        (harnack_indicator_shift_compl_closure 2.10 x H
          (fun w => vecEuclideanNorm (b w)))).trans_le hN₁b)
    (by
      have e2 := harnack_avgLpNorm_translateSet x (eBall (0 : Vec d) (2 * s))
        ((eBall x (2 * s) \ (closure (ballUnion 2.10 H))ᶜ).indicator fun w =>
          Real.sqrt (vecDot (b w) (matVecMul (symmPart (a w))⁻¹ (b w)))) (2 * d : ℕ)
      rw [hT] at e2
      rw [e2] at hN₂b
      exact (congrArg (avgLpNorm (2 * d : ℕ) (eBall (0 : Vec d) (2 * s)))
        (harnack_indicator_shift_diff_closure 2.10 x H (2 * s) fun w =>
          Real.sqrt (vecDot (b w) (matVecMul (symmPart (a w))⁻¹ (b w))))).trans_le hN₂b)
  refine ⟨lo, hi, hband, ?_⟩
  have := (harnack_measurePreserving_sub_eBall x (s / 2)).quasiMeasurePreserving.ae hlog
  exact this.mono fun y hy => by simpa using hy

end IsotropicDrift.GraphNodes

end
