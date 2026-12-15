/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineCurrentLp
public import IsotropicDrift.Foundations.Bogovskii.SmoothLpGraph
import IsotropicDrift.Foundations.Bogovskii.AffineCurrentLinear
import IsotropicDrift.Foundations.Bogovskii.ConvexL2Inverse
import IsotropicDrift.Foundations.Bogovskii.W1pGraphBound

/-!
# Sobolev completion of the weighted affine current

This includes the (1-s) weight of the skew homotopy.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Each smooth weighted affine component extends continuously into the
zero-boundary graph at a finite exponent greater than two. -/
theorem exists_weightedAffineCurrent_graph {d : ℕ} (hd : 0 < d) {U : Set (Vec d)}
    {q D M : ℝ} (hq : 2 < q) (hU : IsOpenBoundedConvexDomain U)
    (hdiam : HasEuclideanDiameterLE U D) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hUM : ∀ x ∈ U, ∀ i, |x i| ≤ M)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ U) {a : ℝ → ℝ} (ha : Measurable a)
    (hai : IntegrableOn a (Ioc 0 1)) (hab : ∀ s ∈ Ioc 0 1, |a s| ≤ 1) (i : Fin d) :
    let p := ENNReal.ofReal q
    letI : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
    ∃ (C : ℝ) (T : ScalarLp U p →L[ℝ] W10pGraph (p := p) hU.isOpen),
      0 ≤ C ∧ (∀ f, ‖T f‖ ≤ C * ‖f‖) ∧
      ∀ φ : WeakTestFunction U,
        (⇑((T (φ.toScalarLp p)).1.1.1) : Vec d → ℝ) =ᵐ[volumeOn U]
          fun x => weightedAffineCurrent a φ.toFun θ x i := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let : NormedSpace ℝ (W1pGraph U p) :=
    Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (weakGradientGraph U p).toSubmodule
  let : NormedSpace ℝ (W10pGraph (p := p) hU.isOpen) :=
    Submodule.normedSpace (𝕜 := ℝ) (R := ℝ)
      (w10pGraphClosedSubmodule (p := p) hU.isOpen).toSubmodule
  have H := fun j => exists_eLpNorm_classicalGradient_weightedAffineCurrent_le hd
    hU.isOpen.measurableSet hM hUM (by linarith) (ne_of_gt hq) hθ hθc hθs i j
  choose A hA hle using H
  let K := ∑ j, A j
  have hKt : K ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => hA j)
  let C := max (((2 : ℝ) ^ d + 1) * D) 1 * d * K.toReal
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hs (φ : WeakTestFunction U) := hasCompactSupport_weightedAffineCurrent_apply_of_segments
    a φ.hasCompactSupport hθc (fun _ hy _ hz => hU.convex.segment_subset (hθs hy) (φ.tsupport_subset hz)) i
  let g (φ : WeakTestFunction U) : WeakTestFunction U :=
    ⟨fun x => weightedAffineCurrent a φ.toFun θ x i,
      contDiff_weightedAffineCurrent_apply ha hai φ.contDiff φ.hasCompactSupport hθ hθc i,
      (hs φ).1, (hs φ).2⟩
  let L := weakTestScalarLpLinearMap (p := p) hU.isOpen
  let S := LinearMap.range L
  let E : WeakTestFunction U ≃ₗ[ℝ] S := LinearEquiv.ofInjective L
    (weakTestScalarLpLinearMap_injective hU.isOpen)
  let G : WeakTestFunction U →ₗ[ℝ] W10pGraph (p := p) hU.isOpen :=
    { toFun := fun φ => smoothCompactlySupportedW1pGraphToW10pGraph (p := p) hU.isOpen (g φ)
      map_add' := by
        intro φ ψ
        apply Subtype.ext
        change smoothCompactlySupportedW1pGraphLinearMap (p := p) hU.isOpen (g (φ + ψ)) =
          smoothCompactlySupportedW1pGraphLinearMap (p := p) hU.isOpen (g φ) +
          smoothCompactlySupportedW1pGraphLinearMap (p := p) hU.isOpen (g ψ)
        rw [← map_add]
        congr 1
        apply WeakTestFunction.ext
        funext x
        exact congrFun (congrFun (weightedAffineCurrent_add ha hai φ.contDiff φ.hasCompactSupport
          ψ.contDiff ψ.hasCompactSupport hθ hθc) x) i
      map_smul' := by
        intro k φ
        apply Subtype.ext
        change smoothCompactlySupportedW1pGraphLinearMap (p := p) hU.isOpen (g (k • φ)) =
          k • smoothCompactlySupportedW1pGraphLinearMap (p := p) hU.isOpen (g φ)
        rw [← map_smul]
        congr 1
        apply WeakTestFunction.ext
        funext x
        exact congrFun (congrFun (weightedAffineCurrent_smul a k φ.toFun θ) x) i }
  let Λ := G.comp E.symm.toLinearMap
  have he (u : S) : (E.symm u).toScalarLp p = S.subtype u := by
    rw [← weakTestScalarLpLinearMap_apply hU.isOpen]
    exact congrArg Subtype.val (E.apply_symm_apply u)
  have hΛ (u : S) : ‖Λ u‖ ≤ C * ‖S.subtype u‖ := by
    let φ := E.symm u
    have hf := φ.memLp_toFun p
    have hc (j : Fin d) :
        eLpNorm ((g φ).partialDeriv j) p (volumeOn U) ≤ K * eLpNorm φ.toFun p (volumeOn U) := by
      have hj : A j ≤ K := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)
      exact (hle j ha hab φ.contDiff φ.hasCompactSupport φ.tsupport_subset).trans (mul_le_mul_left hj _)
    refine (norm_smoothW10pGraph_le_of_coord hd hU.isOpen hU Subset.rfl hdiam hD (by linarith) (g φ)
      (ENNReal.mul_ne_top hKt hf.eLpNorm_ne_top) hc).trans_eq ?_
    rw [← he u, Lp.norm_def, eLpNorm_congr_ae (φ.coeFn_toScalarLp p), ENNReal.toReal_mul]
    dsimp only [C]
    ring
  have hS : DenseRange S.subtype := by
    apply Dense.denseRange_val
    change Dense (Set.range L)
    have e : (⇑L : WeakTestFunction U → ScalarLp U p) = fun f => f.toScalarLp p :=
      funext (weakTestScalarLpLinearMap_apply hU.isOpen)
    rw [e]
    exact denseRange_weakTest_toScalarLp hU.isOpen hU.isSobolevRegularDomain.volume_lt_top.ne
      ENNReal.ofReal_ne_top
  obtain ⟨T, hT, hTb⟩ := exists_continuous_extension (E := ScalarLp U p) (F := W10pGraph (p := p) hU.isOpen)
    S hS Λ C hΛ
  refine ⟨C, T, hC, hTb, fun φ => ?_⟩
  have hφ : S.subtype (E φ) = φ.toScalarLp p :=
    weakTestScalarLpLinearMap_apply hU.isOpen φ
  rw [← hφ, hT]
  have hΛφ : Λ (E φ) = G φ := by
    change G (E.symm (E φ)) = G φ
    rw [E.symm_apply_apply]
  rw [hΛφ]
  let z := W1pFunction.ofContDiff hU.isOpen ((g φ).contDiff.of_le (by simp)) (g φ).hasCompactSupport p
  change (⇑z.toW1pGraph.1.1 : Vec d → ℝ) =ᵐ[volumeOn U] z.toFun
  exact z.coeFn_toW1pGraph_fst

end IsotropicDrift.Foundations.Bogovskii
