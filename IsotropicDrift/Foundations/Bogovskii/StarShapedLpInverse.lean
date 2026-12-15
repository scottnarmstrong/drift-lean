/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineCurrentLp
public import IsotropicDrift.Foundations.Bogovskii.SmoothLpGraph
public import IsotropicDrift.Foundations.Bogovskii.ScalarLpMass
public import IsotropicDrift.Foundations.Bogovskii.DivergenceGraph
import IsotropicDrift.Foundations.Bogovskii.AffineCurrentLinear
import IsotropicDrift.Foundations.Bogovskii.ConvexL2Inverse
import IsotropicDrift.Foundations.Bogovskii.W1pGraphBound
import IsotropicDrift.Foundations.Bogovskii.SmoothDivergenceGraph
import IsotropicDrift.Foundations.Bogovskii.H10GraphBound
public import IsotropicDrift.Foundations.Bogovskii.FiniteMeasureLp

/-!
# Finite-exponent Bogovskiĭ inversion on star-shaped patches

The smooth affine current maps to the supported Sobolev graph.
The map extends linearly to all scalar (L^p) and the smooth
rank-one divergence identity passes through completion.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem ae_divergence_smooth_current {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ U) (hθone : ∫ x, θ x = 1) (f : WeakTestFunction U)
    (hseg : ∀ y ∈ tsupport θ, ∀ z ∈ tsupport f.toFun, segment ℝ y z ⊆ U)
    (g : Fin d → WeakTestFunction U) (hg : ∀ i x, g i x = affineCurrent f.toFun θ x i)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ⇑(w10pDivergenceCLM p hU (fun i => smoothCompactlySupportedW1pGraphToW10pGraph (p := p) hU (g i))) =ᵐ[volumeOn U]
      fun x => f x - (∫ z in U, f z) * θ x := by
  let w (i : Fin d) : H10Function U :=
    H10Function.ofContDiff hU (g i).contDiff (g i).hasCompactSupport (g i).tsupport_subset
  have hw (i : Fin d) (x : Vec d) : w i x = affineCurrent f.toFun θ x i := hg i x
  have hL2 := w10pDivergenceCLM_affineCurrent_ae_eq hU f.contDiff f.hasCompactSupport
    f.tsupport_subset hθ hθc hθs hθone hseg w hw
  have hD2 := coeFn_w10pDivergenceCLM_h10 hU w
  have hD := coeFn_w10pDivergenceCLM p hU
    (fun i => smoothCompactlySupportedW1pGraphToW10pGraph (p := p) hU (g i))
  have hRep (i : Fin d) :
      (fun x => ((smoothCompactlySupportedW1pGraph (p := p) hU (g i)).1.2 x) i) =ᵐ[volumeOn U]
        fun x => (w i).grad x i := by
    let z := W1pFunction.ofContDiff hU ((g i).contDiff.of_le (by simp)) (g i).hasCompactSupport p
    change (fun x => z.toW1pGraph.1.2 x i) =ᵐ[volumeOn U] _
    exact z.coeFn_toW1pGraph_snd_apply i
  filter_upwards [hL2, hD2, hD, ae_all_iff.mpr hRep] with x hx₂ hdx₂ hdx hrepx
  rw [hdx, ← hx₂, hdx₂]
  exact Finset.sum_congr rfl (fun i _ => hrepx i)

private theorem exists_lp_divergence_extension {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hUf : volume U ≠ ⊤) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (θ : ScalarLp U p) (S : Submodule ℝ (ScalarLp U p)) (hS : DenseRange S.subtype)
    (Λ : S →ₗ[ℝ] (Fin d → W10pGraph (p := p) hU)) (B : ℝ)
    (hΛ : ∀ u : S, ‖Λ u‖ ≤ B * ‖S.subtype u‖)
    [IsFiniteMeasure (volumeOn U)] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrp : r ≤ p) (hpt : p ≠ ⊤) (B₂ : ℝ)
    (hΛ₂ : ∀ (u : S) (i : Fin d),
      ‖scalarLpInclusion hrp hpt (w10pValueCLM hU p (Λ u i))‖ ≤
        B₂ * ‖scalarLpInclusion hrp hpt (S.subtype u)‖)
    (hdiv : ∀ u : S, w10pDivergenceCLM p hU (Λ u) =
      S.subtype u - scalarLpMassCLM hUf p (S.subtype u) • θ) :
    ∃ T : ScalarLp U p →L[ℝ] (Fin d → W10pGraph (p := p) hU),
      ∀ f : ScalarLp U p, w10pDivergenceCLM p hU (T f) = f - (∫ x in U, f x) • θ ∧
        ‖T f‖ ≤ B * ‖f‖ ∧ ∀ i,
          ‖scalarLpInclusion hrp hpt (w10pValueCLM hU p (T f i))‖ ≤
            B₂ * ‖scalarLpInclusion hrp hpt f‖ := by
  let : NormedSpace ℝ (W1pGraph U p) :=
    Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (weakGradientGraph U p).toSubmodule
  let : NormedSpace ℝ (W10pGraph (p := p) hU) :=
    Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (w10pGraphClosedSubmodule (p := p) hU).toSubmodule
  obtain ⟨T, hT, hTb⟩ := exists_continuous_extension
    (E := ScalarLp U p) (F := Fin d → W10pGraph (p := p) hU) S hS Λ B hΛ
  let P (f : ScalarLp U p) :=
    w10pDivergenceCLM p hU (T f) = f - scalarLpMassCLM hUf p f • θ
  have hClosed : IsClosed {f | P f} :=
    isClosed_eq ((w10pDivergenceCLM p hU).continuous.comp T.continuous)
      (continuous_id.sub ((scalarLpMassCLM hUf p).continuous.smul continuous_const))
  have hP (u : S) : P (S.subtype u) := by
    dsimp only [P]
    rw [hT]
    exact hdiv u
  refine ⟨T, fun f => ⟨?_, hTb f, ?_⟩⟩
  · rw [← scalarLpMassCLM_apply hUf p]
    exact isClosed_property hS hClosed hP f
  · intro i
    let J := scalarLpInclusion (U := U) hrp hpt
    let A := J.comp ((w10pValueCLM hU p).comp ((ContinuousLinearMap.proj i).comp T))
    have hc : IsClosed {f | ‖A f‖ ≤ B₂ * ‖J f‖} :=
      isClosed_le A.continuous.norm (continuous_const.mul J.continuous.norm)
    apply isClosed_property hS hc _ f
    intro u
    change ‖J (w10pValueCLM hU p (T (S.subtype u) i))‖ ≤ B₂ * ‖J (S.subtype u)‖
    rw [hT]
    exact hΛ₂ u i

/-- On a bounded open set that is star-shaped about an open set of
centres, the Bogovskiĭ current extends to finite (L^q) for every
exponent other than two as a bounded linear operator into the zero-boundary
graph. The simultaneous value norm can use the same exponent, or exponent
two when included by finite volume. -/
theorem exists_bogovskiiCLM_starShaped_finite {d : ℕ} (hd : 0 < d)
    {U V B : Set (Vec d)} {D q : ℝ} (hq : 1 < q) (hq₂ : q ≠ 2)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrp : r ≤ ENNReal.ofReal q) (hr : r = 2 ∨ r = ENNReal.ofReal q)
    (hU : IsOpen U) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V) (hVn : V.Nonempty)
    (hdiam : HasEuclideanDiameterLE V D) (hD : 0 ≤ D)
    (hB : IsOpen B) (hBn : B.Nonempty) (hBU : B ⊆ U)
    (hseg : ∀ y ∈ B, ∀ z ∈ U, segment ℝ y z ⊆ U) :
    let p := ENNReal.ofReal q
    letI : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
    ∃ θ : ScalarLp U p, (∫ x in U, θ x) = 1 ∧
      ∃ (C C₂ : ℝ) (T : ScalarLp U p →L[ℝ] (Fin d → W10pGraph (p := p) hU)),
        0 ≤ C ∧ 0 ≤ C₂ ∧
        ∀ f : ScalarLp U p, w10pDivergenceCLM p hU (T f) = f - (∫ x in U, f x) • θ ∧
          ‖T f‖ ≤ C * ‖f‖ ∧ ∀ i,
            eLpNorm (w10pValueCLM hU p (T f i)) r (volumeOn U) ≤ C₂.toNNReal *
              eLpNorm f r (volumeOn U) := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hUf : volume U ≠ ⊤ :=
    ((measure_mono hUV).trans_lt hV.isSobolevRegularDomain.volume_lt_top).ne
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hUf⟩
  obtain ⟨x₀, hx₀⟩ := hVn
  let M := D + vecEuclideanNorm x₀
  have hM : 0 ≤ M := add_nonneg hD (vecEuclideanNorm_nonneg _)
  have hUM (x : Vec d) (hx : x ∈ U) (i : Fin d) : |x i| ≤ M := by
    refine (abs_apply_le_vecEuclideanNorm x i).trans ?_
    have h := vecEuclideanNorm_add_le (x - x₀) x₀
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_left (hdiam (hUV hx) hx₀) _)
  obtain ⟨θ, hθ, hθc, hθs, _, hθone⟩ := exists_contDiff_integral_eq_one_tsupport_subset hB hBn
  let hθLp : MemLp θ p (volumeOn U) := (hθ.continuous.memLp_of_hasCompactSupport hθc).restrict U
  let θL := hθLp.toLp θ
  have hθint : (∫ x in U, θL x) = 1 := by
    rw [integral_congr_ae hθLp.coeFn_toLp, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun hx' => hx (hBU (hθs hx'))))]
    exact hθone
  refine ⟨θL, hθint, ?_⟩
  have hcoord (i j : Fin d) := exists_eLpNorm_classicalGradient_weightedAffineCurrent_le hd
    hU.measurableSet hM hUM hq hq₂ hθ hθc (hθs.trans hBU) i j
  choose A hA hAest using fun (ij : Fin d × Fin d) => hcoord ij.1 ij.2
  let C := ∑ ij, A ij
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun ij _ => hA ij)
  let g (f : WeakTestFunction U) (i : Fin d) : WeakTestFunction U :=
    ⟨fun x => affineCurrent f.toFun θ x i,
     contDiff_affineCurrent_apply f.contDiff f.hasCompactSupport hθ hθc i,
     (hasCompactSupport_affineCurrent_apply_of_segments f.hasCompactSupport hθc
       (fun y hy z hz => hseg y (hθs hy) z (f.tsupport_subset hz)) i).1,
     (hasCompactSupport_affineCurrent_apply_of_segments f.hasCompactSupport hθc
       (fun y hy z hz => hseg y (hθs hy) z (f.tsupport_subset hz)) i).2⟩
  let G : WeakTestFunction U →ₗ[ℝ] (Fin d → W10pGraph (p := p) hU) :=
    { toFun := fun f i => smoothCompactlySupportedW1pGraphToW10pGraph (p := p) hU (g f i)
      map_add' := by
        intro f f'
        ext i : 1
        apply Subtype.ext
        change smoothCompactlySupportedW1pGraphLinearMap (p := p) hU (g (f + f') i) =
          smoothCompactlySupportedW1pGraphLinearMap (p := p) hU (g f i) +
          smoothCompactlySupportedW1pGraphLinearMap (p := p) hU (g f' i)
        rw [← map_add]
        congr 1
        apply WeakTestFunction.ext
        funext x
        exact congrFun (congrFun (affineCurrent_add f.contDiff f.hasCompactSupport f'.contDiff
          f'.hasCompactSupport hθ hθc) x) i
      map_smul' := by
        intro a f
        ext i : 1
        apply Subtype.ext
        change smoothCompactlySupportedW1pGraphLinearMap (p := p) hU (g (a • f) i) =
          a • smoothCompactlySupportedW1pGraphLinearMap (p := p) hU (g f i)
        rw [← map_smul]
        congr 1
        apply WeakTestFunction.ext
        funext x
        exact congrFun (congrFun (affineCurrent_smul a f.toFun θ) x) i }
  let L := weakTestScalarLpLinearMap (p := p) hU
  let S := LinearMap.range L
  let E : WeakTestFunction U ≃ₗ[ℝ] S := LinearEquiv.ofInjective L
    (weakTestScalarLpLinearMap_injective hU)
  let Λ := G.comp E.symm.toLinearMap
  have he (u : S) : (E.symm u).toScalarLp p = S.subtype u := by
    rw [← weakTestScalarLpLinearMap_apply hU]
    exact congrArg Subtype.val (E.apply_symm_apply u)
  let K := max (((2 : ℝ) ^ d + 1) * D) 1 * d
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hΛ (u : S) : ‖Λ u‖ ≤ (K * C.toReal) * ‖S.subtype u‖ := by
    have hpos : 0 ≤ (K * C.toReal) * ‖S.subtype u‖ := by positivity
    apply (pi_norm_le_iff_of_nonneg hpos).mpr
    intro i
    let f := E.symm u
    have hf := f.memLp_toFun p
    have hCn : C * eLpNorm f.toFun p (volumeOn U) ≠ ⊤ := ENNReal.mul_ne_top hC hf.eLpNorm_ne_top
    have hS (j : Fin d) : A (i, j) ≤ C :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (i, j))
    have hc (j : Fin d) :
        eLpNorm ((g f i).partialDeriv j) p (volumeOn U) ≤ C * eLpNorm f.toFun p (volumeOn U) :=
      (hAest (i, j) measurable_const (fun _ _ => by norm_num) f.contDiff
        f.hasCompactSupport f.tsupport_subset).trans (mul_le_mul_left (hS j) _)
    refine (norm_smoothW10pGraph_le_of_coord hd hU hV hUV hdiam hD (by linarith) (g f i)
      hCn hc).trans_eq ?_
    have hfNorm : ‖S.subtype u‖ = (eLpNorm f.toFun p (volumeOn U)).toReal := by
      rw [← he u, Lp.norm_def, eLpNorm_congr_ae (f.coeFn_toScalarLp p)]
    rw [hfNorm, ENNReal.toReal_mul]
    dsimp only [K]
    ring
  choose A₂ hA₂ hA₂est using fun (ij : Fin d × Fin d) =>
    eLpNorm_classicalGradient_affineCurrent_apply_le_of_tsupport hU.measurableSet hUf
      hM hUM hθ hθc ij.1 ij.2
  let C₂ := ∑ ij, A₂ ij
  have hC₂ : C₂ ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun ij _ => hA₂ ij)
  have hΛ₂Two (hp₂ : 2 ≤ p) (u : S) (i : Fin d) :
      ‖scalarLpInclusion hp₂ ENNReal.ofReal_ne_top (w10pValueCLM hU p (Λ u i))‖ ≤
        (K * C₂.toReal) * ‖scalarLpInclusion hp₂ ENNReal.ofReal_ne_top (S.subtype u)‖ := by
    let J := scalarLpInclusion (U := U) hp₂ ENNReal.ofReal_ne_top
    let f := E.symm u
    let w := H10Function.ofContDiff hU (g f i).contDiff (g f i).hasCompactSupport (g f i).tsupport_subset
    have hfin := ENNReal.mul_ne_top hC₂ (f.memLp_toFun 2).eLpNorm_ne_top
    have hc (j : Fin d) :
        eLpNorm (fun x => w.grad x j) 2 (volumeOn U) ≤ C₂ * eLpNorm f.toFun 2 (volumeOn U) := by
      have hle : A₂ (i, j) ≤ C₂ :=
        Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (i, j))
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((hA₂est (i, j) f.contDiff f.hasCompactSupport f.tsupport_subset).trans (mul_le_mul_left hle _))
    have hg : (⇑(w10pValueCLM hU p (Λ u i)) : Vec d → ℝ) =ᵐ[volumeOn U] w := by
      rw [w10pValueCLM_apply]
      let z := W1pFunction.ofContDiff hU ((g f i).contDiff.of_le (by simp)) (g f i).hasCompactSupport p
      change (⇑z.toW1pGraph.1.1 : Vec d → ℝ) =ᵐ[volumeOn U] w
      exact z.coeFn_toW1pGraph_fst
    have hwNorm : ‖J (w10pValueCLM hU p (Λ u i))‖ ≤ ‖w.toH10Graph hU‖ := by
      rw [Lp.norm_def, show (⇑(J (w10pValueCLM hU p (Λ u i))) : Vec d → ℝ) = _ from
        coeFn_scalarLpInclusion hp₂ ENNReal.ofReal_ne_top _, eLpNorm_congr_ae hg]
      have h := w.toH1Function.toW1pFunction.coeFn_toW1pGraph_fst
      change (eLpNorm (⇑w.toW1pFunction) 2 (volumeOn U)).toReal ≤ _
      rw [← eLpNorm_congr_ae h, ← Lp.norm_def]
      exact norm_fst_le _
    have hfNorm : ‖J (S.subtype u)‖ = (eLpNorm f.toFun 2 (volumeOn U)).toReal := by
      rw [Lp.norm_def, show (⇑(J (S.subtype u)) : Vec d → ℝ) = _ from
        coeFn_scalarLpInclusion hp₂ ENNReal.ofReal_ne_top _, ← he u, eLpNorm_congr_ae (f.coeFn_toScalarLp p)]
    refine (hwNorm.trans (norm_h10Graph_le_of_coord_subset hd hU hV hUV hdiam hD w hfin hc)).trans_eq ?_
    rw [hfNorm, ENNReal.toReal_mul]
    dsimp only [K]
    ring

  let B₂ := max (K * C.toReal) (K * C₂.toReal)
  let J := scalarLpInclusion (U := U) hrp ENNReal.ofReal_ne_top
  have hΛ₂ (u : S) (i : Fin d) :
      ‖J (w10pValueCLM hU p (Λ u i))‖ ≤ B₂ * ‖J (S.subtype u)‖ := by
    rcases hr with h | h
    · have hk : 2 ≤ p := h ▸ hrp
      have hv (f : ScalarLp U p) :
          ‖J f‖ = ‖scalarLpInclusion hk ENNReal.ofReal_ne_top f‖ := by
        simp only [J, Lp.norm_def, coeFn_scalarLpInclusion, h]
      rw [hv, hv]
      exact (hΛ₂Two hk u i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · have h := show r = p from h
      have hv (f : ScalarLp U p) : ‖J f‖ = ‖f‖ := by
        simp only [J, Lp.norm_def, coeFn_scalarLpInclusion, h]
      rw [hv, hv, w10pValueCLM_apply]
      exact (norm_fst_le _).trans ((norm_le_pi_norm (Λ u) i).trans
        ((hΛ u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))))
  have hS : DenseRange S.subtype := by
    apply Dense.denseRange_val
    change Dense (Set.range L)
    have e : (⇑L : WeakTestFunction U → ScalarLp U p) = fun f => f.toScalarLp p :=
      funext (weakTestScalarLpLinearMap_apply hU)
    rw [e]
    exact denseRange_weakTest_toScalarLp (p := p) hU hUf ENNReal.ofReal_ne_top
  have hdiv (u : S) : w10pDivergenceCLM p hU (Λ u) =
      S.subtype u - scalarLpMassCLM hUf p (S.subtype u) • θL := by
    rw [scalarLpMassCLM_apply hUf, ← he u]
    let f := E.symm u
    have hf := f.coeFn_toScalarLp p
    have hm : (∫ x in U, f.toScalarLp p x) = ∫ x in U, f x := integral_congr_ae hf
    rw [hm]
    apply Lp.ext
    have hCdiv := ae_divergence_smooth_current hU hθ hθc (hθs.trans hBU) hθone f
      (fun y hy z hz => hseg y (hθs hy) z (f.tsupport_subset hz)) (g f) (fun _ _ => rfl) p
    filter_upwards [hCdiv, hf, hθLp.coeFn_toLp,
      Lp.coeFn_sub (f.toScalarLp p) ((∫ x in U, f x) • θL),
      Lp.coeFn_smul (∫ x in U, f x) θL] with x hx hfx hθx hs hsm
    change w10pDivergenceCLM p hU
      (fun i => smoothCompactlySupportedW1pGraphToW10pGraph (p := p) hU (g f i)) x = _
    rw [hx, hs, Pi.sub_apply, hsm, Pi.smul_apply, hfx, hθx]
    rfl
  obtain ⟨T, hT⟩ := exists_lp_divergence_extension hU hUf p θL S hS Λ (K * C.toReal) hΛ
    hrp ENNReal.ofReal_ne_top B₂ hΛ₂ hdiv
  have hK₂ : 0 ≤ B₂ := (mul_nonneg hK ENNReal.toReal_nonneg).trans (le_max_left _ _)
  refine ⟨_, _, T, mul_nonneg hK ENNReal.toReal_nonneg, hK₂, fun f => ⟨(hT f).1, (hT f).2.1, ?_⟩⟩
  intro i
  have H := (hT f).2.2 i
  simp only [Lp.norm_def, coeFn_scalarLpInclusion] at H
  have hf₂ := Lp.eLpNorm_ne_top (J f)
  have hw₂ := Lp.eLpNorm_ne_top (J (w10pValueCLM hU p (T f i)))
  simp only [J, coeFn_scalarLpInclusion] at hf₂ hw₂
  apply (ENNReal.toReal_le_toReal hw₂ (ENNReal.mul_ne_top ENNReal.coe_ne_top hf₂)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hK₂] using H

end IsotropicDrift.Foundations.Bogovskii
