/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SmoothRightInverse
public import IsotropicDrift.Foundations.Bogovskii.DivergenceGraph
public import IsotropicDrift.Foundations.Bogovskii.ScalarL2Mass
import IsotropicDrift.Foundations.Bogovskii.AffineCurrentLinear
import IsotropicDrift.Foundations.Bogovskii.H10GraphBound
import IsotropicDrift.Foundations.Bogovskii.SmoothDivergenceGraph
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.TestSubmodule

/-!
# The \(L^2\) Bogovskiĭ inverse on a bounded star-shaped domain

The compact smooth affine construction extends from the
dense smooth-test submodule of scalar (L^2) to the complete
zero-boundary graph. Continuity preserves the divergence identity.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE
open Homogenization (H1WeakTestFunction h1WeakTestScalarL2Submodule
  h1WeakTestScalarL2Representative h1WeakTestScalarL2Representative_toScalarL2
  dense_h1WeakTestScalarL2Submodule)

private theorem smoothTest_toScalarL2_injective {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U) :
    Function.Injective (fun φ : H1WeakTestFunction U => φ.toScalarL2) := by
  intro φ ψ h
  have hp : (φ : Vec d → ℝ) =ᵐ[volumeOn U] (ψ : Vec d → ℝ) :=
    φ.coeFn_toScalarL2.symm.trans (by
      change φ.toScalarL2 = ψ.toScalarL2 at h
      rw [h]
      exact ψ.coeFn_toScalarL2)
  have hp' := Measure.eqOn_open_of_ae_eq hp hU
    φ.smooth.continuous.continuousOn ψ.smooth.continuous.continuousOn
  have hfun : (φ : Vec d → ℝ) = ψ := by
    funext x
    by_cases hx : x ∈ U
    · exact hp' hx
    · rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (φ.support_subset hx')),
        image_eq_zero_of_notMem_tsupport (fun hx' => hx (ψ.support_subset hx'))]
  cases φ
  cases ψ
  cases hfun
  rfl

/-- A bounded linear map on a dense submodule extends with the same bound. -/
theorem exists_continuous_extension {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (S : Submodule ℝ E) (hDense : DenseRange S.subtype)
    (Λ : S →ₗ[ℝ] F) (B : ℝ) (hΛ : ∀ u : S, ‖Λ u‖ ≤ B * ‖(S.subtype u)‖) :
    ∃ T : E →L[ℝ] F, (∀ u : S, T (S.subtype u) = Λ u) ∧
      ∀ x : E, ‖T x‖ ≤ B * ‖x‖ := by
  let e : S →L[ℝ] E := S.subtypeL
  let A : S →L[ℝ] F := Λ.mkContinuous B hΛ
  let T := A.extend e
  have hT (u : S) : T (S.subtype u) = Λ u :=
    A.extend_eq hDense isUniformEmbedding_subtype_val.isUniformInducing u
  refine ⟨T, hT, ?_⟩
  exact isClosed_property hDense (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm))
    (fun u => hT u ▸ hΛ u)

private theorem exists_divergence_extension {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hUfin : volume U ≠ ⊤) (θL : ScalarLp U 2)
    (S : Submodule ℝ (ScalarLp U 2)) (hDense : DenseRange S.subtype)
    (Λ : S →ₗ[ℝ] (Fin d → H10Graph hU)) {B : ℝ}
    (hΛ : ∀ u : S, ‖Λ u‖ ≤ B * ‖(S.subtype u)‖)
    (hSmooth : ∀ u : S, w10pDivergenceCLM 2 hU (Λ u) =
      S.subtype u - scalarL2MassCLM hUfin (S.subtype u) • θL) :
    ∃ T : ScalarLp U 2 →L[ℝ] (Fin d → H10Graph hU),
      ∀ F : ScalarLp U 2,
        w10pDivergenceCLM 2 hU (T F) = F - (∫ x in U, F x) • θL ∧
          ‖T F‖ ≤ max B 0 * ‖F‖ := by
  let : NormedSpace ℝ (H1Graph U) :=
    Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (weakGradientGraph U 2).toSubmodule
  let : NormedSpace ℝ (H10Graph hU) :=
    Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (h10GraphClosedSubmodule hU).toSubmodule
  obtain ⟨T, hT, hTb⟩ := exists_continuous_extension
    (E := ScalarLp U 2) (F := Fin d → H10Graph hU) S hDense Λ B hΛ
  refine ⟨T, ?_⟩
  let P (F : ScalarLp U 2) :=
    w10pDivergenceCLM 2 hU (T F) = F - scalarL2MassCLM hUfin F • θL
  have hClosed : IsClosed {F | P F} :=
    isClosed_eq ((w10pDivergenceCLM 2 hU).continuous.comp T.continuous)
      (continuous_id.sub ((scalarL2MassCLM hUfin).continuous.smul continuous_const))
  have hOn (u : S) : P (S.subtype u) := by
    dsimp only [P]
    rw [hT]
    exact hSmooth u
  intro F
  refine ⟨?_, (hTb F).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  rw [← scalarL2MassCLM_apply hUfin]
  exact isClosed_property hDense hClosed hOn F

/-- The affine Bogovskiĭ construction extends to scalar (L^2) on an
open domain that is star-shaped with respect to a nonempty open set
of centres. The enclosing convex domain is used for the graph norm. -/
theorem exists_bogovskiiCLM_starShaped_L2 {d : ℕ} (hd : 0 < d)
    {U V B : Set (Vec d)} {D : ℝ} (hU : IsOpen U)
    (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V) (hVn : V.Nonempty)
    (hdiam : HasEuclideanDiameterLE V D) (hD : 0 ≤ D)
    (hB : IsOpen B) (hBn : B.Nonempty) (hBU : B ⊆ U)
    (hseg : ∀ y ∈ B, ∀ z ∈ U, segment ℝ y z ⊆ U) :
    ∃ θ : ScalarLp U 2, (∫ x in U, θ x) = 1 ∧
      ∃ (C₀ : ℝ) (T : ScalarLp U 2 →L[ℝ] (Fin d → H10Graph hU)), 0 ≤ C₀ ∧
        ∀ F : ScalarLp U 2,
          w10pDivergenceCLM 2 hU (T F) = F - (∫ x in U, F x) • θ ∧
            ‖T F‖ ≤ C₀ * ‖F‖ := by
  have hUfin : volume U ≠ ⊤ :=
    ((measure_mono hUV).trans_lt hV.isSobolevRegularDomain.volume_lt_top).ne
  obtain ⟨x₀, hx₀⟩ := hVn
  let M := D + vecEuclideanNorm x₀
  have hM : 0 ≤ M := add_nonneg hD (vecEuclideanNorm_nonneg _)
  have hUM (x : Vec d) (hx : x ∈ U) (i : Fin d) : |x i| ≤ M := by
    refine (abs_apply_le_vecEuclideanNorm x i).trans ?_
    have h := vecEuclideanNorm_add_le (x - x₀) x₀
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_left (hdiam (hUV hx) hx₀) _)
  obtain ⟨θ, C, hθ, hθc, hθs', hθone, hCtop, hsolve⟩ :=
    exists_affineCurrent_smooth_L2 hU.measurableSet hUfin hM hUM hB hBn hseg
  have hθs : tsupport θ ⊆ U := hθs'.trans hBU
  let hθL : MemLp θ 2 (volumeOn U) := (hθ.continuous.memLp_of_hasCompactSupport hθc).restrict U
  let θL := hθL.toLp θ
  have hθint : (∫ x in U, θ x) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun hx' => hx (hθs hx')))]
    exact hθone
  refine ⟨θL, (integral_congr_ae hθL.coeFn_toLp).trans hθint, ?_⟩
  let S := h1WeakTestScalarL2Submodule (d := d) U
  let g (f : H1WeakTestFunction U) (i : Fin d) : WeakTestFunction U :=
    ⟨fun x => affineCurrent f.toFun θ x i,
      ((hsolve f.smooth f.compactSupport f.support_subset).1 i).1,
      ((hsolve f.smooth f.compactSupport f.support_subset).1 i).2.1,
      ((hsolve f.smooth f.compactSupport f.support_subset).1 i).2.2.1⟩
  let W (f : H1WeakTestFunction U) (i : Fin d) : H10Function U :=
    H10Function.ofContDiff hU (g f i).contDiff (g f i).hasCompactSupport (g f i).tsupport_subset
  let toGraph (f : H1WeakTestFunction U) (i : Fin d) : H10Graph hU :=
    (W f i).toH10Graph hU
  have htoGraph (f : H1WeakTestFunction U) (i : Fin d) :
      toGraph f i = smoothCompactlySupportedH1GraphToH10Graph hU (g f i) := rfl
  let rep (u : S) := h1WeakTestScalarL2Representative u
  have hrep (u : S) : (rep u).toScalarL2 = (u : ScalarLp U 2) :=
    h1WeakTestScalarL2Representative_toScalarL2 u
  let Λ : S →ₗ[ℝ] (Fin d → H10Graph hU) :=
    { toFun := fun u => toGraph (rep u)
      map_add' := by
        intro u v
        have hRep : rep (u + v) = (rep u).add (rep v) := by
          apply smoothTest_toScalarL2_injective hU
          change (rep (u + v)).toScalarL2 = ((rep u).add (rep v)).toScalarL2
          rw [hrep, H1WeakTestFunction.toScalarL2_add, hrep, hrep]
          rfl
        ext i : 1
        simp only [hRep, Pi.add_apply, htoGraph]
        apply Subtype.ext
        change smoothCompactlySupportedW1pGraphLinearMap (p := 2) hU (g ((rep u).add (rep v)) i) =
          smoothCompactlySupportedW1pGraphLinearMap (p := 2) hU (g (rep u) i) +
          smoothCompactlySupportedW1pGraphLinearMap (p := 2) hU (g (rep v) i)
        rw [← map_add]
        congr 1
        apply WeakTestFunction.ext
        have h := affineCurrent_add (rep u).smooth (rep u).compactSupport
          (rep v).smooth (rep v).compactSupport hθ hθc
        funext x
        exact congrFun (congrFun h x) i
      map_smul' := by
        intro a u
        have hRep : rep (a • u) = (rep u).smul a := by
          apply smoothTest_toScalarL2_injective hU
          change (rep (a • u)).toScalarL2 = ((rep u).smul a).toScalarL2
          rw [hrep, H1WeakTestFunction.toScalarL2_smul, hrep]
          rfl
        ext i : 1
        simp only [hRep, RingHom.id_apply, Pi.smul_apply, htoGraph]
        apply Subtype.ext
        change smoothCompactlySupportedW1pGraphLinearMap (p := 2) hU (g ((rep u).smul a) i) =
          a • smoothCompactlySupportedW1pGraphLinearMap (p := 2) hU (g (rep u) i)
        rw [← map_smul]
        congr 1
        apply WeakTestFunction.ext
        funext x
        exact congrFun (congrFun (affineCurrent_smul a (rep u).toFun θ) x) i }
  let K := max (((2 : ℝ) ^ d + 1) * D) 1 * d
  have hΛ (u : S) : ‖Λ u‖ ≤ (K * C.toReal) * ‖(S.subtype u)‖ := by
    have hpos : 0 ≤ (K * C.toReal) * ‖(S.subtype u)‖ := by
      dsimp only [K]
      positivity
    apply (pi_norm_le_iff_of_nonneg hpos).2
    intro i
    let f := rep u
    have hfL : MemLp f.toFun 2 (volumeOn U) := f.memScalarL2
    have hbtop := ENNReal.mul_ne_top hCtop hfL.eLpNorm_ne_top
    have hgs := ((hsolve f.smooth f.compactSupport f.support_subset).1 i).2.2.2
    have hcoord (j : Fin d) :
        eLpNorm (fun x => (W f i).toH1Function.grad x j) 2 (volumeOn U) ≤
          C * eLpNorm f.toFun 2 (volumeOn U) := by
      rw [H10Function.ofContDiff_grad]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hgs j)
    refine (norm_h10Graph_le_of_coord_subset hd hU hV hUV hdiam hD (W f i) hbtop hcoord).trans_eq ?_
    rw [ENNReal.toReal_mul, ← mul_assoc]
    congr 1
    rw [Lp.norm_def]
    change (eLpNorm f.toFun 2 (volumeOn U)).toReal =
      (eLpNorm (⇑(u : ScalarLp U 2)) 2 (volumeOn U)).toReal
    rw [← hrep u, eLpNorm_congr_ae f.coeFn_toScalarL2]
  have hDense : DenseRange S.subtype :=
    (dense_h1WeakTestScalarL2Submodule hU hUfin).denseRange_val
  have hSmooth (u : S) :
      w10pDivergenceCLM 2 hU (Λ u) =
        S.subtype u - scalarL2MassCLM hUfin (S.subtype u) • θL := by
    rw [scalarL2MassCLM_apply]
    change w10pDivergenceCLM 2 hU (Λ u) =
      (u : ScalarLp U 2) - (∫ x in U, (u : ScalarLp U 2) x) • θL
    rw [← hrep u]
    let f := rep u
    have hf := f.coeFn_toScalarL2
    have hMass : (∫ x in U, f.toScalarL2 x) = ∫ x in U, f x := integral_congr_ae hf
    rw [hMass]
    apply Lp.ext
    have hdiv := w10pDivergenceCLM_affineCurrent_ae_eq hU f.smooth f.compactSupport
      f.support_subset hθ hθc hθs hθone (fun y hy z hz => hseg y (hθs' hy) z (f.support_subset hz)) (W f) (fun _ _ => rfl)
    filter_upwards [hdiv, hf, hθL.coeFn_toLp, Lp.coeFn_sub f.toScalarL2 ((∫ x in U, f x) • θL),
      Lp.coeFn_smul (∫ x in U, f x) θL] with x hx hx' hθx hsub hsmul
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hx', hθx]
    exact hx
  obtain ⟨T, hT⟩ := exists_divergence_extension hU hUfin θL S hDense Λ hΛ hSmooth
  exact ⟨max (K * C.toReal) 0, T, le_max_right _ _, hT⟩

/-- Specialization of the bounded star-shaped inverse to a bounded
convex domain, using the entire domain as the set of centres. -/
theorem exists_bogovskiiCLM_convex_L2 {d : ℕ} (hd : 0 < d) {U : Set (Vec d)}
    {D : ℝ} (hU : IsOpenBoundedConvexDomain U) (hUn : U.Nonempty)
    (hdiam : HasEuclideanDiameterLE U D) (hD : 0 ≤ D) :
    ∃ θ : ScalarLp U 2, (∫ x in U, θ x) = 1 ∧
      ∃ (C : ℝ) (T : ScalarLp U 2 →L[ℝ] (Fin d → H10Graph hU.isOpen)), 0 ≤ C ∧
        ∀ F : ScalarLp U 2,
          w10pDivergenceCLM 2 hU.isOpen (T F) = F - (∫ x in U, F x) • θ ∧
            ‖T F‖ ≤ C * ‖F‖ :=
  exists_bogovskiiCLM_starShaped_L2 hd hU.isOpen hU Subset.rfl hUn hdiam hD hU.isOpen
    hUn Subset.rfl (fun _ hy _ hz => hU.convex.segment_subset hy hz)

end IsotropicDrift.Foundations.Bogovskii
