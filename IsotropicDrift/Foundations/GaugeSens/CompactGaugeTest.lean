/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Foundations.Gauge.Defs
public import IsotropicDrift.Foundations.Gauge.LocalData
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.Gauge.IdentityH10
import IsotropicDrift.Foundations.Gauge.Integrability
import IsotropicDrift.Foundations.Gauge.SkewH10
import IsotropicDrift.Foundations.Truncation.CompositionTrace
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import PDEFoundation.Sobolev.H1.RepresentativeCongruence
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# A compact zero-trace test for the drift-free gauge equation

The weak testing step in Section 12.
-/

public section

open PDE MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.GaugeSens

variable {d : ℕ} {Q D : Set (Vec d)}

/-- The chosen weak gradient vanishes almost everywhere on an open set where the
function vanishes. -/
private theorem ae_grad_eq_zero_of_eqOn {U V : Set (Vec d)} (hV : IsOpen V) (hVU : V ⊆ U)
    (φ : H1Function U) (hφ : EqOn φ.toFun 0 V) :
    ∀ᵐ x ∂volumeOn V, φ.grad x = 0 := by
  let f := φ.restrict hV hVU
  have he₀ : f.toFun =ᵐ[volumeOn V] (0 : Vec d → ℝ) :=
    (ae_restrict_mem hV.measurableSet).mono fun x hx => hφ hx
  have hweak : HasWeakGradientOn V (0 : Vec d → ℝ) f.grad :=
    SobolevAdapt.hasWeakGradientOn_congr_ae f.hasWeakGradient he₀ EventuallyEq.rfl
  have hcoord (i : Fin d) : ∀ᵐ x ∂volumeOn V, f.grad x i = 0 := by
    apply HasWeakPartialDerivOn.ae_eq hV (locallyIntegrableOn_of_locallyIntegrable_restrict ((f.gradMemL2 i).locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (((0 : H1Function V).gradMemL2 i).locallyIntegrable (by norm_num))) (hweak i)
    exact (0 : H1Function V).hasWeakGradient i
  filter_upwards [ae_all_iff.2 hcoord] with x hx
  exact funext hx

/-- Section 12, the drift-free gauge identity for a compactly supported
zero-trace test of an original weak solution. -/
theorem gauge_weak_eq_of_compact_test (hd : 3 ≤ d) {a j : Vec d → Mat d}
    (ha : IsCGData Q a) (hD : IsOpen D) (hDQ : D ⊆ Q)
    {χ : Vec d → ℝ} {Dχ : Vec d → Vec d} {Dj : Fin d → Fin d → Vec d → Vec d}
    (hχ : W1pLoc D (ENNReal.ofReal (2 * d)) χ)
    (hwχ : HasWeakGradientOn D χ Dχ)
    (hDχ : ∀ i, MemLpLocOn D (ENNReal.ofReal (2 * d)) (fun x => Dχ x i))
    (hj : ∀ i k, W1pLoc D (ENNReal.ofReal (2 * d)) (fun x => j x i k))
    (hwj : ∀ i k, HasWeakGradientOn D (fun x => j x i k) (Dj i k))
    (hDj : ∀ i k, MemLpLocOn D (ENNReal.ofReal (2 * d)) (fun x => Dj i k x i))
    (hsk : ∀ x ∈ D, ∀ i k, j x i k = -j x k i)
    (u : H1Function Q)
    (hu : ∀ ψ : H10Function Q,
      (∫ x in Q, vecDot (matVecMul (a x) (u.grad x)) (ψ.grad x)) = 0)
    (φ : H10Function Q) (hφc : HasCompactSupport φ.toFun) (hφD : tsupport φ.toFun ⊆ D) :
    let E := fun x => gaugedDrift a 0 χ Dχ Dj x
    IntegrableOn (fun x => vecDot (matVecMul (gaugedCoeff a χ j x) (u.grad x)) (φ.grad x)) D ∧
      IntegrableOn (fun x => φ.toFun x * vecDot (E x) (u.grad x)) D ∧
      (∫ x in D, vecDot (matVecMul (gaugedCoeff a χ j x) (u.grad x)) (φ.grad x)) =
        -(∫ x in D, φ.toFun x * vecDot (E x) (u.grad x)) := by
  dsimp only
  let K := tsupport φ.toFun
  obtain ⟨W, hW, hKW, hWD, hWc⟩ :=
    exists_open_between_and_isCompact_closure hφc hD hφD
  have hWsub := subset_closure.trans hWD
  have hWQ := hWsub.trans hDQ
  have hfin : volume W ≠ ⊤ := ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨hQ, _, _, M, ha⟩ := isCGData_iff_exists_ellipticOn.mp ha
  obtain ⟨ρ, hρ, hρgrad⟩ := exists_w1pFunction_on_compact_subdomain hW hWc hWD hχ hwχ hDχ
  obtain ⟨ψ, hψ, hψgrad⟩ :=
    Truncation.exists_h10_of_compact_inside hW hφc hKW (φ.toH1Function.restrict hW hWQ)
      (fun x hx => image_eq_zero_of_notMem_tsupport hx.2)
  have htop {f : Vec d → ℝ} (hf : W1pLoc D (ENNReal.ofReal (2 * d)) f) :
      MemLpOn W ∞ f := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact (memLpLocOn_top_of_w1pLoc (by omega) hD (by linarith only [hd']) hf _ hWc hWD).mono_measure
      (Measure.restrict_mono_set _ subset_closure)
  have hmeas (i k : Fin d) : AEStronglyMeasurable (fun x => a x i k) (volumeOn W) :=
    ((continuous_id.matrix_elem i k).comp_aestronglyMeasurable ha.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono_set _ hWQ)
  have hbound := ae_mono (Measure.restrict_mono_set volume hWQ) ha.bound
  let b : Vec d → Vec d := 0
  have hb (i : Fin d) : MemLpOn W (ENNReal.ofReal (2 * d)) (fun x => b x i) := MemLp.zero
  have hDjW (i k : Fin d) : MemLpOn W (ENNReal.ofReal (2 * d)) (fun x => Dj i k x i) :=
    (hDj i k _ hWc hWD).mono_measure (Measure.restrict_mono_set _ subset_closure)
  have h := gauge_weak_identity_h10 hd hW hfin hmeas hbound ρ (hρ ▸ htop hχ) hb
    (fun i k => htop (hj i k)) (fun i k => (hwj i k).restrict hW hWsub) hDjW
    (fun x hx => hsk x (hWsub hx)) (u.restrict hW hWQ) ψ
  obtain ⟨⟨w, hw⟩, _, _, _, hi₃, hi₄, heq⟩ := h
  let p := ENNReal.ofReal (2 * (d : ℝ))
  let q := gaugeTestExponent d
  let : ENNReal.HolderTriple p q 2 := SobolevAdapt.holderTriple_two_mul_dim d hd
  let w' := SobolevAdapt.mulH1 hW hfin (gauge_two_le_exp hd) ρ (hρ ▸ htop hχ)
    ψ.toH1Function ((SobolevAdapt.memLp_sobolevConjugate_two_of_h10 hd ψ).mono_exponent
      (gaugeTestExponent_le hd))
  have hw' : w.toFun = w'.toFun := hw
  have hgradW : ∀ᵐ x ∂volumeOn W, w.grad x = w'.grad x := by
    have hh := fun i => H1Function.grad_coord_ae_eq_of_toFun_eq hW w.toH1Function w' hw' i
    filter_upwards [ae_all_iff.2 hh] with x hx
    exact funext hx
  have hsol : (∫ x in W, vecDot (matVecMul (a x) (u.grad x)) (w.grad x)) = 0 := by
    have he := hu (w.zeroExtend hQ hW hWQ)
    rw [H10Function.zeroExtend_grad] at he
    rwa [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQ.measurableSet hWQ
      (fun x hx => by simp [indicator_of_notMem hx.2, vecDot]),
      integral_congr_ae ((ae_restrict_mem hW.measurableSet).mono fun x hx => by
        rw [indicator_of_mem hx])] at he
  have hleft : (∫ x in W, vecDot (matVecMul (a x) (u.grad x))
      (fun i => ψ.toFun x * ρ.grad x i + ρ.toFun x * ψ.grad x i)) = 0 := by
    rw [← hsol]
    apply integral_congr_ae
    filter_upwards [hgradW] with x hx
    rw [hx]
    congr 1
    funext i
    exact add_comm _ _
  let f := fun x => vecDot (matVecMul (gaugedCoeff a χ j x) (u.grad x)) (φ.grad x)
  let g := fun x => φ.toFun x * vecDot (gaugedDrift a b χ Dχ Dj x) (u.grad x)
  have hF : (fun x => vecDot (matVecMul (gaugedCoeff a ρ.toFun j x) (u.grad x)) (ψ.grad x))
      =ᵐ[volumeOn W] f := by rw [hψgrad, H1Function.restrict_grad, hρ]
  have hG : (fun x => vecDot (fun i => ψ.toFun x * gaugedDrift a b ρ.toFun ρ.grad Dj x i)
      (u.grad x)) =ᵐ[volumeOn W] g := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    rw [hψ hx, H1Function.restrict_toFun, hρ, hρgrad]
    simp only [g, vecDot, Finset.mul_sum, mul_assoc]
  have hiF : IntegrableOn f W := hi₃.congr hF
  have hiG : IntegrableOn g W := hi₄.congr hG
  have hsum : (∫ x in W, f x) + (∫ x in W, g x) = 0 := by
    have hz : (fun x => vecDot (fun i => ρ.toFun x * ψ.toFun x * b x i) ((u.restrict hW hWQ).grad x)) =
        0 := by funext x; simp [b, vecDot]
    rw [hz] at heq
    simp only [Pi.zero_apply, add_zero, H1Function.restrict_grad] at heq
    rw [hleft] at heq
    rw [← integral_congr_ae hF, ← integral_congr_ae hG]
    exact (integral_add (f := fun x => vecDot (matVecMul (gaugedCoeff a ρ.toFun j x) (u.grad x))
      (ψ.grad x)) (g := fun x => vecDot (fun i => ψ.toFun x * gaugedDrift a b ρ.toFun ρ.grad Dj x i)
        (u.grad x)) hi₃ hi₄).symm.trans heq.symm
  have hφ0 : EqOn φ.toFun 0 (Q \ K) := fun _ hx => image_eq_zero_of_notMem_tsupport hx.2
  have hgrad0 := ae_grad_eq_zero_of_eqOn (hQ.sdiff (isClosed_tsupport _)) sdiff_subset
    φ.toH1Function hφ0
  have hgrad0' : ∀ᵐ x ∂volumeOn (D \ W), φ.grad x = 0 := ae_mono (Measure.restrict_mono_set volume
    (show D \ W ⊆ Q \ K from fun _ hx => ⟨hDQ hx.1, fun hk => hx.2 (hKW hk)⟩)) hgrad0
  have hf0 : ∀ᵐ x ∂volumeOn (D \ W), f x = 0 :=
    hgrad0'.mono fun x hx => by simp only [f, hx, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hg0 : ∀ᵐ x ∂volumeOn (D \ W), g x = 0 :=
    (ae_restrict_mem (hD.measurableSet.diff hW.measurableSet)).mono fun x hx => by
      simp only [g, hφ0 ⟨hDQ hx.1, fun hk => hx.2 (hKW hk)⟩, Pi.zero_apply, zero_mul]
  have hiFD : IntegrableOn f D := by
    rw [← sdiff_union_of_subset hWsub]
    exact IntegrableOn.union ((integrable_congr hf0).2 (integrable_zero _ _ _)) hiF
  have hiGD : IntegrableOn g D := by
    rw [← sdiff_union_of_subset hWsub]
    exact IntegrableOn.union ((integrable_congr hg0).2 (integrable_zero _ _ _)) hiG
  refine ⟨hiFD, hiGD, ?_⟩
  change (∫ x in D, f x) = -(∫ x in D, g x)
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hD.measurableSet.nullMeasurableSet hWsub
      ((ae_restrict_iff' (hD.measurableSet.diff hW.measurableSet)).mp hf0),
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hD.measurableSet.nullMeasurableSet hWsub
      ((ae_restrict_iff' (hD.measurableSet.diff hW.measurableSet)).mp hg0)]
  exact eq_neg_of_add_eq_zero_left hsum

end IsotropicDrift.Foundations.GaugeSens
