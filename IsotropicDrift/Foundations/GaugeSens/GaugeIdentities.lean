/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Foundations.GaugeSens.CompactGaugeTest
import IsotropicDrift.Foundations.Gauge.ChangeRepresentative
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import PDEFoundation.Ambient.Basis
import PDEFoundation.Sobolev.W1p.Mean
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-!
# The two local gauge identities for the cross terms

The paper, Section 12, `e.S.gauge`.
-/

public section

open PDE MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.GaugeSens

variable {d : ℕ} {Q D : Set (Vec d)}

private theorem local_const_weakGrad (c : ℝ) :
    HasWeakGradientOn D (fun _ => c) (fun _ => 0) := by
  convert HasWeakGradientOn.of_contDiff (U := D) (f := fun _ : Vec d => c) contDiff_const using 1
  funext x i
  simp

private theorem local_const (p : ℝ≥0∞) (c : ℝ) : W1pLoc D p (fun _ => c) := by
  intro W _ hW _
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hW.measure_lt_top).ne
  exact ⟨W1pFunction.const c, EventuallyEq.rfl⟩

private theorem local_zero (p : ℝ≥0∞) : MemLpLocOn D p (0 : Vec d → ℝ) :=
  fun _ _ _ => MemLp.zero

private theorem local_data {p : ℝ≥0∞} {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Construction.IsW1pLocOn D p f Df) :
    W1pLoc D p f ∧ HasWeakGradientOn D f Df ∧
      ∀ i, MemLpLocOn D p (fun x => Df x i) := by
  refine ⟨?_, hf.1, fun i K hK hKD => (hf.2 K hK hKD).2 i⟩
  intro W hW hWc hWD
  have hμ : volumeOn W ≤ volumeOn (closure W) := Measure.restrict_mono_set _ subset_closure
  obtain ⟨hval, hgrad⟩ := hf.2 (closure W) hWc hWD
  exact ⟨⟨f, Df, hval.mono_measure hμ, fun i => (hgrad i).mono_measure hμ,
    hf.1.restrict hW (subset_closure.trans hWD)⟩, EventuallyEq.rfl⟩

private theorem exists_continuous_skew (hd : 3 ≤ d) (hD : IsOpen D)
    {j : Vec d → Mat d} {Dj : Fin d → Fin d → Vec d → Vec d}
    (hj : ∀ i k, W1pLoc D (ENNReal.ofReal (2 * d)) (fun x => j x i k))
    (hwj : ∀ i k, HasWeakGradientOn D (fun x => j x i k) (Dj i k))
    (hsk : ∀ᵐ x ∂volumeOn D, (j x).transpose = -j x) :
    ∃ j' : Vec d → Mat d, j' =ᵐ[volumeOn D] j ∧
      (∀ i k, W1pLoc D (ENNReal.ofReal (2 * d)) (fun x => j' x i k)) ∧
      (∀ i k, HasWeakGradientOn D (fun x => j' x i k) (Dj i k)) ∧
      ∀ x ∈ D, ∀ i k, j' x i k = -j' x k i := by
  choose f hf hcont hW hgrad _ using fun i k =>
    exists_continuous_gauge_representative hd hD (hj i k) (hwj i k)
  let j' : Vec d → Mat d := fun x i k => f i k x
  refine ⟨j', ?_, hW, hgrad, ?_⟩
  · filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hf i)] with x hx
    exact Matrix.ext fun i k => hx i k
  · intro x hx i k
    have h : f i k =ᵐ[volumeOn D] fun y => -f k i y := by
      filter_upwards [hf i k, hf k i, hsk] with y hi hk hy
      rw [hi, hk]
      exact congrFun (congrFun hy k) i
    exact Measure.eqOn_open_of_ae_eq h hD (hcont i k) (hcont k i).neg hx

private theorem exists_positive_density (hd : 3 ≤ d) (hD : IsOpen D) (hDQ : D ⊆ Q)
    {aPlus aMinus j : Vec d → Mat d} (haMinus : IsCGData Q aMinus)
    {χ : Vec d → ℝ} {Dχ : Vec d → Vec d}
    (hχ : W1pLoc D (ENNReal.ofReal (2 * d)) χ) (hwχ : HasWeakGradientOn D χ Dχ)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volumeOn D, ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aPlus x)) ξ))
    (hrel : ∀ᵐ x ∂volumeOn D, 0 < χ x ∧ (j x).transpose = -j x ∧
      aPlus x = χ x • aMinus x - j x) :
    ∃ r : Vec d → ℝ, r =ᵐ[volumeOn D] χ ∧ ContinuousOn r D ∧
      W1pLoc D (ENNReal.ofReal (2 * d)) r ∧ HasWeakGradientOn D r Dχ ∧ ∀ x ∈ D, 0 < r x := by
  obtain ⟨_, _, _, M, ha⟩ := isCGData_iff_exists_ellipticOn.mp haMinus
  obtain ⟨r, hr, hcont, hSob, hw, _⟩ := exists_continuous_gauge_representative hd hD hχ hwχ
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have haBound : ∀ᵐ x ∂volumeOn D, ∀ ξ, vecEuclideanNorm (matVecMul (aMinus x) ξ) ≤
      M * vecEuclideanNorm ξ := ae_mono (Measure.restrict_mono_set _ hDQ) ha.bound
  have hlo : ∀ᵐ x ∂volumeOn D, lam / B ≤ r x := by
    let i : Fin d := ⟨0, by omega⟩
    filter_upwards [haBound, hr, hell, hrel] with x hb hx he h
    have hj : j x i i = 0 := by
      have hz := congrFun (congrFun h.2.1 i) i
      change j x i i = -j x i i at hz
      linarith only [hz]
    have hdiag : symmPart (aPlus x) i i = aPlus x i i := by
      change (aPlus x i i + aPlus x i i) / 2 = aPlus x i i
      ring
    have hlow := he (basisVec i)
    have hbasis : matVecMul (symmPart (aPlus x)) (basisVec i) i = symmPart (aPlus x) i i := by
      change Matrix.mulVec (symmPart (aPlus x)) (Pi.single i 1) i = _
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [vecNormSq_basisVec, mul_one, vecDot_basisVec_left, hbasis,
      hdiag, h.2.2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hj, sub_zero] at hlow
    have hm := (le_abs_self _).trans (abs_apply_le_of_norm_matVecMul_le hb i i)
    rw [hx, div_le_iff₀ hB]
    exact hlow.trans (mul_le_mul_of_nonneg_left (hm.trans (le_max_left _ _)) h.1.le)
  have hmax : r =ᵐ[volumeOn D] fun x => max (r x) (lam / B) :=
    hlo.mono fun _ hx => (max_eq_left hx).symm
  have hpt := Measure.eqOn_open_of_ae_eq hmax hD hcont (hcont.sup continuousOn_const)
  exact ⟨r, hr, hcont, hSob, hw, fun x hx =>
    (div_pos hlam hB).trans_le ((le_max_right _ _).trans_eq (hpt hx).symm)⟩

private theorem weak_diff (hd : 3 ≤ d) {a a' j : Vec d → Mat d}
    (ha : IsCGData Q a) (hD : IsOpen D) (hDQ : D ⊆ Q)
    {χ : Vec d → ℝ} {Dχ : Vec d → Vec d} {Dj : Fin d → Fin d → Vec d → Vec d}
    (hχ : W1pLoc D (ENNReal.ofReal (2 * d)) χ)
    (hwχ : HasWeakGradientOn D χ Dχ)
    (hDχ : ∀ i, MemLpLocOn D (ENNReal.ofReal (2 * d)) (fun x => Dχ x i))
    (hj : ∀ i k, W1pLoc D (ENNReal.ofReal (2 * d)) (fun x => j x i k))
    (hwj : ∀ i k, HasWeakGradientOn D (fun x => j x i k) (Dj i k))
    (hDj : ∀ i k, MemLpLocOn D (ENNReal.ofReal (2 * d)) (fun x => Dj i k x i))
    (hsk : ∀ x ∈ D, ∀ i k, j x i k = -j x k i)
    (ha' : gaugedCoeff a χ j =ᵐ[volumeOn D] a')
    (u : H1Function Q)
    (hu : ∀ ψ : H10Function Q, (∫ x in Q, vecDot (matVecMul (a x) (u.grad x)) (ψ.grad x)) = 0)
    (φ : H10Function Q) (hφc : HasCompactSupport φ.toFun) (hφD : tsupport φ.toFun ⊆ D) :
    (∫ x in D, vecDot (matVecMul (a' x - a x) (u.grad x)) (φ.grad x)) =
      -(∫ x in D, φ.toFun x * vecDot (gaugedDrift a 0 χ Dχ Dj x) (u.grad x)) := by
  obtain ⟨hi, _, he⟩ :=
    gauge_weak_eq_of_compact_test hd ha hD hDQ hχ hwχ hDχ hj hwj hDj hsk u hu φ hφc hφD
  have hcoeff : (fun x => vecDot (matVecMul (gaugedCoeff a χ j x) (u.grad x)) (φ.grad x))
      =ᵐ[volumeOn D] fun x => vecDot (matVecMul (a' x) (u.grad x)) (φ.grad x) :=
    ha'.mono fun x hx => congrArg (fun m => vecDot (matVecMul m (u.grad x)) (φ.grad x)) hx
  have hc : gaugedCoeff a (fun _ => 1) 0 = a := by
    funext x
    simp [gaugedCoeff]
  have hc' : gaugedDrift a 0 (fun _ => 1) 0 0 = 0 := by
    funext x i
    simp [gaugedDrift, matVecMul_apply]
  obtain ⟨hi₀, _, he₀⟩ := gauge_weak_eq_of_compact_test (j := 0) (Dχ := 0) (Dj := 0) hd ha hD hDQ
    (local_const _ 1) (local_const_weakGrad 1) (fun _ => local_zero _)
    (fun _ _ => local_const _ 0) (fun _ _ => local_const_weakGrad 0)
    (fun _ _ => local_zero _) (fun _ _ _ _ => by simp) u hu φ hφc hφD
  rw [hc] at hi₀ he₀
  simp [hc', vecDot] at he₀
  change (∫ x in D, dotProduct (Matrix.mulVec (a' x - a x) (u.grad x)) (φ.grad x)) = _
  simp only [Matrix.sub_mulVec, sub_dotProduct]
  have hi' : IntegrableOn (fun x => dotProduct (Matrix.mulVec (a' x) (u.grad x)) (φ.grad x)) D :=
    hi.congr hcoeff
  have hi₀' : IntegrableOn (fun x => dotProduct (Matrix.mulVec (a x) (u.grad x)) (φ.grad x)) D := hi₀
  rw [integral_sub hi' hi₀']
  change (∫ x in D, vecDot (matVecMul (a' x) (u.grad x)) (φ.grad x)) -
    (∫ x in D, vecDot (matVecMul (a x) (u.grad x)) (φ.grad x)) = _
  rw [← integral_congr_ae hcoeff]
  have hz : (∫ x in D, vecDot (matVecMul (a x) (u.grad x)) (φ.grad x)) = 0 := he₀
  rw [hz, sub_zero]
  exact he

/-- Section 12, `e.S.gauge`. The two divergence identities in weak form,
including zero-trace tests supported on a compact subset of the unchanged open set. -/
theorem gauge_sensitivity_weak_identities (hd : 3 ≤ d) (hD : IsOpen D) (hDQ : D ⊆ Q)
    {aPlus aMinus : Vec d → Mat d} (haPlus : IsCGData Q aPlus) (haMinus : IsCGData Q aMinus)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volumeOn D, ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aPlus x)) ξ) ∧
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aMinus x)) ξ))
    {χ : Vec d → ℝ} {Dχ : Vec d → Vec d} {j : Vec d → Mat d}
    {Dj : Fin d → Fin d → Vec d → Vec d}
    (hχ : Construction.IsW1pLocOn D (2 * d : ℕ) χ Dχ)
    (hj : ∀ i k, Construction.IsW1pLocOn D (2 * d : ℕ) (fun x => j x i k) (Dj i k))
    (hrel : ∀ᵐ x ∂volumeOn D, 0 < χ x ∧ (j x).transpose = -j x ∧
      aPlus x = χ x • aMinus x - j x)
    (uPlus uMinus : H1Function Q)
    (huPlus : ∀ ψ : H10Function Q,
      (∫ x in Q, vecDot (matVecMul (aPlus x) (uPlus.grad x)) (ψ.grad x)) = 0)
    (huMinus : ∀ ψ : H10Function Q,
      (∫ x in Q, vecDot (matVecMul (aMinus x) (uMinus.grad x)) (ψ.grad x)) = 0)
    (φ : H10Function Q) (hφc : HasCompactSupport φ.toFun) (hφD : tsupport φ.toFun ⊆ D) :
    let G := fun x k => matVecMul (aMinus x).transpose (Dχ x) k - ∑ i, Dj i k x i
    (∫ x in D, vecDot (matVecMul (aPlus x - aMinus x) (uMinus.grad x)) (φ.grad x)) =
      -(∫ x in D, φ.toFun x * vecDot (G x) (uMinus.grad x)) ∧
    (∫ x in D, vecDot (matVecMul (aPlus x - aMinus x) (uPlus.grad x)) (φ.grad x)) =
      -(∫ x in D, φ.toFun x * vecDot (fun i => G x i / χ x) (uPlus.grad x)) := by
  dsimp only
  have hp : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * d) := by
    have he : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by norm_cast
    rw [← he, ENNReal.ofReal_natCast]
  rw [hp] at hχ hj
  obtain ⟨hχ, hwχ, hDχ⟩ := local_data hχ
  have hj' := fun i k => local_data (hj i k)
  obtain ⟨r, hr, hrc, hWr, hwr, hpos⟩ := exists_positive_density hd hD hDQ haMinus hχ hwχ
    hlam (hell.mono fun _ hx ξ => (hx ξ).1) hrel
  obtain ⟨J, hJ, hWJ, hwJ, hsk⟩ := exists_continuous_skew hd hD
    (fun i k => (hj' i k).1) (fun i k => (hj' i k).2.1) (hrel.mono fun _ hx => hx.2.1)
  have hgauge : gaugedCoeff aMinus r J =ᵐ[volumeOn D] aPlus := by
    filter_upwards [hr, hJ, hrel] with x hx hJx h
    simpa only [gaugedCoeff, hx, hJx] using h.2.2.symm
  have hDj : ∀ i k l, MemLpLocOn D (ENNReal.ofReal (2 * d)) (fun x => Dj i k x l) :=
    fun i k => (hj' i k).2.2
  have hG : gaugedDrift aMinus 0 r Dχ Dj =
      fun x k => matVecMul (aMinus x).transpose (Dχ x) k - ∑ i, Dj i k x i := by
    funext x i
    simp [gaugedDrift]
  refine ⟨?_, ?_⟩
  · simpa only [hG] using weak_diff hd haMinus hD hDQ hWr hwr hDχ hWJ hwJ (fun i k => hDj i k i) hsk
      hgauge uMinus huMinus φ hφc hφD
  · obtain ⟨Dr, DJ, hWi, hwi, hDi, hWJi, hwJi, hDJi, hski, hchange⟩ :=
      gauge_change (a := aMinus) (hp := 0) (hm := J) (bp := 0) (bm := 0) hd hD
        (local_const _ 1) hWr (local_const_weakGrad 1) hwr
        (fun _ => local_zero _) hDχ hrc hpos (fun _ _ => local_const _ 0) hWJ
        (fun _ _ => local_const_weakGrad 0) hwJ (fun _ _ _ => local_zero _) hDj
        (fun _ _ _ _ => by simp) hsk
    let t : Vec d → ℝ := fun x => 1 / r x
    let K : Vec d → Mat d := fun x => 0 - t x • J x
    have hcoef : gaugedCoeff aPlus t K =ᵐ[volumeOn D] aMinus := by
      filter_upwards [hgauge, hchange] with x hx hy
      simpa only [gaugedCoeff, one_smul, Pi.zero_apply, sub_zero, t, K, ← hx] using hy.1.symm
    have hres : gaugedDrift aPlus 0 t Dr DJ =ᵐ[volumeOn D]
        fun x i => -(gaugedDrift aMinus 0 r Dχ Dj x i / χ x) := by
      filter_upwards [hr, hgauge, hchange] with x hxr hx hy
      funext i
      have he := hy.2 i
      change matVecMul (gaugedCoeff aMinus r J x).transpose (Dr x) i - ∑ k, DJ k i x k =
        gaugedDrift aMinus 0 (fun _ => 1) 0 0 x i -
          t x * gaugedDrift aMinus 0 r Dχ Dj x i - 1 * ((0 : Vec d → Vec d) x i - 0) at he
      rw [hx] at he
      simpa [gaugedDrift, t, hxr, matVecMul_apply, div_eq_inv_mul] using he
    have he := weak_diff hd haPlus hD hDQ hWi hwi hDi hWJi hwJi (fun i k => hDJi i k i)
      hski hcoef uPlus huPlus φ hφc hφD
    have hright : (fun x => φ.toFun x * vecDot (gaugedDrift aPlus 0 t Dr DJ x) (uPlus.grad x)) =ᵐ[volumeOn D]
        fun x => -(φ.toFun x * vecDot
          (fun i => gaugedDrift aMinus 0 r Dχ Dj x i / χ x) (uPlus.grad x)) := by
      filter_upwards [hres] with x hx
      simp [hx, vecDot, Finset.sum_neg_distrib]
    rw [integral_congr_ae hright, integral_neg, neg_neg] at he
    have hleft (x : Vec d) : vecDot (matVecMul (aMinus x - aPlus x) (uPlus.grad x)) (φ.grad x) =
        -vecDot (matVecMul (aPlus x - aMinus x) (uPlus.grad x)) (φ.grad x) := by
      change dotProduct (Matrix.mulVec (aMinus x - aPlus x) (uPlus.grad x)) (φ.grad x) =
        -dotProduct (Matrix.mulVec (aPlus x - aMinus x) (uPlus.grad x)) (φ.grad x)
      simp only [Matrix.sub_mulVec, sub_dotProduct]
      ring
    simp_rw [hleft] at he
    rw [integral_neg, neg_eq_iff_eq_neg] at he
    simpa only [hG] using he

end IsotropicDrift.Foundations.GaugeSens
