/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.Integrability
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.Gauge.Skew
import IsotropicDrift.Foundations.SobolevAdapt.Truncation
import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.Ch4.Compact

/-! # Drift divergence tested against compactly supported (H^1) functions

This is the extension used for the density energy test in the endgame.
-/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ} {V : Set (Vec d)}

private theorem integral_skew_divergence_h10 (hV : IsOpen V)
    {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hw : ∀ i j, HasWeakGradientOn V (fun x => h x i j) (Dh i j))
    (hDh : ∀ i j, MemL2On V (fun x => Dh i j x i))
    (hs : ∀ x ∈ V, ∀ i j, h x i j = -h x j i) (φ : H10Function V) :
    (∫ x in V, vecDot (fun j => ∑ i, Dh i j x i) (φ.toH1Function.grad x)) = 0 := by
  let J (x : Vec d) (j : Fin d) := ∑ i, Dh i j x i
  have hJ : MemVectorL2On V J := fun j => memLp_finsetSum _ fun i _ => hDh i j
  let ψ (n : ℕ) : WeakTestFunction V :=
    ⟨φ.approx n, φ.approx_smooth n, φ.approx_hasCompactSupport n, φ.approx_support_subset n⟩
  have hlim := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm
    hJ (fun n => (ψ n).grad_memVectorL2On) φ.toH1Function.gradMemL2 φ.tendsto_approx_grad
  have hloc (i j : Fin d) : LocallyIntegrableOn (fun x => Dh i j x i) V volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hDh i j).locallyIntegrable one_le_two)
  have hz (n : ℕ) : (∫ x in V, vecDot (J x) ((ψ n).grad x)) = 0 :=
    integral_columnDivergence_dot_grad_eq_zero hV hw
      ((ae_restrict_mem hV.measurableSet).mono fun x hx => hs x hx) hloc (ψ n)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hz n).symm)

/-- The drift-divergence identity paired with a compactly supported (H^1)
test, on any open set. Both flux-gradient products are integrable. -/
theorem gauge_drift_divergence_h1_compact (hd : 3 ≤ d) (hV : IsOpen V)
    {a h : Vec d → Mat d} {b Dρ : Vec d → Vec d} {ρ : Vec d → ℝ} {M : ℝ}
    {Dh : Fin d → Fin d → Vec d → Vec d}
    (ha : ∀ i j, AEStronglyMeasurable (fun x => a x i j) (volumeOn V))
    (hM : ∀ᵐ x ∂volumeOn V, ∀ z, vecEuclideanNorm (matVecMul (a x) z) ≤
      M * vecEuclideanNorm z)
    (hρ : W1pLoc V (ENNReal.ofReal (2 * d)) ρ)
    (hDρ : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dρ x i))
    (hb : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => b x i))
    (hw : ∀ i j, HasWeakGradientOn V (fun x => h x i j) (Dh i j))
    (hDh : ∀ i j, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dh i j x i))
    (hs : ∀ x ∈ V, ∀ i j, h x i j = -h x j i)
    (φ : H1Function V) (hφc : HasCompactSupport φ.toFun) (hφV : tsupport φ.toFun ⊆ V) :
    let F (x : Vec d) (j : Fin d) := matVecMul (a x).transpose (Dρ x) j + ρ x * b x j
    let G := gaugedDrift a b ρ Dρ Dh
    IntegrableOn (fun x => vecDot (F x) (φ.grad x)) V ∧
    IntegrableOn (fun x => vecDot (G x) (φ.grad x)) V ∧
    (∫ x in V, vecDot (F x) (φ.grad x)) = ∫ x in V, vecDot (G x) (φ.grad x) := by
  dsimp only
  let F (x : Vec d) (j : Fin d) := matVecMul (a x).transpose (Dρ x) j + ρ x * b x j
  let G := gaugedDrift a b ρ Dρ Dh
  let J (x : Vec d) (j : Fin d) := ∑ i, Dh i j x i
  change IntegrableOn (fun x => vecDot (F x) (φ.grad x)) V ∧
    IntegrableOn (fun x => vecDot (G x) (φ.grad x)) V ∧
    (∫ x in V, vecDot (F x) (φ.grad x)) = ∫ x in V, vecDot (G x) (φ.grad x)
  obtain ⟨W, hW, hφW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hφc hV hφV
  have hsub : W ⊆ V := subset_closure.trans hWV
  let w := φ.restrict hW hsub
  let v := Ch4Infra.toH10OfCompact hW w hφW hφc
    (fun x _ hx => image_eq_zero_of_notMem_tsupport hx)
  have hvg : v.toH1Function.grad = φ.grad := rfl
  let : IsFiniteMeasure (volumeOn W) :=
    ⟨by rw [volumeOn, Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hWc.measure_lt_top⟩
  have hLp {f : Vec d → ℝ} {p : ℝ≥0∞} (hf : MemLpLocOn V p f) : MemLpOn W p f :=
    (hf _ hWc hWV).mono_measure (Measure.restrict_mono_set _ subset_closure)
  have hA (i j : Fin d) : MemLpOn W ∞ (fun x => a x i j) :=
    (memLp_top_matrix_entry ha hM i j).mono_measure (Measure.restrict_mono_set _ hsub)
  have hρt := hLp (memLpLocOn_top_of_w1pLoc (by omega) hV (by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd']) hρ)
  have hFp (j : Fin d) : MemLpOn W (ENNReal.ofReal (2 * d)) (fun x => F x j) :=
    (memLp_finsetSum _ (fun i _ => (hA i j).fun_mul (hLp (hDρ i)))).add
      (hρt.fun_mul (hLp (hb j)))
  have hDh₂ (i j : Fin d) : MemL2On W (fun x => Dh i j x i) :=
    (hLp (hDh i j)).mono_exponent (gauge_two_le_exp hd)
  have hFw : MemVectorL2On W F := fun j => (hFp j).mono_exponent (gauge_two_le_exp hd)
  have hJw : MemVectorL2On W J := fun j => memLp_finsetSum _ fun i _ => hDh₂ i j
  have hzero := integral_skew_divergence_h10 hW (fun i j => (hw i j).restrict hW hsub)
    hDh₂ (fun x hx => hs x (hsub hx)) v
  rw [hvg] at hzero
  change (∫ x in W, vecDot (J x) (φ.grad x)) = 0 at hzero
  have hzero' : ∀ᵐ x ∂volume, x ∈ V \ W → φ.grad x = 0 :=
    ((ae_restrict_iff' hV.measurableSet).mp
      (SobolevAdapt.grad_ae_zero_on_level_set hV φ 0)).mono fun x hx hx' =>
      hx hx'.1 (image_eq_zero_of_notMem_tsupport (fun hh => hx'.2 (hφW hh)))
  have hl (P : Vec d → Vec d) : ∀ᵐ x ∂volume, x ∈ V \ W →
      vecDot (P x) (φ.grad x) = 0 := hzero'.mono fun x hx hx' => by
    simp only [hx hx', vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hi (P : Vec d → Vec d) (hP : MemVectorL2On W P) :
      IntegrableOn (fun x => vecDot (P x) (φ.grad x)) V :=
    (integrableOn_vecDot_of_memVectorL2On hP w.gradMemL2).of_ae_sdiff_eq_zero
      hV.measurableSet.nullMeasurableSet (hl P)
  have hiF := hi F hFw
  have hiJ := hi J hJw
  have he (x : Vec d) : vecDot (G x) (φ.grad x) =
      vecDot (F x) (φ.grad x) - vecDot (J x) (φ.grad x) := by
    simp only [vecDot, G, F, J, gaugedDrift, sub_mul, Finset.sum_sub_distrib]
  refine ⟨hiF, ?_, ?_⟩
  · simp only [he]
    exact hiF.sub hiJ
  · simp only [he, integral_sub hiF hiJ,
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hV.measurableSet.nullMeasurableSet hsub (hl J),
      hzero, sub_zero]

end IsotropicDrift.Foundations
