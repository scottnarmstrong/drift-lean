/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall
import IsotropicDrift.Foundations.Clearing.GenerationSparsity
import IsotropicDrift.Foundations.Clearing.SourceSummability
import IsotropicDrift.Foundations.Clearing.Summability
import IsotropicDrift.Foundations.GradMax.SparseBalls
import PDEFoundation.Measure.BallVolume
import Mathlib.Analysis.MeanInequalities

/-! # Absorption in the removal sequence estimate -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE

private noncomputable def seqNorm {ι : Type*} [Fintype ι] (t : ℝ) (w x : ι → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i, w i * x i ^ t) ^ (1 / t)

private theorem seqNorm_mono {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    (w : ι → ℝ≥0∞) {x y : ι → ℝ≥0∞} (h : ∀ i, x i ≤ y i) :
    seqNorm t w x ≤ seqNorm t w y :=
  ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ =>
    mul_le_mul_right (ENNReal.rpow_le_rpow (h i) ht) _) (one_div_nonneg.mpr ht)

private theorem seqNorm_mul_add_le {ι : Type*} [Fintype ι] {t : ℝ} (ht : 1 ≤ t)
    (w x y : ι → ℝ≥0∞) (C : ℝ≥0∞) :
    seqNorm t w (fun i => C * (x i + y i)) ≤ C * (seqNorm t w x + seqNorm t w y) := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hroot := one_div_nonneg.mpr ht₀.le
  have hp : 1 / t * t = 1 := by rw [one_div, inv_mul_cancel₀ ht₀.ne']
  have hc : t * (1 / t) = 1 := by rw [one_div, mul_inv_cancel₀ ht₀.ne']
  have hterm (i : ι) (a : ℝ≥0∞) : (w i ^ (1 / t) * a) ^ t = w i * a ^ t := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht₀.le, ← ENNReal.rpow_mul, hp, ENNReal.rpow_one]
  have hn : seqNorm t w (fun i => x i + y i) ≤ seqNorm t w x + seqNorm t w y := by
    have h := ENNReal.Lp_add_le Finset.univ (fun i => w i ^ (1 / t) * x i)
      (fun i => w i ^ (1 / t) * y i) ht
    simp_rw [← mul_add, hterm] at h
    exact h
  have he : seqNorm t w (fun i => C * (x i + y i)) = C * seqNorm t w (fun i => x i + y i) := by
    unfold seqNorm
    simp_rw [ENNReal.mul_rpow_of_nonneg C _ ht₀.le, mul_left_comm (w _) (C ^ t), ← Finset.mul_sum]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hroot, ← ENNReal.rpow_mul, hc, ENNReal.rpow_one]
  rw [he]
  exact mul_le_mul_right hn _

private theorem absorb_le_half {X A θ : ℝ≥0∞} (hX : X < ∞) (hθ : θ ≤ 1 / 2)
    (h : X ≤ A + θ * X) : X ≤ 2 * A := by
  by_cases hA : A = ∞
  · simp [hA]
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h' : X ≤ A + (1 / 2) * X := h.trans (add_le_add_right (mul_le_mul_left hθ _) _)
  have htop := ENNReal.add_ne_top.mpr ⟨hA, ENNReal.mul_ne_top hhalf hX.ne⟩
  have hh := ENNReal.toReal_mono htop h'
  rw [ENNReal.toReal_add hA (ENNReal.mul_ne_top hhalf hX.ne),
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hh
  apply (ENNReal.toReal_le_toReal hX.ne (ENNReal.mul_ne_top (by norm_num) hA)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  linarith only [hh]

/-- Section 8. The scalar magnitudes of the local
corrections obey the absorbed sequence bound. The local right side is
the datum contribution and the field `Z` displayed in the paper. -/
theorem removal_absorbed_sequence_bound {d : ℕ} {s t q b a : ℝ}
    (hs : 1 ≤ s) (hst : s < t) (ht : 4 / 3 ≤ t) (htq : t ≤ q)
    (hscale : (d : ℝ) * (1 / s - 1 / t) = 1 / 4)
    (hb : 1 < b) (ha : 1 ≤ a) (hqa : q.HolderTriple a (Real.conjExponent b))
    (hat : a < Real.conjExponent t) (K : ℝ≥0∞) (hK : K < ∞) :
    ∃ C vStar : ℝ≥0∞, C < ∞ ∧ 0 < vStar ∧ vStar ≤ 1 / 2 ∧
    ∀ {ι : Type} [Fintype ι] (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ)
      (v : ℕ → ℝ≥0∞), (∀ i, 0 < ρ i) → (∑' k, v k ≤ vStar) →
      let B i := euclideanBall (p i) (2 * ρ i)
      let U k := ⋃ i : {i // j i = k}, B i.val
      let L i := ⋃ k : {k // k < j i}, U k.val
      let M := Finset.univ.sup (fun i => ENNReal.ofReal (ρ i))
      (∀ i l, i ≠ l → j i = j l → Disjoint (B i) (B l)) →
      (∀ i k, k < j i → volume (B i ∩ U k) ≤ v k * volume (B i)) →
      (∀ i l, j i < j l → ρ i ≤ (1 / 2) * ρ l) →
      ∀ (f G₀ : Vec d → ℝ) (h : ι → Vec d → ℝ),
        MemLp f (ENNReal.ofReal s) volume → MemLp G₀ (ENNReal.ofReal t) volume →
        (∀ i, MemLp (h i) (ENNReal.ofReal q) (volume.restrict (B i))) →
        (∀ i, Function.support (h i) ⊆ B i) →
        let G := (⋃ k, U k).indicator (fun x => |G₀ x|)
        let Z x := G x + ∑ i, (L i).indicator (fun _ => (1 : ℝ)) x * |h i x|
        (∀ i, avgLpNorm (ENNReal.ofReal q) (B i) (h i) ≤
          K * (ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) f +
            avgLpNorm (ENNReal.ofReal s) (B i) Z)) →
        (∑ i, volume (B i) * avgLpNorm (ENNReal.ofReal q) (B i) (h i) ^ t) ^ (1 / t) ≤
          C * (M ^ (3 / 4 : ℝ) * eLpNorm f (ENNReal.ofReal s) volume +
            eLpNorm G (ENNReal.ofReal t) volume) := by
  classical
  have hs₀ := zero_lt_one.trans_le hs
  have ht₁ := hs.trans_lt hst
  have ht₀ := zero_lt_one.trans ht₁
  have hrat : 1 < t / s := (one_lt_div hs₀).mpr hst
  obtain ⟨C₁, hC₁, hSparse⟩ := GradMax.sparseBall_avgLpNorm (d := d) (t / s) hrat
  obtain ⟨C₂, hC₂, hWeight⟩ := sparseBall_weighted_sum (d := d) ht₁ hb ha hqa hat
  obtain ⟨C₃, hC₃, hSource⟩ := removal_source_summability hs₀ hst ht hscale
  let P := max 1 (K * C₁ * C₂)
  let η := (1 / 2 : ℝ≥0∞) / P
  let vStar := min (1 / 2 : ℝ≥0∞) (η ^ b)
  have hP₀ : P ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  have hPt : P ≠ ∞ := (max_lt ENNReal.one_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hC₁) hC₂)).ne
  have hη₀ : 0 < η := ENNReal.div_pos (by norm_num) hPt
  have hb₀ := zero_lt_one.trans hb
  have hvStar₀ : 0 < vStar := lt_min (by norm_num) (ENNReal.rpow_pos_of_nonneg hη₀ hb₀.le)
  have hsmall : (K * C₁ * C₂) * vStar ^ (1 / b) ≤ 1 / 2 := by
    have hη : vStar ^ (1 / b) ≤ η := by
      have h := ENNReal.rpow_le_rpow (min_le_right (1 / 2) (η ^ b)) (one_div_nonneg.mpr hb₀.le)
      rw [← ENNReal.rpow_mul, show b * (1 / b) = 1 by rw [one_div, mul_inv_cancel₀ hb₀.ne'],
        ENNReal.rpow_one] at h
      exact h
    calc
      _ ≤ P * η := mul_le_mul' (le_max_right _ _) hη
      _ = _ := by
        change P * ((1 / 2) / P) = _
        rw [mul_comm, ENNReal.div_mul_cancel hP₀ hPt]
  let C := 2 * K * max C₁ C₃
  have hC : C < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hK) (max_lt hC₁ hC₃)
  refine ⟨C, vStar, hC, hvStar₀, min_le_left _ _, ?_⟩
  intro ι _ p ρ j v hρ hv B U L M hsame hvol hgap f G₀ h hf hG₀ hh hSupp G Z hLocal
  let w i := volume (B i)
  let m i := (L i).indicator (fun _ => (1 : ℝ))
  let X := seqNorm t w (fun i => avgLpNorm (ENNReal.ofReal q) (B i) (h i))
  let N (a : Vec d → ℝ) := eLpNorm a (ENNReal.ofReal t) volume
  let F := M ^ (3 / 4 : ℝ) * eLpNorm f (ENNReal.ofReal s) volume
  have hBm (i : ι) : MeasurableSet (B i) := (isOpen_euclideanBall _ _).measurableSet
  have hUm (k : ℕ) : MeasurableSet (U k) := MeasurableSet.iUnion fun i => hBm i.val
  have hLm (i : ι) : MeasurableSet (L i) := MeasurableSet.iUnion fun k => hUm k.val
  have hG : MemLp G (ENNReal.ofReal t) volume := hG₀.abs.indicator (MeasurableSet.iUnion hUm)
  let E i := B i \ L i
  obtain ⟨hE, hdE, hmNorm⟩ := removal_major_subsets p ρ j v vStar hρ hv (min_le_left _ _) b hb₀ hsame hvol
  have hBt (i : ι) : w i ≠ ∞ := volume_euclideanBall_ne_top _ (mul_nonneg (by norm_num) (hρ i).le)
  have hB₀ (i : ι) : w i ≠ 0 := (volume_euclideanBall_pos _ (mul_pos (by norm_num) (hρ i))).ne'
  have hlocalFinite (i : ι) : IsFiniteMeasure (volume.restrict (B i)) :=
    isFiniteMeasure_restrict.mpr (hBt i)
  have hm (i : ι) : MemLp (m i) (ENNReal.ofReal b) (volume.restrict (B i)) := by
    let _ := hlocalFinite i
    exact (memLp_const (1 : ℝ)).indicator (hLm i)
  have hex (i : ι) : MemLp (h i) (ENNReal.ofReal t) volume := by
    let _ := hlocalFinite i
    have he : (B i).indicator (h i) = h i := Set.indicator_eq_self.mpr (hSupp i)
    rw [← he]
    exact (memLp_indicator_iff_restrict (hBm i)).mpr
      ((hh i).mono_exponent (ENNReal.ofReal_le_ofReal htq))
  have hZ : MemLp Z (ENNReal.ofReal t) volume := by
    apply hG.add (memLp_finsetSum _ _)
    intro i _
    have h := (hex i).abs.indicator (hLm i)
    refine (memLp_congr_ae (ae_of_all _ fun x => ?_)).mp h
    by_cases hx : x ∈ L i
    · simp only [indicator_of_mem hx, one_mul, Pi.abs_apply]
    · simp only [indicator_of_notMem hx, zero_mul]
  have hZN : N Z ≤ N G + C₂ * vStar ^ (1 / b) * X := by
    have hm₀ (i : ι) (x : Vec d) : 0 ≤ m i x :=
      indicator_nonneg (fun _ _ => zero_le_one) x
    have hWeightBound :=
      hWeight p (fun i => 2 * ρ i) E m h (fun i => mul_pos (by norm_num) (hρ i))
        (fun i => (hE i).1) (fun i => (hE i).2.1) hdE (fun i => (hE i).2.2)
        hm₀ hm hh hSupp
    let J (x : Vec d) : ℝ := ∑ i, m i x * |h i x|
    let M₀ := ⨆ i, avgLpNorm (ENNReal.ofReal b) (B i) (m i)
    have hmSup : M₀ ≤ vStar ^ (1 / b) := iSup_le hmNorm
    have hJN : N J ≤ C₂ * M₀ * X := hWeightBound
    have hJN' : N J ≤ C₂ * vStar ^ (1 / b) * X :=
      hJN.trans (mul_le_mul_left (mul_le_mul_right hmSup _) _)
    have htri : N Z ≤ N G + N J :=
      eLpNorm_add_le (f := G) (g := J) (ENNReal.one_le_ofReal.mpr ht₁.le)
    exact htri.trans (add_le_add_right hJN' _)
  have hXfin : X < ∞ := by
    apply ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ht₀.le)
    apply ENNReal.sum_ne_top.mpr
    intro i _
    refine ENNReal.mul_ne_top (hBt i) (ENNReal.rpow_ne_top_of_nonneg ht₀.le ?_)
    exact ((hh i).smul_measure (ENNReal.inv_ne_top.mpr (hB₀ i))).eLpNorm_ne_top
  have hXS : X ≤ K * (C₃ * F + C₁ * N Z) := by
    have h := seqNorm_mono ht₀.le w hLocal
    refine h.trans ((seqNorm_mul_add_le ht₁.le w
      (fun i => ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) f)
      (fun i => avgLpNorm (ENNReal.ofReal s) (B i) Z) K).trans ?_)
    apply mul_le_mul_right
    apply add_le_add
    · exact (hSource p ρ j hρ hsame hgap f hf).trans_eq (mul_assoc _ _ _)
    · exact hSparse s t hs rfl p (fun i => 2 * ρ i) E Z (fun i => mul_pos (by norm_num) (hρ i))
        (fun i => (hE i).1) (fun i => (hE i).2.1) hdE (fun i => (hE i).2.2) hZ
  have hAbs : X ≤ K * (C₃ * F + C₁ * N G) + ((K * C₁ * C₂) * vStar ^ (1 / b)) * X := by
    refine hXS.trans (le_trans
      (mul_le_mul_right (add_le_add_right (mul_le_mul_right hZN _) _) _) ?_)
    simp only [mul_add]
    exact le_of_eq (by ac_rfl)
  change X ≤ C * (F + N G)
  calc
    _ ≤ 2 * (K * (C₃ * F + C₁ * N G)) := absorb_le_half hXfin hsmall hAbs
    _ ≤ 2 * (K * (max C₁ C₃ * F + max C₁ C₃ * N G)) :=
      mul_le_mul_right (mul_le_mul_right (add_le_add (mul_le_mul_left (le_max_right _ _) _)
        (mul_le_mul_left (le_max_left _ _) _)) _) _
    _ = _ := by rw [← mul_add]; simp only [C]; ac_rfl

end IsotropicDrift.Foundations.Clearing
