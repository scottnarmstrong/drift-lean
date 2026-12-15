/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.AnnularSystem
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall
import IsotropicDrift.Foundations.Clearing.GenerationSparsity
import IsotropicDrift.Foundations.Clearing.RemovalEstimate
import IsotropicDrift.Foundations.Clearing.RemovalPointwise
import IsotropicDrift.Foundations.Clearing.RemovalUnweighted
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.VectorForcingZeroExtension
import PDEFoundation.Measure.BallVolume

/-! # Quantitative bound for the final change of current -/

public section

open Set MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE

private theorem support_magnitude_subset {d : ℕ} {D : Set (Vec d)}
    {G : Vec d → Vec d} (hG : Function.support G ⊆ D) :
    Function.support (fun x => vecEuclideanNorm (G x)) ⊆ D := by
  intro x hx
  exact hG (fun hn => hx (vecEuclideanNorm_eq_zero_iff.mpr hn))

private theorem union_layers_eq {d N : ℕ} {ι : Type*} (date : ι → Fin N)
    (B : ι → Set (Vec d)) :
    (⋃ k : ℕ, ⋃ i : {i // (date i : ℕ) = k}, B i.val) = ⋃ i, B i := by
  ext x
  simp only [mem_iUnion, Subtype.exists]
  exact ⟨fun ⟨_, i, _, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨date i, i, rfl, hx⟩⟩

/-- The estimate `e.pc.removal` from the local estimates and the explicit
triangular formula, Section 8. The generation cutoff is
supported on its own double and each correction has the local bound of
the paper for the current entering that double. -/
theorem removal_bound_of_local_estimates {d : ℕ} {s t q b a : ℝ}
    (hs : 1 ≤ s) (hst : s < t) (ht : 4 / 3 ≤ t) (htq : t ≤ q)
    (hquarter : (d : ℝ) * (1 / s - 1 / t) = 1 / 4)
    (hb : 1 < b) (ha : 1 ≤ a) (hqa : q.HolderTriple a (Real.conjExponent b))
    (hat : a < Real.conjExponent t) (K : ℝ≥0∞) (hK : K < ∞) :
    ∃ C vStar : ℝ≥0∞, C < ∞ ∧ 0 < vStar ∧ vStar ≤ 1 / 2 ∧
    ∀ {ι : Type} [Fintype ι] {n : ℕ}
      (p : ι → Vec d) (ρ : ι → ℝ) (date : ι → Fin n) (v : ℕ → ℝ≥0∞),
      (∀ i, 0 < ρ i) → (∑' k, v k ≤ vStar) →
      let B i := euclideanBall (p i) (2 * ρ i)
      let U k := ⋃ i : {i // (date i : ℕ) = k}, B i.val
      let M := Finset.univ.sup (fun i => ENNReal.ofReal (ρ i))
      (∀ i l, i ≠ l → date i = date l → Disjoint (B i) (B l)) →
      (∀ i k, k < (date i : ℕ) → volume (B i ∩ U k) ≤ v k * volume (B i)) →
      (∀ i l, date i < date l → ρ i ≤ (1 / 2) * ρ l) →
      ∀ (ζ : ι → Vec d → ℝ) (f : Vec d → ℝ) (G₀ : Vec d → Vec d) (h : ι → Vec d → Vec d)
        (j : Fin n),
        (∀ i x, ζ i x ∈ Icc (0 : ℝ) 1) → (∀ i x, x ∉ B i → ζ i x = 0) →
        MemLp f (ENNReal.ofReal s) volume → GradMemLpOn univ (ENNReal.ofReal t) G₀ →
        (∀ i, GradMemLpOn (B i) (ENNReal.ofReal q) (h i)) →
        (∀ i, Function.support (h i) ⊆ B i) →
        let G l := incomingCurrent (fun i => (date i).val) ζ G₀ h l n
        (∀ i, GradMemLpOn (B i) (ENNReal.ofReal s) (G (date i))) →
        GradMemLpOn univ (ENNReal.ofReal s) (G j) →
        (∀ i, avgLpNorm (ENNReal.ofReal q) (B i) (fun x => vecEuclideanNorm (h i x)) ≤
          K * (ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) f +
            avgLpNorm (ENNReal.ofReal s) (B i) (fun x => vecEuclideanNorm (G (date i) x)))) →
        eLpNorm (fun x => vecEuclideanNorm (G j x - G₀ x)) (ENNReal.ofReal t) volume ≤
          C * (eLpNorm ((⋃ i, B i).indicator (fun x => vecEuclideanNorm (G₀ x)))
            (ENNReal.ofReal t) volume + M ^ (3 / 4 : ℝ) * eLpNorm f (ENNReal.ofReal s) volume) := by
  classical
  have ht₁ : 1 < t := hs.trans_lt hst
  obtain ⟨C₁, vStar, hC₁, hv₀, hv₁, hAbs⟩ :=
    removal_absorbed_sequence_bound hs hst ht htq hquarter hb ha hqa hat K hK
  obtain ⟨C₂, hC₂, hSum⟩ := removal_sum_norm_le (d := d) ht₁ hb ha hqa hat
  let C := 1 + C₂ * C₁
  have hC : C < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hC₂ hC₁⟩
  refine ⟨C, vStar, hC, hv₀, hv₁, ?_⟩
  intro ι _ n p ρ date v hρ hv B U M hsame hvol hgap ζ f G₀ h j hζ hzero hf hG₀ hLp hSupp G hGin hGs hLocal
  let e i := (date i).val
  let hAbsVal (i : ι) (x : Vec d) := vecEuclideanNorm (h i x)
  let g₀ (x : Vec d) := vecEuclideanNorm (G₀ x)
  let seed := (⋃ i, B i).indicator g₀
  let L i := ⋃ k : {k // k < e i}, U k.val
  let Z (x : Vec d) := seed x + ∑ l, (L l).indicator (fun _ => (1 : ℝ)) x * hAbsVal l x
  let N (g : Vec d → ℝ) := eLpNorm g (ENNReal.ofReal t) volume
  let F := M ^ (3 / 4 : ℝ) * eLpNorm f (ENNReal.ofReal s) volume
  have hDis i l hn he := hsame i l hn (Fin.ext he)
  have hBs (i : ι) : MeasurableSet (B i) := (isOpen_euclideanBall _ _).measurableSet
  have hBt (i : ι) : volume (B i) ≠ ∞ :=
    volume_euclideanBall_ne_top _ (mul_nonneg (by norm_num) (hρ i).le)
  have hLp₀ : MemLp g₀ (ENNReal.ofReal t) volume := by
    have he := hG₀.memLp_vecEuclideanNorm
    simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using he
  have hLp' (i : ι) : MemLp (hAbsVal i) (ENNReal.ofReal q) (volume.restrict (B i)) :=
    (hLp i).memLp_vecEuclideanNorm
  have hSupp' (i : ι) : Function.support (hAbsVal i) ⊆ B i := support_magnitude_subset (hSupp i)
  have hUn : (⋃ k, U k) = ⋃ i, B i := union_layers_eq date B
  have hComp (i : ι) :
      avgLpNorm (ENNReal.ofReal s) (B i) (fun x => vecEuclideanNorm (G (date i) x)) ≤
        avgLpNorm (ENNReal.ofReal s) (B i) Z := by
    simp only [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ (hBt i)]
    apply mul_le_mul_right
    have hm := (hGin i).memLp_vecEuclideanNorm.aestronglyMeasurable
    apply eLpNorm_mono_ae_real hm
    filter_upwards [ae_restrict_mem (μ := volume) (hBs i)] with x hx
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    have hPt := removal_incoming_norm_le date B ζ hsame hζ hzero G₀ h i x hx
    change vecEuclideanNorm (G (date i) x) ≤ (⋃ k, U k).indicator g₀ x +
      ∑ l, (L l).indicator (fun _ => (1 : ℝ)) x * hAbsVal l x at hPt
    rw [hUn] at hPt
    exact hPt
  have hLocal' (i : ι) : avgLpNorm (ENNReal.ofReal q) (B i) (hAbsVal i) ≤
      K * (ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) f +
        avgLpNorm (ENNReal.ofReal s) (B i) Z) :=
    (hLocal i).trans (mul_le_mul_right (add_le_add_right (hComp i) _) _)
  let X := (∑ i, volume (B i) * avgLpNorm (ENNReal.ofReal q) (B i) (hAbsVal i) ^ t) ^ (1 / t)
  have hg₀ (x : Vec d) : |g₀ x| = g₀ x := abs_of_nonneg (vecEuclideanNorm_nonneg _)
  have hAbsEq (i : ι) (x : Vec d) : |hAbsVal i x| = hAbsVal i x :=
    abs_of_nonneg (vecEuclideanNorm_nonneg _)
  let seed' := (⋃ k, U k).indicator (fun x => |g₀ x|)
  let Z' (x : Vec d) := seed' x + ∑ l, (L l).indicator (fun _ => (1 : ℝ)) x * |hAbsVal l x|
  have hseed' : seed' = seed := by simp only [seed', seed, hg₀, hUn]
  have hZ' : Z' = Z := by simp only [Z', Z, hseed', hAbsEq]
  have hX : X ≤ C₁ * (F + N seed) := by
    have hL' (i : ι) : avgLpNorm (ENNReal.ofReal q) (B i) (hAbsVal i) ≤
        K * (ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) f +
          avgLpNorm (ENNReal.ofReal s) (B i) Z') := by
      rw [hZ']
      exact hLocal' i
    have hA := hAbs p ρ e v hρ hv hDis hvol hgap f g₀ hAbsVal hf hLp₀ hLp' hSupp' hL'
    change X ≤ C₁ * (F + N seed') at hA
    rwa [hseed'] at hA
  let E i := B i \ L i
  obtain ⟨hE, hdE, _⟩ := removal_major_subsets p ρ e v vStar hρ hv hv₁ b (zero_lt_one.trans hb) hDis hvol
  let hTotal (x : Vec d) := ∑ i, hAbsVal i x
  have hN : N hTotal ≤ C₂ * X := by
    have hB := hSum p (fun i => 2 * ρ i) E hAbsVal (fun i => mul_pos (by norm_num) (hρ i))
      (fun i => (hE i).1) (fun i => (hE i).2.1) hdE (fun i => (hE i).2.2) hLp' hSupp'
    simpa only [hAbsEq] using hB
  let Δ (x : Vec d) := vecEuclideanNorm (G j x - G₀ x)
  have hm : AEStronglyMeasurable Δ volume := by
    have hSub : AEMeasurable (fun x => G j x - G₀ x) volume := by
      have h₁ : AEMeasurable (G j) volume := by
        apply AEMeasurable.of_eval
        intro i
        simpa only [volumeOn, Measure.restrict_univ] using (hGs i).aemeasurable
      have h₂ : AEMeasurable G₀ volume := by
        apply AEMeasurable.of_eval
        intro i
        simpa only [volumeOn, Measure.restrict_univ] using (hG₀ i).aemeasurable
      exact h₁.sub h₂
    exact (continuous_vecEuclideanNorm.measurable.comp_aemeasurable hSub).aestronglyMeasurable
  change N Δ ≤ C * (N seed + F)
  have hΔ : N Δ ≤ N (seed + hTotal) := by
    apply eLpNorm_mono_ae_real hm
    apply ae_of_all
    intro x
    change ‖Δ x‖ ≤ seed x + hTotal x
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact removal_difference_norm_le date B ζ hsame hζ hzero G₀ h hSupp j x
  calc
    _ ≤ N (seed + hTotal) := hΔ
    _ ≤ N seed + N hTotal := eLpNorm_add_le (ENNReal.one_le_ofReal.mpr ht₁.le)
    _ ≤ N seed + C₂ * (C₁ * (F + N seed)) :=
      add_le_add_right (hN.trans (mul_le_mul_right hX _)) _
    _ ≤ _ := by
      change N seed + C₂ * (C₁ * (F + N seed)) ≤ (1 + C₂ * C₁) * (N seed + F)
      rw [add_mul, one_mul, mul_assoc, add_comm F (N seed)]
      exact add_le_add_left le_self_add _

end IsotropicDrift.Foundations.Clearing
