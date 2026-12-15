/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.RemovalTuple
public import IsotropicDrift.Foundations.Clearing.CrescentNeumann
import IsotropicDrift.Foundations.Clearing.LocalRemoval
public import IsotropicDrift.Proofs.Clearing.CanonicalCutoff
import PDEFoundation.PDE.DGNM.ProductTest
import PDEFoundation.Measure.VectorForcingZeroExtension
import PDEFoundation.Measure.BallVolume

/-! # Corrected tuples for the fixed radial cutoff -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE IsotropicDrift.Foundations IsotropicDrift.Foundations.Clearing
open IsotropicDrift.Foundations.Poincare IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {ι : Type*} [Fintype ι]

private theorem gradMemLpOn_indicator_of_subset {W B : Set (Vec d)} (hW : MeasurableSet W)
    (hWB : W ⊆ B) {p : ℝ≥0∞} {g : Vec d → Vec d} (hg : GradMemLpOn W p g) :
    GradMemLpOn B p (W.indicator g) := by
  intro i
  have he : (fun x => W.indicator g x i) = W.indicator (fun x => g x i) := by
    funext x
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, Pi.zero_apply]
  rw [he, MemLpOn, memLp_indicator_iff_restrict hW]
  rw [volumeOn, Measure.restrict_restrict hW, inter_eq_self_of_subset_left hWB]
  exact hg i

/-- The tuple constructed by Section 8, with its local
normalized bounds from the paper. The finite index includes exactly the
processed balls; `O` accounts for the other balls. The cut at each index
is specified by the at most `d` older parent balls from the paper. -/
theorem exists_canonical_removal_tuple (hd : 3 ≤ d) :
    ∃ (C : ℝ≥0∞) (gStar : ℝ), C < ∞ ∧ 0 < gStar ∧
    ∀ (s q : ℝ), (s = 2 * d ∧ q = 8 * d) ∨ (s = 3 ∧ q = 6 * d / (2 * d - 3)) →
    ∀ {ι : Type} [Fintype ι] {k : ℕ}, 9 ≤ k →
    ∀ (p : ι → Vec d) (ρ : ι → ℝ) (date : ι → Fin k) (O : Set (Vec d)) (g : ℝ),
      (∀ i, 0 < ρ i) → (∀ i, 9 ≤ (date i : ℕ)) → 0 ≤ g → g ≤ gStar →
      let B i := euclideanBall (p i) (2 * ρ i)
      let D i := euclideanClosedBall (p i) (ρ i)
      let K j := olderObstacle (fun i => (date i).val) D O j
      let W i := B i \ (D i ∪ K (date i))
      (∀ i l, i ≠ l → date i = date l → Disjoint (B i) (B l)) →
      (∀ i, ∃ (I : Finset (Fin d)) (c : Fin d → Vec d) (r : Fin d → ℝ),
        (∀ m ∈ I, 0 < r m ∧ ρ i ≤ g * r m ∧ vecEuclideanNorm (p i - c m) = r m) ∧
        (Pairwise fun m n : I =>
          |vecDot ((r m.val)⁻¹ • (p i - c m.val)) ((r n.val)⁻¹ • (p i - c n.val))| ≤ Real.sqrt g) ∧
        B i ∩ K (date i) = B i ∩ ⋃ m : I, euclideanClosedBall (c m) (r m)) →
      let ζ (i : ι) := canonicalBallCutoff (p i) (9 * ρ i / 8) (3 * ρ i / 2)
      (∀ i x, ζ i x ∈ Icc (0 : ℝ) 1) ∧ (∀ i x, x ∉ B i → ζ i x = 0) ∧
        ∀ (f : Vec d → ℝ) (G₀ : Vec d → Vec d),
          MemLpOn univ (ENNReal.ofReal s) f → MemL2On univ f →
          GradMemLpOn univ (ENNReal.ofReal s) G₀ → GradMemLpOn univ 2 G₀ →
          (∀ x ∈ O ∪ (⋃ i, D i), f x = 0) → (∀ x ∈ O, G₀ x = 0) →
          HasNegativeDivergenceOnH1 univ G₀ f →
          ∃ h : ι → Vec d → Vec d, IsRemovalTuple date W ζ f G₀ h ∧
            (∀ i, GradMemLpOn (B i) (ENNReal.ofReal q) (h i)) ∧
            (∀ i, Function.support (h i) ⊆ B i) ∧
            let G j := incomingCurrent (fun i => (date i).val) ζ G₀ h j k
            (∀ j, 8 ≤ j → j < k → GradMemLpOn univ (ENNReal.ofReal s) (G j) ∧
              HasNegativeDivergenceOnH1 univ (G j) f ∧ ∀ x ∈ K j, G j x = 0) ∧
            (∀ i, avgLpNorm (ENNReal.ofReal q) (B i) (fun x => vecEuclideanNorm (h i x)) ≤
              C * (ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) f +
                avgLpNorm (ENNReal.ofReal s) (B i) (fun x => vecEuclideanNorm (G (date i) x)))) := by
  classical
  obtain ⟨A, gStar, hA, hgStar, hNeu⟩ := exists_neumann_crescent_clearing hd
  refine ⟨A * 128, gStar, ENNReal.mul_lt_top hA (by norm_num), hgStar, ?_⟩
  intro s q hPair ι _ k hk p ρ date O g hρ hDate hg hgt B D K W hDis hParents ζ
  have hs : 2 ≤ s := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith only [hd']
  have hsq : s ≤ q := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith only [hd']
    · exact (le_div_iff₀ (by linarith only [hd'])).mpr (by linarith)
  have hs₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs
  have hBt (i : ι) : volume (B i) ≠ ∞ :=
    volume_euclideanBall_ne_top _ (mul_nonneg (by norm_num) (hρ i).le)
  have hDB (i : ι) : D i ⊆ B i :=
    euclideanClosedBall_subset_euclideanBall (hρ i).le (by linarith only [hρ i])
  have hWo (i : ι) : IsOpen (W i) := by
    obtain ⟨I, c, r, _, _, hEq⟩ := hParents i
    have he : W i = B i \ (D i ∪ ⋃ m : I, euclideanClosedBall (c m) (r m)) := by
      ext x
      simp only [W, mem_sdiff, mem_union]
      refine and_congr_right fun hx => ?_
      have hh : x ∈ K (date i) ↔ x ∈ ⋃ m : I, euclideanClosedBall (c m) (r m) := by
        constructor
        · intro h
          have hh : x ∈ B i ∩ K (date i) := ⟨hx, h⟩
          rw [hEq] at hh
          exact hh.2
        · intro h
          have hh : x ∈ B i ∩ ⋃ m : I, euclideanClosedBall (c m) (r m) := ⟨hx, h⟩
          rw [← hEq] at hh
          exact hh.2
      rw [hh]
    rw [he]
    exact (isOpen_euclideanBall _ _).sdiff ((isClosed_euclideanClosedBall _ _).union
      (isClosed_iUnion_of_finite fun m => isClosed_euclideanClosedBall _ _))
  have hζ (i : ι) := (canonical_removal_cutoff (p i) (hρ i)).1
  have hζc (i : ι) := (canonical_removal_cutoff (p i) (hρ i)).2.1
  have hζs (i : ι) := (canonical_removal_cutoff (p i) (hρ i)).2.2.1
  have hζr (i : ι) := (canonical_removal_cutoff (p i) (hρ i)).2.2.2.1
  have hζD (i : ι) := (canonical_removal_cutoff (p i) (hρ i)).2.2.2.2.1
  have hζg (i : ι) := (canonical_removal_cutoff (p i) (hρ i)).2.2.2.2.2
  have hζB (i : ι) : tsupport (ζ i) ⊆ B i :=
    (hζs i).trans (euclideanBall_mono (by linarith only [hρ i]) (by linarith only [hρ i]))
  have hzero (i : ι) (x : Vec d) (hx : x ∉ B i) : ζ i x = 0 ∧ classicalGradient (ζ i) x = 0 := by
    refine ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (hζB i h)), ?_⟩
    ext m
    rw [classicalGradient_apply, fderiv_of_notMem_tsupport ℝ (fun h => hx (hζB i h))]
    rfl
  refine ⟨hζr, fun i x hx => (hzero i x hx).1, ?_⟩
  let cert (i : ι) (a : Vec d → ℝ) (w : Vec d → Vec d) : Prop :=
    (∃ u : H1Function (W i), w = u.grad ∧ IsWeakSolution u a 0) ∧
    GradMemLpOn (W i) (ENNReal.ofReal q) w ∧
    avgLpNorm (ENNReal.ofReal q) (B i) ((W i).indicator (fun x => vecEuclideanNorm (w x))) ≤
      A * ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) ((W i).indicator a)
  have hSolve (i : ι) (a : Vec d → ℝ) (ha : MemLpOn (W i) (ENNReal.ofReal s) a)
      (ha₀ : MeanZeroOn (W i) a) :
      ∃ w : Vec d → Vec d, GradMemLpOn (W i) (ENNReal.ofReal s) w ∧
        HasNegativeDivergenceOnH1 (W i) w a ∧ cert i a w := by
    obtain ⟨I, c, r, hRad, hAng, hEq⟩ := hParents i
    have he : W i = B i \ (D i ∪ ⋃ m : I, euclideanClosedBall (c m) (r m)) := by
      ext x
      simp only [W, mem_sdiff, mem_union]
      refine and_congr_right fun hx => ?_
      have h := Set.ext_iff.mp hEq x
      simpa only [mem_inter_iff, hx, true_and] using not_congr (or_congr Iff.rfl (by
        simpa only [mem_inter_iff, hx, true_and] using h))
    have hWn : ∀ a : Vec d → ℝ, MemLpOn (W i) (ENNReal.ofReal s) a → MeanZeroOn (W i) a →
        ∃ u : H1Function (W i), MeanZeroOn (W i) u ∧ IsWeakSolution u a 0 ∧
          GradMemLpOn (W i) (ENNReal.ofReal q) u.grad ∧
          avgLpNorm (ENNReal.ofReal q) (B i) ((W i).indicator (fun x => vecEuclideanNorm (u.grad x))) ≤
            A * ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) ((W i).indicator a) := by
      rw [he]
      exact hNeu s q hPair (p i) (ρ i) g (hρ i) hg hgt I c r hRad hAng
    obtain ⟨u, _, hu, huq, hbnd⟩ := hWn a ha ha₀
    let _ : IsFiniteMeasure (volumeOn (W i)) :=
      isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset sdiff_subset (hBt i))
    refine ⟨u.grad, fun j => (huq j).mono_exponent (ENNReal.ofReal_le_ofReal hsq),
      fun v => ?_, ⟨u, rfl, hu⟩, huq, hbnd⟩
    simpa only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero, add_zero]
      using hu.2.2 v
  intro f G₀ hf hf₂ hG hG₂ hf₀ hG₀ hDiv
  have hζt (i : ι) : MemLpOn univ ∞ (ζ i) := DGNM.memLpOn_top_of_contDiff (hζ i) (hζc i)
  have hζgt (i : ι) : GradMemLpOn univ ∞ (classicalGradient (ζ i)) :=
    DGNM.memLpOn_top_classicalGradient (hζ i) (hζc i)
  obtain ⟨h, hsol, hCurrent⟩ :=
    exists_annular_triangular_system_of_flux (fun i => (date i).val) B D W O k hk
      (fun i => ⟨hDate i, (date i).isLt⟩) hWo hs₂ cert hSolve (fun _ => rfl) hBt hDB
      (fun i l hn he => hDis i l hn (Fin.ext he)) ζ f G₀ hζ hζc hζt hζgt hζD hzero
      hf hG hf₂ hG₂ hf₀ hG₀ hDiv
  let G j := incomingCurrent (fun i => (date i).val) ζ G₀ h j k
  have hC (i : ι) : ∃ w : Vec d → Vec d, h i = (W i).indicator w ∧
      cert i (cutoffSource (ζ i) f (G (date i))) w := by
    obtain ⟨w, hw, _, hc⟩ := hsol i
    exact ⟨w, hw, hc⟩
  choose w hw hc using hC
  have hWB (i : ι) : W i ⊆ B i := sdiff_subset
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨u, hu, hSol⟩ := (hc i).1
    exact ⟨u, (hw i).trans (congrArg (W i).indicator hu), hSol⟩
  · intro i
    rw [hw i]
    exact gradMemLpOn_indicator_of_subset (hWo i).measurableSet (hWB i) (hc i).2.1
  · intro i x hx
    apply hWB i
    by_contra hnot
    exact hx (by rw [hw i, indicator_of_notMem hnot])
  · intro j hj hk'
    obtain ⟨hJ, _, hd', hJz⟩ := hCurrent j hj hk'
    exact ⟨hJ, hd', hJz⟩
  · intro i
    let J := G (date i)
    let a := cutoffSource (ζ i) f J
    obtain ⟨hJ, _, _, hJ₀⟩ := hCurrent (date i) (by have hh := hDate i; omega) (date i).isLt
    have hz (x : Vec d) (hx : x ∈ D i ∪ K (date i)) : f x = 0 := by
      apply hf₀ x
      rcases hx with hx | (hx | hx)
      · exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
      · exact Or.inl hx
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨l.val, hl⟩)
    have hSupp : Function.support a ⊆ W i := by
      intro x hx
      by_contra hn
      exact hx (cutoffSource_eq_zero_off_correction (fun x hx => (hζD i x hx).2)
        hJ₀ hz (hzero i) hn)
    have hfa : MemLpOn (B i) (ENNReal.ofReal s) a :=
      memLpOn_mono (subset_univ _) (memLpOn_cutoffSource (hζt i) (hζgt i) hf hJ)
    have hbd := cutoffSource_avgLpNorm_le (by linarith only [hs])
      (isOpen_euclideanBall _ _).measurableSet (hBt i)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 128) (hρ i).le) (memLpOn_mono (subset_univ _) hf) hfa
      (fun x _ => (abs_of_nonneg (hζr i x).1).trans_le (hζr i x).2)
      (fun x _ => hζg i x)
    have hE : (W i).indicator a = a := Set.indicator_eq_self.mpr hSupp
    have hm : ENNReal.ofReal (ρ i) * ENNReal.ofReal (128 / ρ i) = 128 := by
      rw [← ENNReal.ofReal_mul (hρ i).le, mul_div_cancel₀ _ (hρ i).ne']
      norm_num
    rw [show h i = (W i).indicator (w i) from hw i]
    simp_rw [vecEuclideanNorm_indicator]
    have hEst := (hc i).2.2
    change _ ≤ A * ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) ((W i).indicator a) at hEst
    rw [hE] at hEst
    refine hEst.trans ((mul_le_mul_right hbd _).trans ?_)
    rw [mul_assoc A, mul_add (ENNReal.ofReal (ρ i)), ← mul_assoc (ENNReal.ofReal (ρ i)), hm,
      mul_assoc A 128, mul_add (128 : ℝ≥0∞)]
    exact mul_le_mul_right (add_le_add
      (le_mul_of_one_le_left' (show (1 : ℝ≥0∞) ≤ 128 by norm_num)) le_rfl) _

end IsotropicDrift.Construction
