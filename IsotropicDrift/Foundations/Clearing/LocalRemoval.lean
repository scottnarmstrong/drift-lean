/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.CrescentNeumann
public import IsotropicDrift.Foundations.Poincare.CurrentRepair
import IsotropicDrift.Foundations.Clearing.RemovalPairing
import IsotropicDrift.Foundations.Clearing.RemovalCutoff
import IsotropicDrift.Foundations.Poincare.CrescentFluxRepair
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.BallVolume
import PDEFoundation.PDE.DGNM.ProductTest

/-! # The one-ball removal operation -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE Poincare Neumann

variable {d : ℕ}

/-- The cutoff-source estimate in the normalized norm on its double,
used in Section 8. -/
theorem cutoffSource_avgLpNorm_le {B : Set (Vec d)} {s : ℝ}
    (hs : 1 ≤ s) (hB : MeasurableSet B) (hBt : volume B ≠ ∞)
    {ζ f : Vec d → ℝ} {J : Vec d → Vec d} {L : ℝ} (hL : 0 ≤ L)
    (hf : MemLpOn B (ENNReal.ofReal s) f)
    (hF : MemLpOn B (ENNReal.ofReal s) (cutoffSource ζ f J))
    (hζ : ∀ x ∈ B, |ζ x| ≤ 1)
    (hLζ : ∀ x ∈ B, vecEuclideanNorm (classicalGradient ζ x) ≤ L) :
    avgLpNorm (ENNReal.ofReal s) B (cutoffSource ζ f J) ≤
      avgLpNorm (ENNReal.ofReal s) B f +
        ENNReal.ofReal L * avgLpNorm (ENNReal.ofReal s) B (fun x => vecEuclideanNorm (J x)) := by
  have h := eLpNormOn_cutoffSource_le (ENNReal.one_le_ofReal.mpr hs) hB hL hf hF hζ hLζ
  simp only [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hBt]
  rw [mul_left_comm (ENNReal.ofReal L), ← mul_add]
  exact mul_le_mul_right h _

/-- Section 8. For a single processed ball, the
cutoff is fixed by the geometry before either input field is given.
The exterior in the double is exactly the shell with its parents removed,
as in Section 8. The datum vanishes on the child and the older balls;
the incoming current vanishes on the older balls, as in Section 8. -/
theorem exists_local_removal (hd : 3 ≤ d) :
    ∃ (C : ℝ≥0∞) (gStar : ℝ), C < ∞ ∧ 0 < gStar ∧
    ∀ (s q : ℝ), (s = 2 * d ∧ q = 8 * d) ∨ (s = 3 ∧ q = 6 * d / (2 * d - 3)) →
    ∀ (p : Vec d) (b g : ℝ), 0 < b → 0 ≤ g → g ≤ gStar →
    ∀ (I : Finset (Fin d)) (pParent : Fin d → Vec d) (bParent : Fin d → ℝ),
      (∀ i ∈ I, 0 < bParent i ∧ b ≤ g * bParent i ∧
        vecEuclideanNorm (p - pParent i) = bParent i) →
      (Pairwise fun i j : I =>
        |vecDot ((bParent i.val)⁻¹ • (p - pParent i.val))
          ((bParent j.val)⁻¹ • (p - pParent j.val))| ≤ Real.sqrt g) →
      let B := euclideanBall p (2 * b)
      let D := euclideanClosedBall p b
      let O := ⋃ i : I, euclideanClosedBall (pParent i) (bParent i)
      let W := B \ (D ∪ O)
      ∃ ζ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ tsupport ζ ⊆ B ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧ (∀ x ∈ D, ζ x = 1) ∧
        ∀ (f : Vec d → ℝ) (J : Vec d → Vec d),
          MemL2On univ f → GradMemLpOn univ 2 J → HasNegativeDivergenceOnH1 univ J f →
          MemLpOn B (ENNReal.ofReal s) f → GradMemLpOn B (ENNReal.ofReal s) J →
          (∀ x ∈ D ∪ O, f x = 0) → (∀ x ∈ O, J x = 0) →
          ∃ u : H1Function W, MeanZeroOn W u ∧ IsWeakSolution u (cutoffSource ζ f J) 0 ∧
            GradMemLpOn W (ENNReal.ofReal q) u.grad ∧
            avgLpNorm (ENNReal.ofReal q) B (W.indicator (fun x => vecEuclideanNorm (u.grad x))) ≤
              C * (ENNReal.ofReal b * avgLpNorm (ENNReal.ofReal s) B f +
                avgLpNorm (ENNReal.ofReal s) B (fun x => vecEuclideanNorm (J x))) ∧
            HasNegativeDivergenceOnH1 univ (fun x => (1 - ζ x) • J x + W.indicator u.grad x) f := by
  obtain ⟨C, gStar, hC, hgStar, hBound⟩ := exists_neumann_crescent_clearing hd
  refine ⟨C * 128, gStar, ENNReal.mul_lt_top hC (by norm_num), hgStar, ?_⟩
  intro s q hsq p b g hb hg hgt I pParent bParent hPar hAngles B D O W
  have hs : 1 ≤ s := by
    rcases hsq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [hd']
    · norm_num
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hBt : volume B ≠ ∞ := volume_euclideanBall_ne_top _ (mul_nonneg (by norm_num) hb.le)
  have hD : IsClosed D := isClosed_euclideanClosedBall _ _
  have hO : IsClosed O := isClosed_iUnion_of_finite fun i => isClosed_euclideanClosedBall _ _
  have hW : IsOpen W := hB.sdiff (hD.union hO)
  have hWB : W ⊆ B := sdiff_subset
  obtain ⟨ζ, hζ, hζc, hζsupport, hζrange, hplateau, hζgrad⟩ := exists_removal_cutoff p hb
  have hBζ : tsupport ζ ⊆ B := hζsupport.trans
    (euclideanBall_mono (by positivity) (show 3 * b / 2 ≤ 2 * b by linarith only [hb]))
  refine ⟨ζ, hζ, hBζ, hζrange, fun x hx => (hplateau x hx).1, ?_⟩
  intro f J hf₂ hJ₂ hdiv hf hJ hzeroF hzeroJ
  let fβ := cutoffSource ζ f J
  have hfβSupp : Function.support fβ ⊆ W := by
    intro x hx
    by_contra hxW
    apply hx
    exact cutoffSource_eq_zero_off_correction (fun y hy => (hplateau y hy).2) hzeroJ hzeroF
      (fun y hy =>
        ⟨Function.notMem_support.mp (fun hy' => hy (hBζ (subset_tsupport ζ hy'))),
          by
            ext i
            rw [classicalGradient_apply,
              fderiv_of_notMem_tsupport ℝ (fun hy' => hy (hBζ hy'))]
            rfl⟩) hxW
  have hζTop : MemLpOn univ ∞ ζ := DGNM.memLpOn_top_of_contDiff hζ hζc
  have hζgradTop : GradMemLpOn univ ∞ (classicalGradient ζ) :=
    DGNM.memLpOn_top_classicalGradient hζ hζc
  have hfβLp : MemLpOn B (ENNReal.ofReal s) fβ :=
    memLpOn_cutoffSource (memLpOn_mono (subset_univ B) hζTop)
      (fun i => memLpOn_mono (subset_univ B) (hζgradTop i)) hf hJ
  have hfβ₀ : MeanZeroOn W fβ := meanZeroOn_cutoffSource_univ hζ hζc hf₂ hJ₂ hdiv hfβSupp
  have hEq : W.indicator fβ = fβ := Set.indicator_eq_self.2 hfβSupp
  obtain ⟨u, hu₀, hu, huLp, huBound⟩ := hBound s q hsq p b g hb hg hgt I pParent bParent
    hPar hAngles fβ (memLpOn_mono hWB hfβLp) hfβ₀
  refine ⟨u, hu₀, hu, huLp, ?_, ?_⟩
  · rw [hEq] at huBound
    have hφ := cutoffSource_avgLpNorm_le hs hB.measurableSet hBt
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 128) hb.le) hf hfβLp
      (fun x _ => (abs_of_nonneg (hζrange x).1).trans_le (hζrange x).2)
      (fun x _ => hζgrad x)
    have hm : ENNReal.ofReal b * ENNReal.ofReal (128 / b) = 128 := by
      rw [← ENNReal.ofReal_mul hb.le, mul_div_cancel₀ _ hb.ne']
      norm_num
    calc
      _ ≤ C * ENNReal.ofReal b * avgLpNorm (ENNReal.ofReal s) B fβ := huBound
      _ ≤ C * ENNReal.ofReal b * (avgLpNorm (ENNReal.ofReal s) B f +
          ENNReal.ofReal (128 / b) * avgLpNorm (ENNReal.ofReal s) B (fun x => vecEuclideanNorm (J x))) :=
        mul_le_mul_right hφ _
      _ = C * (ENNReal.ofReal b * avgLpNorm (ENNReal.ofReal s) B f +
          128 * avgLpNorm (ENNReal.ofReal s) B (fun x => vecEuclideanNorm (J x))) := by
        rw [mul_assoc C, mul_add, ← mul_assoc (ENNReal.ofReal b), hm]
      _ ≤ _ := by
        rw [mul_assoc C 128, mul_add (128 : ℝ≥0∞)]
        exact mul_le_mul_right (add_le_add
          (le_mul_of_one_le_left' (show (1 : ℝ≥0∞) ≤ 128 by norm_num)) le_rfl) _
  · apply cutoff_current_add_neumann isOpen_univ hW (subset_univ W)
      hζ hζTop hζgradTop hf₂ hJ₂ hdiv _ hu
    intro x hx
    exact Function.notMem_support.mp (fun h => hx.2 (hfβSupp h))

end IsotropicDrift.Foundations.Clearing
