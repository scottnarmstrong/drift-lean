/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolevSmooth
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpace

/-!
# Sobolev estimate for tests off the other holes

The extension step in Section 11. The only analytic input is
the exact extension specification of Section 8, used at
exponent two.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

/-- The Sobolev estimate of Section 11 from the fixed obstacle formed
by deleting the distinguished hole. The set `D` lies in the equation
domain outside the obstacle, and the extension input is `ExtSpec`. -/
theorem patch_sobolev_after_extension (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d) (n : ℕ) (Bs : Set (Label d)),
      κ.Standing p → IsFixedObstacleBalls p n Bs →
      ∀ ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ, ExtSpec κ p ext →
      ∀ (B D : Set (Vec d)), IsOpen B → MeasurableSet D → D ⊆ B \ obstacleSet Bs →
      ∀ z : H10Function B,
        eLpNorm z.toFun (sobolevTwoStar d) (volume.restrict D) ≤
          ENNReal.ofReal C *
            vecLpNorm 2 (B \ obstacleSet Bs) z.grad := by
  obtain ⟨C, hC, hSob⟩ :=
    sobolev_inequality_wholeSpace_and_zeroBoundary d (by omega)
  let A := C * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2))
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 < A := by
    exact mul_pos hC (div_pos (mul_pos (by norm_num) (by linarith only [hd']))
      (by linarith only [hd']))
  refine ⟨A * κ.C, mul_pos hA (zero_lt_one.trans_le κ.one_le_C), ?_⟩
  intro p n Bs hκ hBs ext hExt B D hB hDm hD z
  let K := obstacleSet Bs
  have hK : IsClosed K := isClosed_closure
  let z₀ := z.zeroExtendToH1 isOpen_univ hB (subset_univ B)
  let z' := z₀.toW1pFunction.restrict hK.isOpen_compl (subset_univ _)
  have hext := hExt hκ n Bs hBs
  have h2 : (2 : ℝ≥0∞) ∈ extExponents d := by simp only [extExponents, mem_insert_iff, true_or]
  obtain ⟨DT, hT, hDT, hweak, hgrad, _⟩ := hext.2.2.2.2.2.1 2 h2 z'
  let u : W1pFunction (univ : Set (Vec d)) 2 :=
    ⟨ext Bs z', DT, (by simpa only [MemLpOn, Measure.restrict_univ] using hT), hDT, hweak⟩
  have hmain := (hSob 2 (by norm_num) (by linarith only [hd'])).1
  rw [ENNReal.ofReal_ofNat] at hmain
  have h := hmain u
  rw [← sobolevTwoStar_coe_eq_ofReal_sobolevConjugate_two hd] at h
  have hagree : EqOn u.toFun z.toFun D := by
    intro x hx
    change ext Bs z' x = z.toFun x
    rw [hext.1 z'.toFun x (hD hx).2]
    change B.indicator z.toFun x = z.toFun x
    exact indicator_of_mem (hD hx).1 _
  have hleft : eLpNorm z.toFun (sobolevTwoStar d) (volume.restrict D) ≤
      eLpNorm u.toFun (sobolevTwoStar d) volume := by
    have hAE : u.toFun =ᵐ[volume.restrict D] z.toFun :=
      ae_restrict_of_forall_mem hDm hagree
    rw [← eLpNorm_congr_ae hAE]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hright : vecLpNorm 2 Kᶜ z'.grad = vecLpNorm 2 (B \ K) z.grad := by
    change eLpNorm (fun x => vecEuclideanNorm ((B.indicator z.grad) x)) 2 (volume.restrict Kᶜ) =
      eLpNorm (fun x => vecEuclideanNorm (z.grad x)) 2 (volume.restrict (B \ K))
    have hEq : (fun x => vecEuclideanNorm ((B.indicator z.grad) x)) =
        B.indicator (fun x => vecEuclideanNorm (z.grad x)) := by
      funext x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    rw [hEq, eLpNorm_indicator_eq_eLpNorm_restrict hB.measurableSet,
      Measure.restrict_restrict hB.measurableSet]
    rfl
  have h' : eLpNorm u.toFun (sobolevTwoStar d) volume ≤
      ENNReal.ofReal A * vecLpNorm 2 univ DT := by
    simpa only [vecLpNorm, Measure.restrict_univ] using h
  have hg := mul_le_mul_of_nonneg_left
    (hgrad.trans_eq (congrArg (ENNReal.ofReal κ.C * ·) hright))
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal A from bot_le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le] at hg
  exact hleft.trans (h'.trans hg)

end IsotropicDrift.Foundations.PatchCore
