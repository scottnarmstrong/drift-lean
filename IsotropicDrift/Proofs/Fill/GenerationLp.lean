/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.GenerationNorm
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Iterating the vector (L^p) estimate

Convert local seminorm bounds to integrals, use the disjoint sampling-ball
estimate and convert back. Membership is propagated at every stage.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)} {t : ℝ≥0∞}

private theorem vecLpNorm_rpow (ht₀ : t ≠ 0) (htTop : t ≠ ⊤)
    (Y : Vec d → Vec d) (hY : VecMemLp t U Y) :
    vecLpNorm t U Y ^ t.toReal =
      ∫⁻ x in U, ENNReal.ofReal (vecEuclideanNorm (Y x)) ^ t.toReal := by
  have ht : 0 < t.toReal := ENNReal.toReal_pos ht₀ htTop
  have hmeas := (show GradMemLpOn U t Y from hY).memLp_vecEuclideanNorm.aestronglyMeasurable
  rw [vecLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal ht₀ htTop hmeas,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ ht.ne', ENNReal.rpow_one]
  exact lintegral_congr fun x => by rw [Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)]

/-- Finite generation updates preserve vector integrability when each step does. -/
theorem fillGeneration_vecMemLp
    (I : Finset (Label d)) (step : Label d → (Vec d → Vec d) → Vec d → Vec d)
    (j : ℕ) {w : Vec d → Vec d} (hw : VecMemLp t U w)
    (hs : ∀ β ∈ I, β.generation = j → VecMemLp t U (step β w)) :
    VecMemLp t U (fillGeneration I step j w) := by
  intro i
  have hm : MemLp (fun x => ∑ β ∈ I.filter (fun β => β.generation = j),
        (step β w x i - w x i)) t (volumeOn U) :=
    memLp_finsetSum _ fun β hβ =>
      ((hs β (Finset.mem_filter.mp hβ).1 (Finset.mem_filter.mp hβ).2) i).sub (hw i)
  change MemLp (fun x => fillGeneration I step j w x i) t (volumeOn U)
  simpa only [fillGeneration, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.add_def] using (hw i).add hm

/-- One simultaneous generation has the same (L^p) operator bound as its
individual steps on the disjoint sampling balls. -/
theorem fillGeneration_vecLpNorm_le
    (ht₀ : t ≠ 0) (htTop : t ≠ ⊤)
    (I : Finset (Label d)) (step : Label d → (Vec d → Vec d) → Vec d → Vec d)
    (B : Label d → Set (Vec d))
    (hB : ∀ β ∈ I, MeasurableSet (B β)) (hBU : ∀ β ∈ I, B β ⊆ U)
    (hdisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation → Disjoint (B β) (B γ))
    {C : ℝ≥0∞} (hC : 1 ≤ C)
    (j : ℕ) {w : Vec d → Vec d} (hw : VecMemLp t U w)
    (hoff : ∀ β ∈ I, ∀ x ∉ B β, step β w x = w x)
    (hstepMem : ∀ β ∈ I, β.generation = j → VecMemLp t U (step β w))
    (hbound : ∀ β ∈ I, β.generation = j →
      vecLpNorm t (B β) (step β w) ≤ C * vecLpNorm t (B β) w) :
    VecMemLp t U (fillGeneration I step j w) ∧
      vecLpNorm t U (fillGeneration I step j w) ≤ C * vecLpNorm t U w := by
  let u := fillGeneration I step j w
  have hu : VecMemLp t U u := fillGeneration_vecMemLp I step j hw hstepMem
  refine ⟨hu, ?_⟩
  have ht := ENNReal.toReal_pos ht₀ htTop
  apply (ENNReal.rpow_le_rpow_iff ht).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, vecLpNorm_rpow ht₀ htTop u hu, vecLpNorm_rpow ht₀ htTop w hw]
  let μ := volumeOn U
  let f := fun x : Vec d => ENNReal.ofReal (vecEuclideanNorm x) ^ t.toReal
  apply fillGeneration_lintegral_le I step B μ f j w
    (by rw [← ENNReal.one_rpow]; exact ENNReal.rpow_le_rpow hC ht.le) hB hdisj hoff
  intro β hβ hj
  have hμ : μ.restrict (B β) = volumeOn (B β) := Measure.restrict_restrict_of_subset (hBU β hβ)
  change (∫⁻ x, f (step β w x) ∂μ.restrict (B β)) ≤ (C ^ t.toReal) * ∫⁻ x, f (w x) ∂μ.restrict (B β)
  rw [hμ]
  have hrestrict {v : Vec d → Vec d} (hv : VecMemLp t U v) : VecMemLp t (B β) v :=
    fun i => (hv i).mono_measure (Measure.restrict_mono_set volume (hBU β hβ))
  rw [← vecLpNorm_rpow ht₀ htTop (step β w) (hrestrict (hstepMem β hβ hj)),
    ← vecLpNorm_rpow ht₀ htTop w (hrestrict hw), ← ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  exact ENNReal.rpow_le_rpow (hbound β hβ hj) ht.le

/-- The composed field operator costs at most one factor per generation. -/
theorem fillThrough_vecLpNorm_le
    (ht₀ : t ≠ 0) (htTop : t ≠ ⊤)
    (I : Finset (Label d)) (step : Label d → (Vec d → Vec d) → Vec d → Vec d)
    (B : Label d → Set (Vec d))
    (hB : ∀ β ∈ I, MeasurableSet (B β)) (hBU : ∀ β ∈ I, B β ⊆ U)
    (hdisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation → Disjoint (B β) (B γ))
    {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hoff : ∀ β ∈ I, ∀ w x, x ∉ B β → step β w x = w x)
    (hstepMem : ∀ β ∈ I, ∀ w, VecMemLp t U w → VecMemLp t U (step β w))
    (hbound : ∀ β ∈ I, ∀ w, VecMemLp t U w →
      vecLpNorm t (B β) (step β w) ≤ C * vecLpNorm t (B β) w)
    (j : ℕ) {w : Vec d → Vec d} (hw : VecMemLp t U w) :
    VecMemLp t U (fillThrough I step j w) ∧
      vecLpNorm t U (fillThrough I step j w) ≤ C ^ j * vecLpNorm t U w := by
  induction j with
  | zero => exact ⟨hw, by rw [fillThrough, pow_zero, one_mul]⟩
  | succ j ih =>
    obtain ⟨hm, hn⟩ := fillGeneration_vecLpNorm_le ht₀ htTop I step B hB hBU hdisj hC j ih.1
      (fun β hβ => hoff β hβ _) (fun β hβ _ => hstepMem β hβ _ ih.1)
      (fun β hβ _ => hbound β hβ _ ih.1)
    refine ⟨hm, hn.trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_right ih.2 C

end IsotropicDrift.Construction

end
