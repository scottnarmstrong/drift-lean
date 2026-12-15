/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
public import IsotropicDrift.Foundations.DeRham.RayRemainderLp
public import IsotropicDrift.Foundations.DeRham.SupportedValues

/-!
# Lp bounds and support of the overlap current
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The vector current is supported in the compact region swept out by
segments joining the two supports. -/
theorem tsupport_bogovskiiCurrent_subset {d : ℕ} {θ f : Vec d → ℝ}
    {L : Set (Vec d)} (hθ : HasCompactSupport θ) (hL : IsCompact L) (hf : tsupport f ⊆ L) :
    tsupport (bogovskiiCurrent θ f) ⊆ segmentRegion (tsupport θ) L := by
  apply closure_minimal _ (isCompact_segmentRegion hθ.isCompact hL).isClosed
  intro x hx
  by_contra h
  apply hx
  funext i
  change kernelIntegral (fun x z => Bogovskii.bogovskiiKernel θ x z i) f x = 0
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun z => by
    change Bogovskii.bogovskiiKernel θ x z i * f z = 0
    by_cases hz : z ∈ tsupport f
    · have he : (∫ v in Ioi (0 : ℝ), (1 + v) ^ (d - 1) * θ (x + v • (x - z))) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro v hv
        have hy : x + v • (x - z) ∉ tsupport θ := fun hy =>
          h ⟨_, hy, z, hf hz, mem_segment_ray x z hv.le⟩
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      simp only [Bogovskii.bogovskiiKernel, he, zero_smul, Pi.zero_apply, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

private theorem measurable_bogovskiiKernel_apply {d : ℕ} {θ : Vec d → ℝ}
    (hθ : Measurable θ) (i : Fin d) :
    Measurable (Function.uncurry (fun x z => Bogovskii.bogovskiiKernel θ x z i)) := by
  have hw : Measurable (fun p : (Vec d × Vec d) × ℝ =>
      (1 + p.2) ^ (d - 1) * θ (p.1.1 + p.2 • (p.1.1 - p.1.2))) := by fun_prop
  have h := (hw.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hd : Measurable (fun p : Vec d × Vec d => p.1 i - p.2 i) := by fun_prop
  exact h.mul hd

/-- The imported top-degree kernel gives an Lp bound for the vector
correction, with a constant uniform over compact sources in the ball. -/
theorem exists_eLpNorm_bogovskiiCurrent_le {d : ℕ} (hd : 2 ≤ d)
    {θ : Vec d → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    {c : Vec d} {R : ℝ} (hR : 0 < R) (hθB : tsupport θ ⊆ euclideanBall c R)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Vec d → ℝ}, Integrable f →
      HasCompactSupport f → tsupport f ⊆ euclideanBall c R → MemLp f (ENNReal.ofReal p) volume →
      Measurable (bogovskiiCurrent θ f) ∧
      MemLp (fun x => vecEuclideanNorm (bogovskiiCurrent θ f x)) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => vecEuclideanNorm (bogovskiiCurrent θ f x)) (ENNReal.ofReal p) volume ≤
        C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨M, hM⟩ := hθ.bounded_above_of_compact_support hθc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let A := 2 * 4 ^ (k + 1) * (M * R ^ (k + 2))
  let P := truncatedRayMajorant (d := k + 2) (3 * R)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hP : MemLp P 1 volume := by
    simpa only [ENNReal.ofReal_one] using memLp_truncatedRayMajorant (by omega : 0 < k + 2)
      (r := 3 * R) (q := 1) (by positivity) zero_lt_one (by rw [mul_one]; linarith)
  let C := ENNReal.ofReal A * eLpNorm P 1 volume
  have hC : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hP.eLpNorm_lt_top
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  refine ⟨((k + 2 : ℕ) : ℝ≥0∞) * C, ENNReal.mul_lt_top (by finiteness) hC, ?_⟩
  intro f hf hfc hfB hfp
  let G := bogovskiiCurrent θ f
  let U := euclideanBall c R
  have hm (i : Fin (k + 2)) : Measurable (fun x => G x i) :=
    measurable_kernelIntegral_of_integrable (measurable_bogovskiiKernel_apply hθ.measurable i) hf
  have hG : Measurable G := Measurable.of_eval hm
  have hGs : Function.support G ⊆ U := fun x hx => by
    obtain ⟨y, hy, z, hz, hs⟩ :=
      tsupport_bogovskiiCurrent_subset hθc hfc.isCompact subset_rfl (subset_tsupport _ hx)
    exact (convex_euclideanBall c R).segment_subset (hθB hy) (hfB hz) hs
  have hsize (i : Fin (k + 2)) (x : Vec (k + 2)) (hx : x ∈ U) (z : Vec (k + 2)) (hz : z ∈ U) (hne : x ≠ z) :
      |Bogovskii.bogovskiiKernel θ x z i| ≤ A / vecEuclideanNorm (x - z) ^ (k + 1) := by
    apply (abs_apply_le_vecEuclideanNorm _ _).trans
    have hh : ∀ y, |θ y| ≤ (M * R ^ (k + 2)) / R ^ (k + 2) := fun y => by
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hR.ne')]
      simpa only [Real.norm_eq_abs] using hM y
    have hzero : ∀ y ∉ U, θ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport (fun h => hy (hθB h))
    unfold A
    exact Bogovskii.vecEuclideanNorm_bogovskiiKernel_le hθ hR hzero hh hx hz hne
  have hb (i : Fin (k + 2)) : eLpNorm (fun x => G x i) q volume ≤ C * eLpNorm f q volume := by
    have hh : Function.support (fun x => G x i) ⊆ U := fun x hx => hGs (fun h => hx (congrFun h i))
    rw [← eLpNorm_restrict_eq_of_support_subset (hm i).aestronglyMeasurable hh]
    dsimp only [C]
    rw [mul_assoc]
    exact eLpNorm_kernelIntegral_le_of_order_one hd hR hA hp
      (measurable_bogovskiiKernel_apply hθ.measurable i) (hsize i) hf ((subset_tsupport _).trans hfB)
  have hnm : Measurable (fun x => vecEuclideanNorm (G x)) := continuous_vecEuclideanNorm.measurable.comp hG
  have hs : eLpNorm (fun x => vecEuclideanNorm (G x)) q volume ≤ ((k + 2 : ℕ) : ℝ≥0∞) * C * eLpNorm f q volume := by
    calc
      _ ≤ eLpNorm (∑ i : Fin (k + 2), fun x => |G x i|) q volume := by
        apply eLpNorm_mono_ae hnm.aestronglyMeasurable
        exact ae_of_all _ fun x => by
          rw [Finset.sum_apply, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
          exact vecEuclideanNorm_le_sum_abs _
      _ ≤ ∑ i : Fin (k + 2), eLpNorm (fun x => |G x i|) q volume := eLpNorm_sum_le hq
      _ ≤ ∑ _i : Fin (k + 2), C * eLpNorm f q volume := by
        apply Finset.sum_le_sum
        intro i _
        simp_rw [← Real.norm_eq_abs]
        rw [eLpNorm_norm _ (hm i).aestronglyMeasurable]
        exact hb i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact ⟨hG, hs.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness) hC) hfp.eLpNorm_lt_top), hs⟩

end IsotropicDrift.Foundations.DeRham
