/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundSmoothDensity
public import IsotropicDrift.Foundations.Bogovskii.ReflectionGradientLp

/-!
# Smooth reflected approximants for the unit sphere

For smooth functions near the unit ball, a cutoff supplies
a global smooth version of the exterior reflection and preserves the
interface values.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- There is a compactly supported ambient smooth version of the
inversion pullback on a neighbourhood of the closed outer collar. -/
theorem exists_smooth_reflect_outer {d : ℕ} {b : ℝ} (hb : 1 < b)
    {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧
      (∀ x : Vec d, 1 ≤ vecNormSq x → vecNormSq x ≤ b → v =ᶠ[𝓝 x] u ∘ sphereInversion) := by
  let K : Set (Vec d) := {x | 1 ≤ vecNormSq x ∧ vecNormSq x ≤ b}
  have hq : Continuous (vecNormSq (d := d)) := by
    unfold vecNormSq vecDot
    fun_prop
  have hKcl : IsClosed K := isClosed_Icc.preimage hq
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hKB : K ⊆ euclideanClosedBall (0 : Vec d) b := by
    intro x hx
    have hxb : vecNormSq x ≤ b := hx.2
    change euclideanSqDist x 0 ≤ b ^ 2
    have h : euclideanSqDist x 0 = vecNormSq x := by simp [euclideanSqDist]
    rw [h]
    exact hxb.trans (by nlinarith)
  have hK := (isCompact_euclideanClosedBall (0 : Vec d) hb₀.le).of_isClosed_subset hKcl hKB
  have hK₀ : K ⊆ ({0}ᶜ : Set (Vec d)) := by
    intro x hx
    have hxq : 1 ≤ vecNormSq x := hx.1
    show x ≠ 0
    intro he
    rw [vecNormSq_eq_zero_iff.mpr he] at hxq
    linarith
  obtain ⟨η, hη, hηc, hηs, hηone⟩ := exists_compactSmoothCutoff_one_nhds
    hK isOpen_compl_singleton hK₀
  let v := η * (u ∘ sphereInversion)
  have hvs : ContDiff ℝ (⊤ : ℕ∞) v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · have hn : x ∉ tsupport η := fun h => (hηs h) hx
      have h0 : η =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      have he : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [h0] with y hy
        simp only [v, Pi.mul_apply, hy, Pi.zero_apply, zero_mul]
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq he
    · exact hη.contDiffAt.mul (hu.contDiffAt.comp x
        (contDiffOn_sphereInversion.contDiffAt (isOpen_compl_singleton.mem_nhds hx)))
  refine ⟨v, hvs, hηc.mul_right, fun x hx₁ hx₂ => ?_⟩
  have h : x ∈ K := ⟨hx₁, hx₂⟩
  filter_upwards [hηone.filter_mono (nhds_le_nhdsSet h)] with y hy
  simp only [v, Pi.mul_apply, hy, one_mul]

/-- The approximating outer gradients are reflected inner gradients.
The reflected values and derivatives converge in the original exponent. -/
theorem exists_reflectedSmoothDensity {d : ℕ} {b : ℝ} (hb : 1 < b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (u : W1pFunction (euclideanBall (0 : Vec d) 1) p) :
    ∃ φ ψ : ℕ → Vec d → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (φ n) ∧ HasCompactSupport (ψ n)) ∧
      (∀ n x, vecNormSq x = 1 → φ n x = ψ n x) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p
        (volumeOn (euclideanBall (0 : Vec d) 1))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (classicalGradient (φ n) x - u.grad x))
        p (volumeOn (euclideanBall (0 : Vec d) 1))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => ψ n x - u (sphereInversion x)) p
        (volumeOn (outerSphereCollar b))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        vecEuclideanNorm (classicalGradient (ψ n) x - inversionGradient u.grad x))
        p (volumeOn (outerSphereCollar b))) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hφc, htφ, htG⟩ := exists_roundSmoothDensity hp hpt u
  choose ψ hψ hψc hψe using fun n => exists_smooth_reflect_outer hb (hφ n)
  refine ⟨φ, ψ, fun n => ⟨hφ n, hψ n⟩, fun n => ⟨hφc n, hψc n⟩, ?_, htφ, htG, ?_, ?_⟩
  · intro n x hx
    have h := (hψe n x hx.ge (hx.trans_le hb.le)).self_of_nhds
    exact (h.trans (congrArg (φ n) (sphereInversion_eq_self_of_vecNormSq_eq_one hx))).symm
  · let A := ENNReal.ofReal (b ^ d) ^ (1 / p).toReal
    have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    have hμ := Measure.restrict_mono_set (volume : Measure (Vec d))
      (innerSphereCollar_subset_unitBall (b := b))
    have hV (n : ℕ) :
        eLpNorm (fun x => ψ n x - u (sphereInversion x)) p (volumeOn (outerSphereCollar b)) ≤
          A * eLpNorm (fun x => φ n x - u x) p (volumeOn (euclideanBall (0 : Vec d) 1)) := by
      have hm := ((hφ n).continuous.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable).mono_ac
        hμ.absolutelyContinuous
      have he : (fun x => ψ n x - u (sphereInversion x)) =ᵐ[volumeOn (outerSphereCollar b)]
          (fun x => φ n (sphereInversion x) - u (sphereInversion x)) := by
        filter_upwards [ae_restrict_mem (isOpen_outerSphereCollar b).measurableSet] with x hx
        rw [(hψe n x hx.1.le hx.2.le).self_of_nhds]
        rfl
      rw [eLpNorm_congr_ae he]
      exact (eLpNorm_comp_sphereInversion_outer_le hb hm).trans (mul_le_mul_right
        (eLpNorm_mono_measure _ hμ) _)
    have ht := ENNReal.Tendsto.const_mul htφ (Or.inr hA)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) hV
  · let A := ENNReal.ofReal (b ^ d) ^ (1 / p).toReal
    have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    have hμ := Measure.restrict_mono_set (volume : Measure (Vec d))
      (innerSphereCollar_subset_unitBall (b := b))
    have hV (n : ℕ) :
        eLpNorm (fun x => vecEuclideanNorm (classicalGradient (ψ n) x - inversionGradient u.grad x))
          p (volumeOn (outerSphereCollar b)) ≤ A *
        eLpNorm (fun x => vecEuclideanNorm (classicalGradient (φ n) x - u.grad x))
          p (volumeOn (euclideanBall (0 : Vec d) 1)) := by
      have hm : AEMeasurable (classicalGradient (φ n) - u.grad) (volumeOn (innerSphereCollar b)) := by
        apply AEMeasurable.of_eval
        intro k
        exact ((continuous_classicalGradient_coordinate ((hφ n).of_le (by simp)) k).aemeasurable.sub
          (u.gradMemLp k).aestronglyMeasurable.aemeasurable).mono_ac
          hμ.absolutelyContinuous
      have he : (fun x => vecEuclideanNorm (classicalGradient (ψ n) x - inversionGradient u.grad x))
          =ᵐ[volumeOn (outerSphereCollar b)]
          (fun x => vecEuclideanNorm (inversionGradient (classicalGradient (φ n) - u.grad) x)) := by
        filter_upwards [ae_restrict_mem (isOpen_outerSphereCollar b).measurableSet] with x hx
        have hx₀ : x ≠ 0 := fun he => by
          have hp : 1 < vecNormSq x := hx.1
          rw [vecNormSq_eq_zero_iff.mpr he] at hp
          linarith
        have hx' := ((hψ n).differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq
          (hψe n x hx.1.le hx.2.le).symm
        have hEq : classicalGradient (ψ n) x = classicalGradient (φ n ∘ sphereInversion) x := by
          ext k
          rw [classicalGradient_apply, classicalGradient_apply, hx'.fderiv]
        rw [hEq, classicalGradient_comp_sphereInversion hx₀ ((hφ n).differentiable (by simp) _),
          inversionGradient_sub, Pi.sub_apply]
      rw [eLpNorm_congr_ae he]
      exact (eLpNorm_inversionGradient_outer_le hb hm).trans (mul_le_mul_right
        (eLpNorm_mono_measure _ hμ) _)
    have ht := ENNReal.Tendsto.const_mul htG (Or.inr hA)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) hV

end IsotropicDrift.Foundations.Bogovskii
