/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.KernelCancellation
public import PDEFoundation.Analysis.Newtonian.WeakType.DecompositionExceptional
public import PDEFoundation.Analysis.Newtonian.WeakType.DecompositionGoodBadL1
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stopping-cube estimate for the bad part of a scalar kernel

Reuse the dyadic stopping cubes, their mass estimate, and the
cancellation of each bad part. The kernel can depend separately on
the observation point and the source point.
-/

public section

open BoxIntegral MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE PDE.NewtonWeakType

/-- A scalar kernel with a bounded cutoff and a uniform difference
estimate in the source variable, on a specified integration set. -/
structure KernelSourceDifference {d : ℕ} (V : Set (Vec d))
    (K : Vec d → Vec d → ℝ) (A M : ℝ) : Prop where
  measurable : Measurable (Function.uncurry K)
  bounded : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M
  nonneg : 0 ≤ A
  difference : ∀ x ∈ V, ∀ c ∈ V, ∀ z ∈ V,
    0 < vecEuclideanNorm (x - c) →
    2 * vecEuclideanNorm (z - c) ≤ vecEuclideanNorm (x - c) →
    |K x z - K x c| ≤ A * vecEuclideanNorm (z - c) / vecEuclideanNorm (x - c) ^ (d + 1)

/-- Kernel integrals pair linearly with integrable data at every
observation point of the integration set. -/
theorem kernelIntegral_sub {d : ℕ} {V : Set (Vec d)} {K : Vec d → Vec d → ℝ}
    {A M : ℝ} (hV : MeasurableSet V) (hK : KernelSourceDifference V K A M)
    {f g : Vec d → ℝ} (hf : IntegrableOn f V) (hg : IntegrableOn g V)
    {x : Vec d} (hx : x ∈ V) :
    kernelIntegral V K (f - g) x = kernelIntegral V K f x - kernelIntegral V K g x := by
  simp only [kernelIntegral, Pi.sub_apply, mul_sub]
  exact integral_sub (integrableOn_kernel_mul hV hK.measurable hK.bounded hf hx)
    (integrableOn_kernel_mul hV hK.measurable hK.bounded hg hx)

/-- A jointly measurable kernel applied to (L^1) data is measurable,
after choosing any measurable representative of the source. -/
theorem measurable_kernelIntegral {d : ℕ} (V : Set (Vec d)) {K : Vec d → Vec d → ℝ}
    (hK : Measurable (Function.uncurry K)) {g : Vec d → ℝ}
    (hg : AEMeasurable g (volumeOn V)) :
    Measurable (kernelIntegral V K g) := by
  let G := hg.mk g
  have he : kernelIntegral V K g = kernelIntegral V K G := by
    funext x
    apply integral_congr_ae
    filter_upwards [hg.ae_eq_mk] with z hz
    rw [hz]
  rw [he]
  exact ((hK.mul (hg.measurable_mk.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volumeOn V)).measurable

private theorem czCenter_mem_cube {d : ℕ} {I : Box (Fin d)} {F : Vec d → Vec d} {t : ℝ}
    (S : CZStopping I F t) (k : S.ι) : czCenter S k ∈ (S.cube k : Set (Vec d)) := by
  rw [Box.mem_coe, Box.mem_def]
  intro i
  change (S.cube k).lower i < ((S.cube k).lower i + (S.cube k).upper i) / 2 ∧
    ((S.cube k).lower i + (S.cube k).upper i) / 2 ≤ (S.cube k).upper i
  have hi := (S.cube k).lower_lt_upper i
  constructor <;> linarith only [hi]

private theorem kernelIntegral_badSum {d : ℕ} {I : Box (Fin d)} {F : Vec d → Vec d} {t : ℝ}
    (S : CZStopping I F t) {K : Vec d → Vec d → ℝ} {A M : ℝ}
    (hK : KernelSourceDifference (I : Set (Vec d)) K A M)
    (hF : ∀ i, IntegrableOn (fun x => F x i) (I : Set (Vec d))) (j : Fin d)
    (hg : IntegrableOn (fun x => czGood S x j) (I : Set (Vec d)))
    {x : Vec d} (hx : x ∈ (I : Set (Vec d))) :
    kernelIntegral (I : Set (Vec d)) K ((fun z => F z j) - fun z => czGood S z j) x =
      tsum (fun k => kernelIntegral (I : Set (Vec d)) K (fun z => czBad S k z j) x) := by
  let V : Set (Vec d) := I
  let Q (k : S.ι) : Set (Vec d) := S.cube k
  let Z := ⋃ k, Q k
  let b (z : Vec d) := F z j - czGood S z j
  have hZ : MeasurableSet Z := MeasurableSet.iUnion fun k => (S.cube k).measurableSet_coe
  have hZV : Z ⊆ V := iUnion_subset (czCube_subset_root S)
  have hInt : IntegrableOn (fun z => K x z * b z) V :=
    integrableOn_kernel_mul I.measurableSet_coe hK.measurable hK.bounded
      (show IntegrableOn b V from (hF j).sub hg) hx
  have he : (∫ z in V, K x z * b z) = ∫ z in Z, K x z * b z := by
    have heq : (fun z => K x z * b z) = Z.indicator (fun z => K x z * b z) := by
      funext z
      by_cases hz : z ∈ Z
      · rw [indicator_of_mem hz]
      · have hnot (k : S.ι) : z ∉ Q k := fun h => hz (mem_iUnion.mpr ⟨k, h⟩)
        rw [indicator_of_notMem hz]
        simp only [b, czGood_of_notMem S hnot, sub_self, mul_zero]
    conv_lhs => rw [heq]
    rw [setIntegral_indicator hZ, inter_eq_right.mpr hZV]
  change (∫ z in V, K x z * b z) = _
  rw [he, integral_iUnion (fun k => (S.cube k).measurableSet_coe) S.pairwise_disjoint
    (hInt.mono_set hZV)]
  congr 1
  funext k
  have hk : (∫ z in Q k, K x z * b z) = ∫ z in Q k, K x z * czBad S k z j := by
    apply setIntegral_congr_fun (S.cube k).measurableSet_coe
    intro z hz
    simp only [b, czGood_of_mem S hz, czBad_of_mem S hz, Pi.sub_apply]
  rw [hk]
  symm
  unfold kernelIntegral
  have hInd : (fun z => K x z * czBad S k z j) =
      (Q k).indicator (fun z => K x z * czBad S k z j) := by
    funext z
    by_cases hz : z ∈ Q k
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, czBad_of_notMem S hz, Pi.zero_apply, mul_zero]
  conv_lhs => rw [hInd]
  rw [setIntegral_indicator (S.cube k).measurableSet_coe,
    inter_eq_right.mpr (czCube_subset_root S k)]

/-- The sum of bad parts has an exterior (L^1) bound independent of
the cutoff. The exceptional set is the union of twice-enlarged
stopping cubes. -/
theorem lintegral_kernelIntegral_badPart_le {d : ℕ} (hd : 0 < d)
    {I : Box (Fin d)} {F : Vec d → Vec d} {t : ℝ} (S : CZStopping I F t)
    {K : Vec d → Vec d → ℝ} {A M : ℝ} (hK : KernelSourceDifference (I : Set (Vec d)) K A M)
    (hF : ∀ i, IntegrableOn (fun x => F x i) (I : Set (Vec d))) (j : Fin d)
    (hg : IntegrableOn (fun x => czGood S x j) (I : Set (Vec d))) :
    ∫⁻ x in (I : Set (Vec d)) \ ⋃ k, czDilate S k,
      ‖kernelIntegral (I : Set (Vec d)) K ((fun z => F z j) - fun z => czGood S z j) x‖ₑ ≤
      (2 * ENNReal.ofReal (hormanderConst d * A)) *
        ∫⁻ z in (I : Set (Vec d)), ENNReal.ofReal (vecEuclideanNorm (F z)) := by
  let V : Set (Vec d) := I
  let E := V \ ⋃ k, czDilate S k
  let b (k : S.ι) (z : Vec d) := czBad S k z j
  let C := ENNReal.ofReal (hormanderConst d * A)
  have hE : MeasurableSet E := I.measurableSet_coe.diff
    (MeasurableSet.iUnion fun k => measurableSet_euclideanBall _ _)
  have hb (k : S.ι) : Integrable (b k) :=
    integrable_czBad_coord (S := S) hF k j
  have : NeZero d := ⟨hd.ne'⟩
  calc
    _ ≤ ∫⁻ x in E, tsum (fun k => ‖kernelIntegral V K (b k) x‖ₑ) := by
      apply setLIntegral_mono' hE
      intro x hx
      rw [kernelIntegral_badSum S hK hF j hg hx.1]
      exact enorm_tsum_le_tsum_enorm
    _ = tsum (fun k => ∫⁻ x in E, ‖kernelIntegral V K (b k) x‖ₑ) := by
      apply lintegral_tsum
      intro k
      exact ((measurable_kernelIntegral V hK.measurable (hb k).aemeasurable.restrict).enorm).aemeasurable
    _ ≤ tsum (fun k => C * ∫⁻ z, ENNReal.ofReal (vecEuclideanNorm (czBad S k z))) := by
      apply ENNReal.tsum_le_tsum
      intro k
      have hsub : E ⊆ V \ czDilate S k := fun _ hx => ⟨hx.1, fun h => hx.2 (mem_iUnion.mpr ⟨k, h⟩)⟩
      have hc := czCube_subset_root S k (czCenter_mem_cube S k)
      have hz (z : Vec d) (_ : z ∈ V) (hz : czRadius S k < vecEuclideanNorm (z - czCenter S k)) :
          b k z = 0 := by
        have hz' : z ∉ (S.cube k : Set (Vec d)) :=
          fun h => (not_le.mpr hz) (vecEuclideanNorm_sub_czCenter_le S hd h)
        simp only [b, czBad_of_notMem S hz', Pi.zero_apply]
      have hm : (∫ z in V, b k z) = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · exact integral_czBad_coord (S := S) hF k j
        · intro z hz'
          simp only [b, czBad_of_notMem S (fun h => hz' (czCube_subset_root S k h)), Pi.zero_apply]
      refine (lintegral_mono_set hsub).trans ((lintegral_kernelIntegral_exterior_le I.measurableSet_coe
        hK.measurable hK.bounded hK.nonneg hK.difference (hb k).integrableOn hm hc
        (czRadius_pos S hd k) hz).trans ?_)
      apply mul_le_mul_right
      refine (lintegral_mono_set (subset_univ V)).trans ?_
      rw [Measure.restrict_univ]
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (abs_apply_le_vecEuclideanNorm _ _)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, mul_comm (2 : ℝ≥0∞), mul_assoc]
      exact mul_le_mul_right (tsum_lintegral_vecEuclideanNorm_czBad_le (S := S) hF) _

end IsotropicDrift.Foundations.Bogovskii
