/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.Attachment
public import IsotropicDrift.Foundations.SweepCore.SourceSplit
public import IsotropicDrift.Foundations.SweepCore.SegmentCurrent
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Measure.BallVolume

/-!
# The current transferring the parent-region source

At Section 8 the difference between the original scalar source and
the balanced exterior source is supported in the parent region.
The segment current has precisely this weak divergence and stays in
the closed parent region.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem hasCompactSupport_of_zero_off {f : Vec d → ℝ} {K : Set (Vec d)}
    (hK : IsCompact K) (hf : ∀ x ∉ K, f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK (fun x h => by
    by_contra hx
    exact h (hf x hx))

private theorem tsupport_subset_of_zero_off {f : Vec d → ℝ} {K : Set (Vec d)}
    (hK : IsClosed K) (hf : ∀ x ∉ K, f x = 0) : tsupport f ⊆ K :=
  closure_minimal (fun x h => by by_contra hx; exact h (hf x hx)) hK

private theorem integrable_of_memLp_support {U : Set (Vec d)} (hU : MeasurableSet U)
    (hUf : volume U < ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Vec d → ℝ}
    (hf : MemLp f p volume) (hfs : ∀ x ∉ U, f x = 0) : Integrable f volume := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUf.ne
  have he : U.indicator f = f := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hfs x hx]
  have hi : IntegrableOn f U := (hf.restrict U).integrable hp
  exact he ▸ hi.integrable_indicator hU

/-- The concrete mean-zero residual and its segment correction
in Section 8. The center density is integrated on the open sweep
ball, as required for the zero-extended Neumann solve. -/
theorem parentCurrent_spec (hd : 2 ≤ d) {c : Vec d} {R : ℝ} (hR : 0 < R)
    {Ω Z : Set (Vec d)} (hΩm : MeasurableSet Ω)
    (hΩU : Ω ⊆ euclideanBall c R) (hΩ : Ω.Nonempty)
    (hZm : MeasurableSet Z) (hZU : Z ⊆ euclideanBall c R) (hZ₀ : 0 < volume Z)
    (hZ : Z ⊆ sweepCenters Ω)
    {s : Vec d → ℝ} (hs : Measurable s) (hsupp : ∀ x ∉ euclideanBall c R, s x = 0)
    (hsLp : MemLp s (2 * d : ℕ) volume) (hs₀ : (∫ x, s x) = 0) :
    let U := euclideanBall c R
    let g₀ := (U \ Ω).indicator s
    let g := balanceSweepSource U Z g₀
    let v := bogovskiiCurrent (sweepCenterDensity Z) (s - g)
    MeanZeroOn U g ∧ MemLp g (2 * d : ℕ) volume ∧
      VecMemLp (2 * d : ℕ) univ v ∧ has_divergence v (s - g) ∧
      (∀ x ∉ closure Ω, v x = 0) ∧
      (∀ p ≥ 1, MemLp s p volume →
        eLpNorm g p (volumeOn U) ≤
          (1 + ENNReal.ofReal ((volume U).toReal / (volume Z).toReal)) *
            eLpNorm s p (volumeOn (U \ Ω))) := by
  intro U g₀ g v
  have hU : MeasurableSet U := measurableSet_euclideanBall c R
  have hUfin : volume U < ∞ := (volume_euclideanBall_ne_top c hR.le).lt_top
  have hZfin := (measure_mono hZU).trans_lt hUfin
  let P : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)
  have hp : 1 ≤ P := by
    dsimp [P]
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  let θ := sweepCenterDensity Z
  let f := s - g
  have hθm : Measurable θ := measurable_const.indicator hZm
  have hθU : ∀ x ∉ U, θ x = 0 := fun x hx => indicator_of_notMem (fun hz => hx (hZU hz)) _
  have hθZ : tsupport θ ⊆ closure Z :=
    tsupport_subset_of_zero_off isClosed_closure (fun x hx =>
      indicator_of_notMem (fun hz => hx (subset_closure hz)) _)
  have hballClosed : U ⊆ euclideanClosedBall c R :=
    euclideanBall_subset_euclideanClosedBall c R
  let K := euclideanClosedBall c R
  have hK : IsCompact K := isCompact_euclideanClosedBall c hR.le
  have hKU : K ⊆ euclideanBall c (2 * R) := euclideanClosedBall_subset_euclideanBall hR.le
      (by linarith)
  have hθc : HasCompactSupport θ := hasCompactSupport_of_zero_off hK (fun x hx =>
    hθU x fun h => hx (hballClosed h))
  have hθB : tsupport θ ⊆ euclideanBall c (2 * R) :=
    (tsupport_subset_of_zero_off hK.isClosed (fun x hx => hθU x fun h => hx
        (hballClosed h))).trans hKU
  let M := (volume Z).toReal⁻¹
  have hM : 0 ≤ M := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hθM (x : Vec d) : |θ x| ≤ M := by
    by_cases hx : x ∈ Z
    · change |Z.indicator (fun _ => M) x| ≤ M
      rw [indicator_of_mem hx, abs_of_nonneg hM]
    · rw [show θ x = 0 from indicator_of_notMem hx _, abs_zero]
      exact hM
  have hθint : Integrable θ volume :=
    (integrableOn_const hZfin.ne).integrable_indicator hZm
  have hθone : (∫ x, θ x) = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hθU]
    exact integral_sweepCenterDensity hZm hZU hZ₀ hZfin
  have hg₀ : MemLp g₀ P (volumeOn U) := (hsLp.indicator (hU.diff hΩm)).restrict U
  have hbal := balanceSweepSource_spec hZm hZU hZ₀ hUfin hp hg₀
  have hgU : ∀ x ∉ U, g x = 0 := by
    intro x hx
    change g₀ x - (∫ y in U, g₀ y) * θ x = 0
    rw [show g₀ x = 0 from indicator_of_notMem (fun h => hx h.1) _, hθU x hx, mul_zero, sub_zero]
  have hgLp : MemLp g P volume := by
    have hm : U.indicator g = g := by
      funext x
      by_cases hx : x ∈ U
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hgU x hx]
    rw [← hm, memLp_indicator_iff_restrict hU]
    exact hbal.2.1
  have hg₁ : (∫ x, g x) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgU]
    exact hbal.1
  have hfm : Measurable f := hs.sub (((hs.indicator (hU.diff hΩm))).sub (measurable_const.mul hθm))
  have hfLp : MemLp f P volume := hsLp.sub hgLp
  have hsi := integrable_of_memLp_support hU hUfin hp hsLp hsupp
  have hgi := integrable_of_memLp_support hU hUfin hp hgLp hgU
  have hfi : Integrable f volume := hsi.sub hgi
  have hf₀ : (∫ x, f x) = 0 := by
    change (∫ x, s x - g x) = 0
    rw [integral_sub hsi hgi, hs₀, hg₁, sub_zero]
  have hfΩ : ∀ x ∉ closure Ω, f x = 0 := by
    intro x hx
    have hθz : θ x = 0 :=
      indicator_of_notMem (fun h => hx (sweepCenters_subset_closure hΩ (hZ h))) _
    change s x - (g₀ x - (∫ y in U, g₀ y) * θ x) = 0
    rw [hθz, mul_zero, sub_zero]
    by_cases hxU : x ∈ U
    · rw [show g₀ x = s x from indicator_of_mem (show x ∈ U \ Ω from ⟨hxU,
        fun h => hx (subset_closure h)⟩) _, sub_self]
    · rw [show g₀ x = 0 from indicator_of_notMem (fun h => hxU h.1) _, hsupp x hxU, sub_zero]
  have hfK : ∀ x ∉ K, f x = 0 := by
    intro x hx
    exact hfΩ x (fun h => hx (closure_minimal (hΩU.trans hballClosed) hK.isClosed h))
  have hfc := hasCompactSupport_of_zero_off hK hfK
  have hfB := (tsupport_subset_of_zero_off hK.isClosed hfK).trans hKU
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hcast : ENNReal.ofReal (2 * (d : ℝ)) = P := by
    dsimp [P]
    exact_mod_cast (ENNReal.ofReal_natCast (2 * d))
  have hvLp : ∀ i : Fin d, MemLp (fun x => v x i) P volume := by
    rw [← hcast]
    exact memLp_bogovskiiCurrent_of_bounded_density hd (by positivity : 0 < 2 * R)
      (by linarith only [hd'] : (1 : ℝ) ≤ 2 * d) hM hθm hθM hθc hθB hfi hfc hfB (hcast.symm ▸ hfLp)
  have hvs : tsupport v ⊆ closure Ω := by
    apply (tsupport_bogovskiiCurrent_subset hθc hfc.isCompact subset_rfl).trans
    rintro x ⟨a, ha, y, hy, hs⟩
    have haZ : a ∈ sweepCenters Ω :=
      closure_minimal hZ (isClosed_sweepCenters Ω) (hθZ ha)
    exact StarConvex.segment_subset haZ (tsupport_subset_of_zero_off isClosed_closure hfΩ hy) hs
  refine ⟨hbal.1, hgLp, ?_, has_divergence_bogovskiiCurrent_of_measurable_density
    (by omega) hθm hθint hθc hθone hfm hfi hfc hf₀,
    fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hvs h)), ?_⟩
  · intro i
    rw [Measure.restrict_univ]
    exact hvLp i
  · intro p hp' hsp
    have hp₀ : MemLp g₀ p (volumeOn U) := (hsp.indicator (hU.diff hΩm)).restrict U
    have hb := (balanceSweepSource_spec hZm hZU hZ₀ hUfin hp' hp₀).2.2
    change eLpNorm g p (volumeOn U) ≤ _ * eLpNorm g₀ p (volumeOn U) at hb
    unfold g₀ volumeOn at hb
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hU.diff hΩm),
        Measure.restrict_restrict (hU.diff hΩm),
      inter_eq_left.mpr sdiff_subset] at hb
    exact hb

end IsotropicDrift.Foundations.SweepCore
