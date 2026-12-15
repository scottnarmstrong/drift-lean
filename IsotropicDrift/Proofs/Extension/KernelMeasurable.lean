/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Foundations.ExtensionCore.Kernel
import IsotropicDrift.Proofs.Extension.ExteriorIntegrals
import IsotropicDrift.Proofs.Extension.MeasurableExterior
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint measurability of the moving exterior average

On each bounded window the cutoff integral is continuous in the spatial
point and inverse depth. Exhausting the space by windows recovers the
kernel integral on the obstacle interior.
-/

public section

open MeasureTheory hiding extend
open PDE Set Filter
open scoped Topology

namespace IsotropicDrift.Construction

open Foundations.ExtensionCore Foundations.Extension

variable {d : ℕ} {A : Type*} [MeasurableSpace A]

private theorem continuous_cutoff_integral {u : Vec d → ℝ} {W : Set (Vec d)}
    (hu : IntegrableOn u W) :
    Continuous (fun z : Vec d × ℝ => ∫ y in W, cutoff (z.2 • (y - z.1)) * u y) := by
  obtain ⟨hsm, _, hb, _, _⟩ := cutoff_properties d
  have hc (y : Vec d) : Continuous (fun z : Vec d × ℝ => cutoff (z.2 • (y - z.1))) :=
    hsm.continuous.comp (continuous_snd.smul (continuous_const.sub continuous_fst))
  refine continuous_iff_continuousAt.mpr fun z => ?_
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict W)
    (l := 𝓝 z) (F := fun v y => cutoff (v.2 • (y - v.1)) * u y)
    (fun y => ‖u y‖) ?_ ?_ hu.norm ?_
  · exact Eventually.of_forall fun v =>
      (hsm.continuous.comp ((continuous_const (y := v.2)).smul
        (continuous_id.sub (continuous_const (y := v.1)))) :
        Continuous (fun y => cutoff (v.2 • (y - v.1)))).aestronglyMeasurable.mul hu.aestronglyMeasurable
  · exact Eventually.of_forall fun v => Eventually.of_forall fun y => by
      rw [norm_mul, Real.norm_eq_abs (cutoff _), abs_of_nonneg (hb _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb _).2
  · exact Eventually.of_forall fun y => ((hc y).tendsto z).mul tendsto_const_nhds

private theorem measurable_window_cutoff_integral {B : A → Set (Label d)} {u : A → Vec d → ℝ}
    (hread : ∀ S : BoundedBorel (univ : Set (Vec d)),
      Measurable fun a => ∫ x in S.val ∩ (obstacleSet (B a))ᶜ, u a x)
    (hdata : ∀ a (S : BoundedBorel (univ : Set (Vec d))),
      IntegrableOn (u a) (S.val ∩ (obstacleSet (B a))ᶜ))
    (S : BoundedBorel (univ : Set (Vec d))) :
    Measurable (fun z : (Vec d × ℝ) × A =>
      ∫ y in S.val ∩ (obstacleSet (B z.2))ᶜ, cutoff (z.1.2 • (y - z.1.1)) * u z.2 y) := by
  obtain ⟨hsm, _, hb, _, _⟩ := cutoff_properties d
  let H (z : Vec d × ℝ) (a : A) :=
    ∫ y in S.val ∩ (obstacleSet (B a))ᶜ, cutoff (z.2 • (y - z.1)) * u a y
  have hc (a : A) : Continuous (fun z => H z a) := continuous_cutoff_integral (hdata a S)
  have hm (z : Vec d × ℝ) : Measurable (H z) := by
    have hf : Continuous (fun y : Vec d => cutoff (z.2 • (y - z.1))) :=
      hsm.continuous.comp ((continuous_const (y := z.2)).smul
        (continuous_id.sub (continuous_const (y := z.1))))
    exact measurable_integral_mul_exterior hread hdata S hf.measurable (fun _ => hb _)
  exact measurable_uncurry_of_continuous_of_measurable (u := H) hc hm

private noncomputable def window (d n : ℕ) : BoundedBorel (univ : Set (Vec d)) :=
  ⟨Metric.closedBall 0 (n : ℝ), Metric.isClosed_closedBall.measurableSet,
    Metric.isBounded_closedBall, subset_univ _⟩

private theorem eventually_window_kernel_integral {E : Set (Vec d)} {x : Vec d}
    (ht : 0 < exteriorDepth E x) (u : Vec d → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (∫ y in (window d n).val ∩ E, exteriorWeight E cutoff x y * u y) =
        ∫ y in E, exteriorWeight E cutoff x y * u y := by
  let t := exteriorDepth E x
  have hlarge : ∀ᶠ n : ℕ in atTop, ‖x‖ + 3 * t ≤ (n : ℝ) :=
    eventually_atTop.mpr ⟨⌈‖x‖ + 3 * t⌉₊,
      fun n hn => (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)⟩
  filter_upwards [hlarge] with n hn
  rw [← Measure.restrict_restrict (window d n).property.1]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hout : y ∉ euclideanBall x (3 * t) := by
    intro hyb
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) ht)).mp hyb
    apply hy
    change dist y 0 ≤ (n : ℝ)
    rw [dist_zero_right]
    have h₁ := norm_le_norm_sub_add y x
    have h₂ : ‖y - x‖ ≤ 3 * t := (norm_le_vecEuclideanNorm _).trans hy'.le
    linarith only [h₁, h₂, hn]
  rw [exteriorWeight_eq_zero ht cutoff_eq_zero hout, zero_mul]

/-- On the obstacle interior the cutoff integral is jointly measurable.
The zero value elsewhere allows it to be used without any integrability
assumption on the full-space representative. -/
theorem measurable_interior_kernel_integral {B : A → Set (Label d)}
    (hB : Measurable[inferInstance, ballsSigma] B)
    (hne : ∀ a, (obstacleSet (B a))ᶜ.Nonempty) {u : A → Vec d → ℝ}
    (hread : ∀ S : BoundedBorel (univ : Set (Vec d)),
      Measurable fun a => ∫ x in S.val ∩ (obstacleSet (B a))ᶜ, u a x)
    (hdata : ∀ a (S : BoundedBorel (univ : Set (Vec d))),
      IntegrableOn (u a) (S.val ∩ (obstacleSet (B a))ᶜ)) :
    Measurable (fun z : A × Vec d =>
      (interior (obstacleSet (B z.1))).indicator
        (fun x => ∫ y in (obstacleSet (B z.1))ᶜ,
          exteriorWeight (obstacleSet (B z.1))ᶜ cutoff x y * u z.1 y) z.2) := by
  let E (a : A) := (obstacleSet (B a))ᶜ
  let t (z : A × Vec d) := exteriorDepth (E z.1) z.2
  let I : Set (A × Vec d) := {z | z.2 ∈ interior (obstacleSet (B z.1))}
  have hI (z : A × Vec d) : z ∈ I ↔ 0 < t z := by
    have he : z ∈ I ↔ z.2 ∉ closure (E z.1) := by
      simp only [I, E, mem_ofPred_eq, closure_compl, notMem_compl_iff]
    exact he.trans ⟨exteriorDepth_pos (hne z.1), fun ht hx =>
      ht.ne' (exteriorDepth_eq_zero_of_mem_closure (hne z.1) hx)⟩
  have ht : Measurable t := measurable_exteriorDepth hB hne
  have hIm : MeasurableSet I := by
    have he : I = {z | 0 < t z} := Set.ext hI
    rw [he]
    exact measurableSet_lt measurable_const ht
  let Q (z : A × Vec d) : (Vec d × ℝ) × A := ((z.2, (t z)⁻¹), z.1)
  let W (n : ℕ) (v : (Vec d × ℝ) × A) :=
    ∫ y in (window d n).val ∩ (obstacleSet (B v.2))ᶜ,
      cutoff (v.1.2 • (y - v.1.1)) * u v.2 y
  let F (n : ℕ) := W n ∘ Q
  let G (z : A × Vec d) :=
    ∫ y in E z.1, exteriorWeight (E z.1) cutoff z.2 y * u z.1 y
  change Measurable (I.indicator G)
  have hparam : Measurable Q :=
    (measurable_snd.prodMk ht.inv).prodMk measurable_fst
  have hF (n : ℕ) : Measurable (F n) := by
    have hW : Measurable (W n) := measurable_window_cutoff_integral hread hdata (window d n)
    exact hW.comp hparam
  have hlim : Tendsto (fun n => I.indicator (F n)) atTop (𝓝 (I.indicator G)) := by
    apply tendsto_pi_nhds.mpr
    intro z
    by_cases hz : z ∈ I
    · have hp := (hI z).mp hz
      have hEq : ∀ᶠ n : ℕ in atTop, (I.indicator (F n)) z = G z := by
        simpa only [indicator_of_mem hz, F, W, Q, G, Function.comp_apply, exteriorWeight, t, E] using eventually_window_kernel_integral hp (u z.1)
      rw [indicator_of_mem hz]
      exact tendsto_const_nhds.congr' (hEq.mono fun _ he => he.symm)
    · simpa only [indicator_of_notMem hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact measurable_of_tendsto_metrizable (fun n => (hF n).indicator hIm) hlim

end IsotropicDrift.Construction

end
