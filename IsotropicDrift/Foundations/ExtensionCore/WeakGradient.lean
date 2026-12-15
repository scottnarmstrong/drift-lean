/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Norms
import IsotropicDrift.Foundations.ExtensionCore.RegularizedSobolev
import IsotropicDrift.Foundations.ExtensionCore.WeakLimit
import IsotropicDrift.Foundations.Extension.ExteriorLocal
import IsotropicDrift.Foundations.Extension.LocalLipschitz
import PDEFoundation.Sobolev.WeakDerivative.Congruence
import PDEFoundation.Sobolev.Ch4.Local

/-!
# Weak gradient of the fixed-obstacle extension

The positive-radius approximations give the weak gradient across the
boundary. Local uniqueness identifies it with the prescribed weak
gradient on the exterior and with the classical gradient on the open
obstacle (Section 8).
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private theorem extend_locally_lipschitz_on_interior {Bs : Set (Label d)}
    {p θ : ℝ} (hp : 1 ≤ p) (hθ : 0 < θ) (hne : (obstacleSet Bs)ᶜ.Nonempty)
    (hdens : ∀ z ∈ (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal)
    {u : Vec d → ℝ} (hu : MemLp u (ENNReal.ofReal p) (volumeOn (obstacleSet Bs)ᶜ))
    {x : Vec d} (hx : x ∈ interior (obstacleSet Bs)) :
    ∃ δ : ℝ, ∃ L : ℝ≥0, 0 < δ ∧ LipschitzOnWith L (extend Bs u) (ball x δ) := by
  let E := (obstacleSet Bs)ᶜ
  let t := exteriorDepth E x
  have hxc : x ∉ closure E := by simpa only [E, closure_compl, notMem_compl_iff] using hx
  have ht := exteriorDepth_pos hne hxc
  have hfinite : volume (euclideanBall x (4 * t) ∩ E) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_euclideanBall_ne_top x (by positivity)) (measure_mono inter_subset_left)
  let : IsFiniteMeasure (volumeOn (euclideanBall x (4 * t) ∩ E)) := isFiniteMeasure_restrict.mpr hfinite
  have hint : IntegrableOn u (euclideanBall x (4 * t) ∩ E) :=
    (hu.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).integrable
      (ENNReal.one_le_ofReal.mpr hp)
  obtain ⟨_, ⟨L, hL⟩, hb, hone, _⟩ := cutoff_properties d
  exact exists_lipschitzOnWith_exteriorFill_near hne isClosed_closure.measurableSet.compl
    hxc hL hb hone cutoff_eq_zero hθ hdens hint

private theorem identify_gradient_on_ball {Bs : Set (Label d)} {p : ℝ} (hp : 1 ≤ p)
    (hwall : volume (frontier (obstacleSet Bs)) = 0)
    (u : W1pFunction (obstacleSet Bs)ᶜ (ENNReal.ofReal p))
    (hF : MemLp (extend Bs u) (ENNReal.ofReal p) volume)
    (hG : GradMemLpOn (univ : Set (Vec d)) (ENNReal.ofReal p) (piecewiseGradient Bs u u.grad))
    (hlip : ∀ x ∈ interior (obstacleSet Bs), ∃ δ : ℝ, ∃ L : ℝ≥0,
      0 < δ ∧ LipschitzOnWith L (extend Bs u) (ball x δ))
    {B : Set (Vec d)} (hB : IsOpen B)
    (w : W1pFunction B (ENNReal.ofReal p)) (hw : w.toFun = extend Bs u) :
    HasWeakGradientOn B (extend Bs u) (piecewiseGradient Bs u u.grad) := by
  let K := obstacleSet Bs
  let E := Kᶜ
  let S := B ∩ E
  let O := B ∩ interior K
  let F := extend Bs u
  let G := piecewiseGradient Bs u u.grad
  have hp₁ := ENNReal.one_le_ofReal.mpr hp
  have hS : IsOpen S := hB.inter isClosed_closure.isOpen_compl
  have hO : IsOpen O := hB.inter isOpen_interior
  have hFw (V : Set (Vec d)) : LocallyIntegrableOn F V volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hF.mono_measure Measure.restrict_le_self).locallyIntegrable hp₁)
  have hGm (V : Set (Vec d)) (i : Fin d) : MemLp (fun x => G x i) (ENNReal.ofReal p) (volumeOn V) :=
    (hG i).mono_measure (Measure.restrict_mono (subset_univ V) le_rfl)
  have hGo (i : Fin d) : EqOn (fun x => G x i) (fun x => classicalGradient F x i) O := by
    intro x hx
    change piecewiseGradient Bs u u.grad x i = _
    rw [piecewiseGradient, ite_eq_left hx.2]
  have hGs (i : Fin d) : EqOn (fun x => G x i) (fun x => u.grad x i) S := by
    intro x hx
    change piecewiseGradient Bs u u.grad x i = _
    rw [piecewiseGradient, ite_eq_right (fun hi => hx.2 (interior_subset hi))]
  have hOg (i : Fin d) : MemLp (fun x => classicalGradient F x i) (ENNReal.ofReal p) (volumeOn O) :=
    (hGm O i).ae_eq (ae_restrict_of_forall_mem hO.measurableSet (hGo i))
  have hwO := hasWeakGradientOn_of_locally_lipschitz hO (hFw O)
    (fun i => locallyIntegrableOn_of_locallyIntegrable_restrict ((hOg i).locallyIntegrable hp₁))
    (fun x hx => hlip x hx.2)
  intro i
  have hws : volumeOn S ≤ volumeOn B := Measure.restrict_mono inter_subset_left le_rfl
  have hus : volumeOn S ≤ volumeOn E := Measure.restrict_mono inter_subset_right le_rfl
  have hwo : volumeOn O ≤ volumeOn B := Measure.restrict_mono inter_subset_left le_rfl
  have heqS : (fun x => w.grad x i) =ᵐ[volumeOn S] (fun x => u.grad x i) := by
    refine HasWeakPartialDerivOn.ae_eq_of_eqOn_value hS
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((w.memLp.mono_measure hws).locallyIntegrable hp₁))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((u.memLp.mono_measure hus).locallyIntegrable hp₁))
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (((w.gradMemLp i).mono_measure hws).locallyIntegrable hp₁))
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (((u.gradMemLp i).mono_measure hus).locallyIntegrable hp₁))
      (fun x hx => congrFun hw x |>.trans (extend_eq Bs u hx.2))
      (w.hasWeakGradient.restrict hS inter_subset_left i) (u.hasWeakGradient.restrict hS inter_subset_right i)
  have heqO : (fun x => w.grad x i) =ᵐ[volumeOn O] (fun x => classicalGradient F x i) := by
    refine HasWeakPartialDerivOn.ae_eq_of_eqOn_value hO
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((w.memLp.mono_measure hwo).locallyIntegrable hp₁))
      (hFw O)
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (((w.gradMemLp i).mono_measure hwo).locallyIntegrable hp₁))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hOg i).locallyIntegrable hp₁))
      (fun x _ => congrFun hw x) (w.hasWeakGradient.restrict hO inter_subset_left i) (hwO i)
  have hGae : (fun x => w.grad x i) =ᵐ[volumeOn B] (fun x => G x i) := by
    have hGs' : (fun x => G x i) =ᵐ[volumeOn S] (fun x => u.grad x i) :=
      ae_restrict_of_forall_mem hS.measurableSet (hGs i)
    have hGo' : (fun x => G x i) =ᵐ[volumeOn O] (fun x => classicalGradient F x i) :=
      ae_restrict_of_forall_mem hO.measurableSet (hGo i)
    have hSae := (ae_restrict_iff' hS.measurableSet).mp (heqS.trans hGs'.symm)
    have hOae := (ae_restrict_iff' hO.measurableSet).mp (heqO.trans hGo'.symm)
    filter_upwards [ae_restrict_mem hB.measurableSet, ae_restrict_of_ae hSae,
      ae_restrict_of_ae hOae, ae_restrict_of_ae (compl_mem_ae_iff.mpr hwall)] with x hx hxs hxo hxf
    by_cases hxe : x ∈ E
    · exact hxs ⟨hx, hxe⟩
    · apply hxo
      refine ⟨hx, ?_⟩
      by_contra hxi
      exact hxf ⟨subset_closure (notMem_compl_iff.mp hxe), hxi⟩
  intro φ hφ hc hts
  have hi := w.hasWeakGradient i φ hφ hc hts
  rw [hw] at hi
  have heq := integral_congr_ae (hGae.mono fun x hx => congrArg (· * φ x) hx)
  change (∫ x, F x * fderiv ℝ φ x (basisVec i) ∂volumeOn B) =
    -∫ x, G x i * φ x ∂volumeOn B
  rw [← heq]
  exact hi

/-- The piecewise gradient is the global weak gradient of the kernel
extension for the exponents used in Section 8. -/
theorem extend_hasWeakGradient (hd : 3 ≤ d) {θ P p : ℝ}
    (hθ : 0 < θ) (hP : 0 ≤ P) (hp : 3 / 2 < p)
    {Bs : Set (Label d)} (hne : (obstacleSet Bs)ᶜ.Nonempty)
    (hwall : volume (frontier (obstacleSet Bs)) = 0)
    (hdens : ∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0,
      θ * (volume (euclideanBall z r)).toReal ≤ (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal)
    (hclear : ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ w : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
        (⨅ a : ℝ, eLpNorm (fun y => w y - a) (3 / 2)
          (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
            ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) w.grad)
    (u : W1pFunction (obstacleSet Bs)ᶜ (ENNReal.ofReal p)) :
    HasWeakGradientOn univ (extend Bs u) (piecewiseGradient Bs u u.grad) := by
  let E := (obstacleSet Bs)ᶜ
  let q := ENNReal.ofReal p
  let F := extend Bs u
  let G := piecewiseGradient Bs u u.grad
  have hp' : 1 < p := (by norm_num : (1 : ℝ) ≤ 3 / 2).trans_lt hp
  have hq₁ : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp'.le
  have hdens' : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal := fun z hz => hdens z (subset_closure hz)
  obtain ⟨_, _, hN⟩ := extend_piecewise_norms hd hθ hP hp hp
  have hN' := hN (Bs := Bs) (U := univ) (V := univ) isOpen_univ isOpen_univ (Subset.rfl)
    hne hwall hdens hclear (fun _ _ => subset_univ _)
  rw [univ_inter] at hN'
  obtain ⟨hFu, hGu, _, _⟩ := hN' u u.gradMemLp
  have hF : MemLp F q volume := by simpa only [volumeOn, Measure.restrict_univ] using hFu
  obtain ⟨M, hM, b, hb, hW⟩ := regularizedAverage_uniform_w1p hd hθ hP hp hne hdens' hclear u
  choose w hw hgrad hdom using fun n : ℕ => hW (unitConvexApproxScale n) (unitConvexApproxScale_pos n)
  have hlim := regularizedAverage_tendsto_ae hp'.le u.memLp hne hwall hθ hdens'
    unitConvexApproxScale_pos tendsto_unitConvexApproxScale_zero
  have hWlim : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (F x)) := by
    filter_upwards [hlim] with x hx
    have he : (fun n => w n x) = fun n => regularizedAverage E (unitConvexApproxScale n) u x :=
      funext fun n => congrFun (hw n) x
    rw [he]
    exact hx
  refine Ch4Infra.hasWeakGradientOn_of_local isOpen_univ
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hFu.locallyIntegrable hq₁))
    (fun i => locallyIntegrableOn_of_locallyIntegrable_restrict ((hGu i).locallyIntegrable hq₁)) ?_
  intro x _
  let B := euclideanBall x 1
  have hB : IsOpen B := isOpen_euclideanBall _ _
  obtain ⟨v, hv⟩ := exists_w1p_on_ball_of_dominated_limit hp' hF hb hM hgrad hdom hWlim x one_pos
  refine ⟨B, hB, ?_, subset_univ _, identify_gradient_on_ball hp'.le hwall u hF hGu
    (fun _ hx => extend_locally_lipschitz_on_interior hp'.le hθ hne hdens' u.memLp hx) hB v hv⟩
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).mpr (by
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact zero_lt_one)

end IsotropicDrift.Foundations.ExtensionCore

end
