/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Sweep-ball localization

The selected enlarged balls lie in active components (Section 8).
Every original ball meeting a component of their union is selected
and its enlargement lies in that same component (Section 8).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ}

private theorem isPreconnected_eBall {x : Vec d} {r : ℝ} (hr : 0 < r) :
    IsPreconnected (eBall x r) := by
  rw [GoodLambda.eBall_eq_roundBall x hr]
  exact (convex_euclideanBall x r).isPreconnected

private theorem center_mem_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    x ∈ eBall x r := by
  change vecEuclideanNorm (x - x) < r
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  exact hr

private theorem eBall_subset_eBall {x : Vec d} {r R : ℝ} (h : r ≤ R) :
    eBall x r ⊆ eBall x R :=
  fun _ hy => lt_of_lt_of_le hy h

private theorem muStage_pos (hd : 0 < d) : 0 < muStage d n := by
  unfold muStage
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- The original ball is contained in its sweep ball (Section 8). -/
theorem subset_sweepBall (hd : 0 < d) (β : Label d) (hb : 0 < β.radius) :
    eBall β.center β.radius ⊆ sweepBall n β := by
  unfold sweepBall
  split
  · apply eBall_subset_eBall
    exact le_mul_of_one_le_left hb.le (by norm_num)
  · apply eBall_subset_eBall
    exact le_mul_of_one_le_left hb.le (by linarith only [muStage_pos (n := n) hd])

private theorem isPreconnected_sweepBall (hd : 0 < d) (β : Label d) (hb : 0 < β.radius) :
    IsPreconnected (sweepBall n β) := by
  unfold sweepBall
  split
  · exact isPreconnected_eBall (by positivity)
  · have := muStage_pos (n := n) hd
    exact isPreconnected_eBall (by positivity)

/-- The sweep-ball containment from Section 7 puts the entire enlarged
ball into the active component containing its original ball (Section 8). -/
theorem sweepBall_subset_activeUnion (hd : 0 < d) {Us Vs : Set (Label d)}
    {x₀ : Vec d} {ρ : ℝ} {J : Vec d → Vec d} {VA : Set (Vec d)}
    (hVA : IsActiveUnion Us Vs x₀ ρ J VA) (β : Label d) (hb : 0 < β.radius)
    (hβA : eBall β.center β.radius ⊆ VA) (hβV : sweepBall n β ⊆ ballsSet Vs) :
    sweepBall n β ⊆ VA := by
  obtain ⟨F, hF, _, rfl⟩ := hVA
  have hc := center_mem_eBall β.center hb
  obtain ⟨A, hAF, hcA⟩ := mem_sUnion.mp (hβA hc)
  obtain ⟨a, _, rfl⟩ := hF A hAF
  have hcomp : sweepBall n β ⊆ connectedComponentIn (ballsSet Vs) β.center :=
    (isPreconnected_sweepBall hd β hb).subset_connectedComponentIn
      (subset_sweepBall hd β hb hc) hβV
  rw [← connectedComponentIn_eq hcA] at hcomp
  exact hcomp.trans (subset_sUnion_of_mem hAF)

/-- Each sweep component lies in one active component, as stated in Section 8. -/
theorem sweepComponent_subset_activeComponent (hd : 0 < d) {Us Vs : Set (Label d)}
    {x₀ : Vec d} {ρ : ℝ} {J : Vec d → Vec d} {VA : Set (Vec d)}
    (hVA : IsActiveUnion Us Vs x₀ ρ J VA)
    (hb : ∀ β ∈ Us, 0 < β.radius) (hBV : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    (x : Vec d) : connectedComponentIn (sweepSet n Us VA) x ⊆ connectedComponentIn VA x := by
  apply connectedComponentIn_mono
  intro y hy
  obtain ⟨β, h⟩ := mem_iUnion.mp hy
  obtain ⟨hβ, h⟩ := mem_iUnion.mp h
  obtain ⟨hβA, hyβ⟩ := mem_iUnion.mp h
  exact sweepBall_subset_activeUnion hd hVA β (hb β hβ) hβA (hBV β hβ) hyβ

/-- If an original ball meets a sweep component, that ball is swept and
its whole sweep ball lies in the same sweep component (Section 8). -/
theorem sweepBall_subset_sweepComponent_of_inter (hd : 0 < d) {Us Vs : Set (Label d)}
    {x₀ : Vec d} {ρ : ℝ} {J : Vec d → Vec d} {VA : Set (Vec d)}
    (hVA : IsActiveUnion Us Vs x₀ ρ J VA)
    (hb : ∀ β ∈ Us, 0 < β.radius) (hBV : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    (β : Label d) (hβ : β ∈ Us) {x : Vec d}
    (hy : (eBall β.center β.radius ∩ connectedComponentIn (sweepSet n Us VA) x).Nonempty) :
    eBall β.center β.radius ⊆ VA ∧ sweepBall n β ⊆ connectedComponentIn (sweepSet n Us VA) x := by
  obtain ⟨y, hyβ, hyW⟩ := hy
  have hyA : y ∈ VA := connectedComponentIn_subset VA x
    (sweepComponent_subset_activeComponent hd hVA hb hBV x hyW)
  have hβA : eBall β.center β.radius ⊆ VA := by
    obtain ⟨F, hF, _, rfl⟩ := hVA
    obtain ⟨A, hAF, hyC⟩ := mem_sUnion.mp hyA
    obtain ⟨a, _, rfl⟩ := hF A hAF
    have hcomp := (isPreconnected_eBall (hb β hβ)).subset_connectedComponentIn hyβ
      ((subset_sweepBall hd β (hb β hβ)).trans (hBV β hβ))
    rw [← connectedComponentIn_eq hyC] at hcomp
    exact hcomp.trans (subset_sUnion_of_mem hAF)
  refine ⟨hβA, ?_⟩
  rw [connectedComponentIn_eq hyW]
  apply (isPreconnected_sweepBall hd β (hb β hβ)).subset_connectedComponentIn
    (subset_sweepBall hd β (hb β hβ) hyβ)
  intro z hz
  exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ, mem_iUnion.mpr ⟨hβA, hz⟩⟩⟩

/-- The active union lies in the input domain (Section 8). -/
theorem activeUnion_subset_sweepBprime {Us Vs : Set (Label d)}
    {x₀ : Vec d} {ρ : ℝ} {dom : SweepDomain} {J : Vec d → Vec d} {VA : Set (Vec d)}
    (hset : SweepSetting Vs x₀ ρ dom J) (hVA : IsActiveUnion Us Vs x₀ ρ J VA) :
    VA ⊆ sweepBprime x₀ dom := by
  cases dom with
  | outward => exact subset_univ _
  | inward r =>
    obtain ⟨F, hF, _, rfl⟩ := hVA
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := hF A hA
    exact hset.2.2.2.2 y hy hxA

/-- Outside the sweep union but inside the observation ball, the current
is a.e. zero on the original removed set (Section 8). -/
theorem ae_zero_on_removed_off_sweep (hd : 0 < d) {Us Vs : Set (Label d)}
    (hc : Us.Countable) (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hb : ∀ β ∈ Us, 0 < β.radius)
    {x₀ : Vec d} {ρ : ℝ} {J : Vec d → Vec d} {VA : Set (Vec d)}
    (hVA : IsActiveUnion Us Vs x₀ ρ J VA) :
    ∀ᵐ x ∂volume, x ∈ eBall x₀ ρ → x ∈ ballsSet Us → x ∉ sweepSet n Us VA → J x = 0 := by
  have hβall : ∀ β ∈ Us, ∀ᵐ x ∂volume, x ∈ eBall x₀ ρ → x ∈ eBall β.center β.radius →
      x ∉ sweepSet n Us VA → J x = 0 := by
    intro β hβ
    let Bβ := eBall β.center β.radius
    have hβU : Bβ ⊆ ballsSet Us :=
      fun _ hz => mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ, hz⟩⟩
    by_cases hJ : 0 < volume {z | z ∈ Bβ ∧ J z ≠ 0}
    · refine Filter.Eventually.of_forall fun x hx hxβ hxW => ?_
      obtain ⟨F, _, hF, rfl⟩ := hVA
      have hxU := hβU hxβ
      have hxV := hUV hxU
      have hβcomp := (isPreconnected_eBall (hb β hβ)).subset_connectedComponentIn hxβ hβU
      have hact : IsActiveComponent Us Vs J x := ⟨x, hxU, connectedComponentIn_mono x hUV,
        hJ.trans_le (measure_mono fun _ hz => ⟨hβcomp hz.1, hz.2⟩)⟩
      have hxF := hF x ⟨hxV, subset_closure hx⟩ hact
      have hβA := (hβcomp.trans (connectedComponentIn_mono x hUV)).trans (subset_sUnion_of_mem hxF)
      exact (hxW (mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ, mem_iUnion.mpr
        ⟨hβA, subset_sweepBall hd β (hb β hβ) hxβ⟩⟩⟩)).elim
    · have hz : ∀ᵐ x ∂volume, x ∈ Bβ → J x = 0 := by
        rw [ae_iff]
        simpa only [not_imp] using (nonpos_iff_eq_zero.mp (le_of_not_gt hJ))
      exact hz.mono fun x hx _ hxβ _ => hx hxβ
  filter_upwards [(ae_ball_iff hc).mpr hβall] with x hx hxB hxU hxW
  obtain ⟨β, h⟩ := mem_iUnion.mp hxU
  obtain ⟨hβ, hxβ⟩ := mem_iUnion.mp h
  exact hx β hβ hxB hxβ hxW

/-- The sweep ball is contained in the doubled original ball (Section 8). -/
theorem sweepBall_subset_double (hd : 0 < d) (β : Label d) (hb : 0 < β.radius) :
    sweepBall n β ⊆ eBall β.center (2 * β.radius) := by
  unfold sweepBall
  split
  · exact eBall_subset_eBall (mul_le_mul_of_nonneg_right (by norm_num) hb.le)
  · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hm : muStage d n ≤ 1 := by
      unfold muStage
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hd']))
    exact eBall_subset_eBall (mul_le_mul_of_nonneg_right (by linarith only [hm]) hb.le)

end IsotropicDrift.Foundations.SweepCore
