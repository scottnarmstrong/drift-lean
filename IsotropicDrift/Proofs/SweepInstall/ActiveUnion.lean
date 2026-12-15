/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
import IsotropicDrift.Construction.Locality

/-!
# The canonical active union is an active union (Section 8)

In the inward case, when every component of `V` through a point of `closure B` lies in `B'`, the set
`activeUnion` (components with positive `∫ |J|^{2d}` over `U`) satisfies `IsActiveUnion`.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isOpen_ballsSet (Bs : Set (Label d)) : IsOpen (ballsSet Bs) := by
  unfold ballsSet
  refine isOpen_biUnion fun β _ => ?_
  have : eBall β.center β.radius = (fun y => vecEuclideanNorm (y - β.center)) ⁻¹' Iio β.radius :=
    rfl
  rw [this]
  exact isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

private theorem mem_closedBall_of_mem_closure {z y : Vec d} {r : ℝ}
    (h : y ∈ closure (eBall z r)) : vecEuclideanNorm (y - z) ≤ r := by
  have hc : IsClosed {y : Vec d | vecEuclideanNorm (y - z) ≤ r} :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  exact closure_minimal (fun y hy => (show vecEuclideanNorm (y - z) < r from hy).le) hc h

/-- The canonical active union is an active union. -/
theorem isActiveUnion_activeUnion_inward {Us Vs : Set (Label d)} {x₀ : Vec d} {ρ ρ' : ℝ}
    {J : Vec d → Vec d} (hρ : ρ < ρ')
    (hcomp : ∀ x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ),
      connectedComponentIn (ballsSet Vs) x ⊆ eBall x₀ ρ')
    (hJ : VecMemLp (2 * d : ℕ) (eBall x₀ ρ') J) :
    IsActiveUnion Us Vs x₀ ρ J (activeUnion Us Vs x₀ ρ (SweepDomain.inward ρ') J) := by
  classical
  set V := ballsSet (sweepRelevantBalls x₀ ρ (SweepDomain.inward ρ') Vs) with hV
  have hcl : closure (eBall x₀ ρ) ⊆ eBall x₀ ρ' := by
    intro y hy
    have := mem_closedBall_of_mem_closure hy
    change vecEuclideanNorm (y - x₀) < ρ'
    linarith only [this, hρ]
  have hVsub : V ⊆ ballsSet Vs := by
    unfold ballsSet at hV ⊢
    rw [hV]
    exact iUnion₂_mono' fun β hβ => ⟨β, hβ.1, subset_rfl⟩
  have hmemV : ∀ y ∈ ballsSet Vs, y ∈ eBall x₀ ρ' → y ∈ V := by
    intro y hy hy'
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨β, ⟨hβ, ⟨y, hyβ, hy'⟩⟩, hyβ⟩
  have hceq : ∀ x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ),
      connectedComponentIn V x = connectedComponentIn (ballsSet Vs) x := by
    intro x hx
    refine Subset.antisymm (connectedComponentIn_mono x hVsub) ?_
    have hC := hcomp x hx
    have hxC : x ∈ connectedComponentIn (ballsSet Vs) x := mem_connectedComponentIn hx.1
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC ?_
    intro y hy
    exact hmemV y (connectedComponentIn_subset _ _ hy) (hC hy)
  have hxV : ∀ x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ), x ∈ V :=
    fun x hx => hmemV x hx.1 (hcl hx.2)
  have hVopen : IsOpen V := isOpen_ballsSet _
  -- measurability of the integrand
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d))
      (volume.restrict (eBall x₀ ρ')) := by
    have hJm : AEMeasurable J (volume.restrict (eBall x₀ ρ')) :=
      aemeasurable_pi_iff.mpr fun i => (hJ i).aestronglyMeasurable.aemeasurable
    exact (ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_vecEuclideanNorm.measurable.comp_aemeasurable hJm)).pow_const _
  refine ⟨{C | ∃ x ∈ V ∩ closure (eBall x₀ ρ), 0 < ∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
      ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d) ∧ C = connectedComponentIn V x}, ?_, ?_, ?_⟩
  · rintro C ⟨x, hx, -, rfl⟩
    have hx' : x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ) := ⟨hVsub hx.1, hx.2⟩
    exact ⟨x, hx', hceq x hx'⟩
  · intro x hx hact
    refine ⟨x, ⟨hxV x hx, hx.2⟩, ?_, (hceq x hx).symm⟩
    obtain ⟨y, hy, hsub, hpos⟩ := hact
    have hS : MeasurableSet (ballsSet Us ∩ connectedComponentIn V x) :=
      ((isOpen_ballsSet Us).inter (hVopen.connectedComponentIn)).measurableSet
    have hSB : ballsSet Us ∩ connectedComponentIn V x ⊆ eBall x₀ ρ' := by
      rw [hceq x hx]
      exact fun z hz => hcomp x hx hz.2
    have hE : {z | z ∈ connectedComponentIn (ballsSet Us) y ∧ J z ≠ 0} ⊆
        ballsSet Us ∩ connectedComponentIn V x := by
      rintro z ⟨hz, -⟩
      refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
      rw [hceq x hx]
      exact hsub hz
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hmeas' : AEMeasurable (fun y => ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d))
        (volume.restrict (ballsSet Us ∩ connectedComponentIn V x)) :=
      hmeas.mono_measure (Measure.restrict_mono hSB le_rfl)
    have hae := (lintegral_eq_zero_iff' hmeas').mp hzero
    have hae' := (ae_restrict_iff' hS).mp hae
    have hnull : volume {z | z ∈ connectedComponentIn (ballsSet Us) y ∧ J z ≠ 0} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae'] with z hz hzE
      have h1 := hz (hE hzE)
      have hd : d ≠ 0 := by
        rintro rfl
        exact hzE.2 (Subsingleton.elim _ _)
      have h2 : ENNReal.ofReal (vecEuclideanNorm (J z)) = 0 :=
        (pow_eq_zero_iff (by omega : 2 * d ≠ 0)).mp h1
      have h3 : vecEuclideanNorm (J z) ≤ 0 := ENNReal.ofReal_eq_zero.mp h2
      exact hzE.2 (vecEuclideanNorm_eq_zero_iff.mp
        (le_antisymm h3 (vecEuclideanNorm_nonneg _)))
    exact hpos.ne' hnull
  · ext z
    constructor
    · intro hz
      obtain ⟨x, ⟨hx, hpos⟩, hzx⟩ := mem_iUnion₂.mp hz
      exact ⟨connectedComponentIn V x, ⟨x, hx, hpos, rfl⟩, hzx⟩
    · rintro ⟨C, ⟨x, hx, hpos, rfl⟩, hzx⟩
      exact mem_iUnion₂.mpr ⟨x, ⟨hx, hpos⟩, hzx⟩

end IsotropicDrift.Construction

end
