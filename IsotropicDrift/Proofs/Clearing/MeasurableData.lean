/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import PDEFoundation.Sobolev.H1.Basic
public import IsotropicDrift.Foundations.Neumann.Energy
import IsotropicDrift.Proofs.Clearing.AnnulusRegularity
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import IsotropicDrift.Proofs.Clearing.BorelRepresentative
import IsotropicDrift.Proofs.Clearing.EnergyDensity
import IsotropicDrift.Proofs.Clearing.MeasurableNeumann
import IsotropicDrift.Proofs.Clearing.MeasurableSource
import IsotropicDrift.Proofs.Clearing.MovingSets
import Mathlib.Tactic.Positivity

/-! # Measurable representatives of the datum and the annular seed

The zero extension of the datum and the Neumann gradient on the source
annulus are jointly Borel in the balls, the annulus and the datum
(Section 8). -/

public section

open PDE Set MeasureTheory Filter IsotropicDrift.Foundations
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {X : Type*} [MeasurableSpace X]

/-- The datum, extended by zero from the source region, has a jointly
measurable representative. -/
theorem exists_clearing_measurable_datum (hd : 3 ≤ d)
    (Bs : X → Set (Label d)) (hBs : Measurable[inferInstance, ballsSigma] Bs)
    (x : X → Vec d) (hx : Measurable x) (R : X → ℝ) (hR : Measurable R)
    (hRp : ∀ a, 0 < R a) (g : X → Vec d → ℝ)
    (hg : ∀ E : BoundedBorel (univ : Set (Vec d)), Measurable fun a => ∫ y in E.val, g a y)
    (hgLp : ∀ a, MemLp (g a) (2 * d : ℕ)
      (volume.restrict (clearA (x a) (R a) \ obstacleSet (Bs a))))
    (hloc : ∀ a, LocallyFinite (fun β : Bs a => eBall β.val.center β.val.radius))
    (hpos : ∀ a β, β ∈ Bs a → 0 < β.radius) :
    (∀ a, MemLp ((clearA (x a) (R a) \ obstacleSet (Bs a)).indicator (g a)) 2 volume) ∧
    (∀ h : ∀ a, MemLp ((clearA (x a) (R a) \ obstacleSet (Bs a)).indicator (g a)) 2 volume,
      Measurable[inferInstance, borel (Lp ℝ 2 (volume : Measure (Vec d)))]
        (fun a => (h a).toLp ((clearA (x a) (R a) \ obstacleSet (Bs a)).indicator (g a)))) ∧
    ∃ Fr : X × Vec d → ℝ, Measurable Fr ∧ ∀ a, (fun y => Fr (a, y)) =ᵐ[volume]
      (clearA (x a) (R a) \ obstacleSet (Bs a)).indicator (g a) := by
  classical
  let A (a : X) := clearA (x a) (R a)
  let f (a : X) : Vec d → ℝ := (A a \ obstacleSet (Bs a)).indicator (g a)
  have hUo (a : X) : IsOpen (A a \ obstacleSet (Bs a)) :=
    (isOpen_eAnnulus _ _ _).sdiff isClosed_closure
  have hAfin (a : X) : volume (A a \ obstacleSet (Bs a)) < ∞ :=
    (measure_mono sdiff_subset).trans_lt
      (clearing_annulus_isBounded (x a) (hRp a)).measure_lt_top
  have hfin' (a : X) : IsFiniteMeasure (volume.restrict (A a \ obstacleSet (Bs a))) :=
    isFiniteMeasure_restrict.mpr (hAfin a).ne
  have htwo : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hfLp (a : X) : MemLp (f a) 2 volume :=
    (memLp_indicator_iff_restrict (hUo a).measurableSet).mpr ((hgLp a).mono_exponent htwo)
  have hgint (a : X) : IntegrableOn (g a) (A a \ obstacleSet (Bs a)) :=
    ((hgLp a).mono_exponent htwo).integrable one_le_two
  obtain ⟨hKm, hKw⟩ := clearing_moving_exterior_measurable Bs hBs hloc hpos
  have hwindow (Q : Set (Vec d)) (hQ : IsCompact Q) :
      MeasurableSet {a | Q ⊆ A a \ obstacleSet (Bs a)} := by
    have he : {a | Q ⊆ A a \ obstacleSet (Bs a)} =
        {a | Q ⊆ A a} ∩ {a | Q ⊆ (obstacleSet (Bs a))ᶜ} := by
      ext a
      exact subset_inter_iff
    rw [he]
    exact (measurableSet_compact_subset_eAnnulus hx (hR.const_mul _) (hR.const_mul _) hQ).inter
      (hKw Q hQ)
  have hfclass := measurable_clearing_source_of_open
    (fun a => A a \ obstacleSet (Bs a)) hUo hwindow g hg hgint hfLp
  obtain ⟨Fr, hFr, hFre⟩ := exists_clearing_borel_L2_representative volume hfclass
  exact ⟨hfLp, fun _ => hfclass, Fr, hFr, fun a => (hFre a).trans (hfLp a).coeFn_toLp⟩

/-- The zero-extended gradient of the annular Neumann solution has a jointly
measurable representative. -/
theorem exists_clearing_measurable_seed (hd : 0 < d)
    (x : X → Vec d) (hx : Measurable x) (R : X → ℝ) (hR : Measurable R)
    (hRp : ∀ a, 0 < R a) (f : X → Vec d → ℝ) (hfLp : ∀ a, MemLp (f a) 2 volume)
    (hfclass : Measurable[inferInstance, borel (Lp ℝ 2 (volume : Measure (Vec d)))]
      (fun a => (hfLp a).toLp (f a)))
    (u : ∀ a, H1Function (clearA (x a) (R a)))
    (hu : ∀ a, Neumann.IsWeakSolution (u a) (f a) 0) :
    ∃ J : X × Vec d → Vec d, Measurable J ∧
      ∀ a, (fun y => J (a, y)) =ᵐ[volume] (clearA (x a) (R a)).indicator (u a).grad := by
  classical
  have hd₀ := hd
  let A (a : X) := clearA (x a) (R a)
  change ∃ J : X × Vec d → Vec d, Measurable J ∧
    ∀ a, (fun y => J (a, y)) =ᵐ[volume] (A a).indicator (u a).grad
  have hAm : MeasurableSet {z : X × Vec d | z.2 ∈ A z.1} := by
    have hn : Measurable fun z : X × Vec d => vecEuclideanNorm (z.2 - x z.1) :=
      continuous_vecEuclideanNorm.measurable.comp
        (measurable_snd.sub (hx.comp measurable_fst))
    exact (measurableSet_lt ((hR.const_mul 1.10).comp measurable_fst) hn).inter
      (measurableSet_lt hn ((hR.const_mul 1.60).comp measurable_fst))
  have hAo (a : X) : IsOpen (A a) := isOpen_eAnnulus _ _ _
  have hgrad := measurable_clearing_neumann_gradient hd₀ A hAo
    (fun a => clearing_annulus_isBounded (x a) (hRp a))
    (fun a => clearing_annulus_inward (x a) (hRp a)) hAm
    (fun a => (hfLp a).toLp (f a)) hfclass f (fun a => (hfLp a).coeFn_toLp.symm) u hu
  let HV := Lp (HilbertVec d) 2 (volume : Measure (Vec d))
  let : MeasurableSpace (HilbertVec d) := borel _
  let : BorelSpace (HilbertVec d) := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨Rr, hRr, hRe⟩ := exists_clearing_borel_L2_representative volume hgrad
  refine ⟨fun z => WithLp.ofLp (Rr z),
    (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin d => ℝ)).measurable.comp hRr,
    fun a => ?_⟩
  filter_upwards [hRe a, indicatedEnergyGradient_ae (hAo a).measurableSet (u a)]
    with y hy hy'
  rw [hy, hy']
  by_cases hyA : y ∈ A a
  · rw [indicator_of_mem hyA, indicator_of_mem hyA]
    rfl
  · rw [indicator_of_notMem hyA, indicator_of_notMem hyA]
    rfl

end IsotropicDrift.Construction
