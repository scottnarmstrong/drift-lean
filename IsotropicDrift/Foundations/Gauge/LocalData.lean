/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Local
import Mathlib.Topology.Separation.Regular

/-! # Local integrability for gauge fields

Compact neighborhoods allow local Sobolev and (L^p) data to be used
on the support of a test.
-/

@[expose] public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Set
open scoped ENNReal

/-- Membership in (L^p) on every compact subset of an open domain. -/
def MemLpLocOn {d : ℕ} {E : Type*} [NormedAddCommGroup E] (V : Set (Vec d))
    (p : ℝ≥0∞) (f : Vec d → E) : Prop :=
  ∀ K : Set (Vec d), IsCompact K → K ⊆ V → MemLp f p (volumeOn K)

theorem MemLpLocOn.locallyIntegrableOn {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpen V) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Vec d → ℝ}
    (hf : MemLpLocOn V p f) : LocallyIntegrableOn f V volume := by
  apply (locallyIntegrableOn_iff hV.isLocallyClosed).mpr
  intro K hKV hK
  let : IsFiniteMeasure (volumeOn K) :=
    ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hf K hK hKV).integrable hp

theorem W1pLoc.memLpLocOn {d : ℕ} {V : Set (Vec d)} (hV : IsOpen V)
    {p : ℝ≥0∞} {f : Vec d → ℝ} (hf : W1pLoc V p f) : MemLpLocOn V p f := by
  intro K hK hKV
  obtain ⟨U, hU, hKU, hUV, hUc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨w, hw⟩ := hf.exists_w1pFunction hU hUc hUV
  have hm : volumeOn K ≤ volumeOn U := Measure.restrict_mono_set _ hKU
  exact ((memLp_congr_ae hw).mp w.memLp).mono_measure hm

/-- Use the supplied value and weak gradient on a compactly contained open set. -/
theorem exists_w1pFunction_on_compact_subdomain {d : ℕ} {V U : Set (Vec d)}
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V)
    {p : ℝ≥0∞} {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : W1pLoc V p f) (hweak : HasWeakGradientOn V f Df)
    (hD : ∀ i, MemLpLocOn V p (fun x => Df x i)) :
    ∃ w : W1pFunction U p, w.toFun = f ∧ w.grad = Df := by
  obtain ⟨w, hw⟩ := hf.exists_w1pFunction hU hUc hUV
  have hm : volumeOn U ≤ volumeOn (closure U) := Measure.restrict_mono_set _ subset_closure
  exact ⟨⟨f, Df, (memLp_congr_ae hw).mp w.memLp,
    fun i => (hD i _ hUc hUV).mono_measure hm,
    hweak.restrict hU (subset_closure.trans hUV)⟩, rfl, rfl⟩

end IsotropicDrift.Foundations
