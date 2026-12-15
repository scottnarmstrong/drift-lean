/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.WeakDivergence
public import IsotropicDrift.Foundations.DeRham.RayKernel

/-!
# Representatives for the current

Taking a measurable representative of an almost everywhere measurable
current preserves both ambient equations and the pointwise ray values.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Choose a measurable representative inside the same closed support bound. -/
theorem exists_measurable_current_of_aemeasurable {d : ℕ} {J : Vec d → Vec d}
    (hJ : AEMeasurable J volume) {K : Set (Vec d)} (hK : IsClosed K)
    (hJs : tsupport J ⊆ K) :
    ∃ J' : Vec d → Vec d, Measurable J' ∧ tsupport J' ⊆ K ∧ J' =ᵐ[volume] J := by
  let J' := K.indicator (hJ.mk J)
  have hm : Measurable J' := hJ.measurable_mk.indicator hK.measurableSet
  have hs : tsupport J' ⊆ K := by
    apply closure_minimal _ hK
    intro x hx
    by_contra h
    exact hx (indicator_of_notMem h _)
  refine ⟨J', hm, hs, ?_⟩
  filter_upwards [hJ.ae_eq_mk] with x hx
  by_cases hxK : x ∈ K
  · exact (indicator_of_mem hxK _).trans hx.symm
  · exact (indicator_of_notMem hxK _).trans
      (image_eq_zero_of_notMem_tsupport (fun h => hxK (hJs h))).symm

/-- The ambient solenoidal condition depends only on the current's
almost everywhere equivalence class. -/
theorem is_solenoidal_congr_current {d : ℕ} {J V : Vec d → Vec d}
    (h : J =ᵐ[volume] V) (hJ : is_solenoidal J) : is_solenoidal V := by
  intro φ
  rw [← hJ φ]
  exact integral_congr_ae (h.mono fun _ hx => by simp only [hx])

/-- A weak column-divergence identity depends only on the current's
almost everywhere equivalence class. -/
theorem has_column_divergence_congr_current {d : ℕ} {H : Vec d → Mat d} {J V : Vec d → Vec d}
    (h : J =ᵐ[volume] V) (hJ : has_column_divergence H J) : has_column_divergence H V := by
  intro j φ
  rw [← hJ j φ]
  exact integral_congr_ae (h.mono fun _ hx => by simp only [hx])

/-- The ray kernel gives the same values everywhere when the current is
replaced by an almost everywhere equal representative. -/
theorem skewHomotopy_congr_current {d : ℕ} (θ : Vec d → ℝ) {J V : Vec d → Vec d}
    (h : J =ᵐ[volume] V) : skewHomotopy θ J = skewHomotopy θ V := by
  funext x
  apply Matrix.ext
  intro i j
  apply integral_congr_ae
  exact h.mono fun _ hz => by simp only [hz]

end IsotropicDrift.Foundations.DeRham
