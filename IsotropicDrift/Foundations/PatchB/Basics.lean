/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughGradient.Embedding

/-!
# Elementary facts on the data `(F, 0, 0, 0)` of `l.patch`

Admissibility of `(F, 0, 0)` as data of Section 11, and the `L^q` and `L²` bookkeeping for the flux
`1_D F`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE

variable {d : ℕ}

/-- `(F, 0, 0)` is admissible data of `l.patch`(a). -/
theorem patchData_zero (D : Hole d) (c : Vec d → Mat d) {F : Vec d → Vec d}
    (hF : VecMemLp (2 * d : ℕ) D.carrier F) :
    PatchData D c F (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  have hz : VecMemLp (2 * d : ℕ) Set.univ (fun _ : Vec d => (0 : Vec d)) := fun i => MemLp.zero
  refine ⟨hF, MemLp.zero, ?_, hz, hz, ⟨∅, isCompact_empty, empty_subset _, ?_⟩, ?_⟩
  · exact HasWeakGradientOn.zero
  · exact Eventually.of_forall fun x _ => ⟨rfl, rfl, rfl⟩
  · have h0 : (fun x : Vec d => matTVec (c x) ((fun _ => (0 : Vec d)) x) + (fun _ => (0 : Vec d)) x)
        = fun _ => 0 := by
      funext x i
      simp [matTVec, matVecMul]
    rw [h0]
    refine ⟨locallyIntegrableOn_const 0, fun φ _ _ _ => ?_⟩
    simp [vecDot]

theorem vecMemLp_congr {q : ℝ≥0∞} {S : Set (Vec d)} {F F' : Vec d → Vec d}
    (h : VecMemLp q S F) (he : F =ᵐ[volume.restrict S] F') : VecMemLp q S F' :=
  fun i => (h i).ae_eq (he.mono fun x hx => by rw [hx])

theorem vecLpNorm_congr {q : ℝ≥0∞} {S : Set (Vec d)} {F F' : Vec d → Vec d}
    (he : F =ᵐ[volume.restrict S] F') : vecLpNorm q S F = vecLpNorm q S F' :=
  eLpNorm_congr_ae (he.mono fun x hx => by simp only [hx])

/-- Fields equal a.e. on `D` have fluxes `1_D F` equal a.e. on every set. -/
theorem vecIndicator_ae_congr {D : Set (Vec d)} (hD : MeasurableSet D) {F F' : Vec d → Vec d}
    (hF : F =ᵐ[volume.restrict D] F') (B : Set (Vec d)) :
    ∀ᵐ x ∂volume.restrict B, vecIndicator D F x = vecIndicator D F' x := by
  apply ae_restrict_of_ae
  filter_upwards [(ae_restrict_iff' hD).mp hF] with x hx
  by_cases hxD : x ∈ D
  · simp [vecIndicator, hxD, hx hxD]
  · simp [vecIndicator, hxD]

/-- The flux `1_D F` of an `L^{2d}(D)` field is in `L²` of a set of finite measure. -/
theorem memVectorL2On_vecIndicator {B D : Set (Vec d)} (hd : 1 ≤ d) (hD : MeasurableSet D)
    (hB : volume B ≠ ⊤) {F : Vec d → Vec d} (hF : VecMemLp (2 * d : ℕ) D F) :
    MemVectorL2On B (vecIndicator D F) := by
  classical
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB.lt_top⟩
  intro i
  have hI : MemLp (D.indicator (fun x => F x i)) (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict hD).mpr (hF i)
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  apply ((hI.mono_measure Measure.restrict_le_self).mono_exponent hq).ae_eq
  exact ae_of_all _ fun x => by
    change D.indicator (fun y => F y i) x = vecIndicator D F x i
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
    · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]

end IsotropicDrift.Foundations.PatchB

end
