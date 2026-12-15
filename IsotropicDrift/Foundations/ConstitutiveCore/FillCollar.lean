/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.FillGeometry
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# A positive-volume collar in the whole components

The closed small filling balls lie strictly inside the union of the whole
components. Each bounded whole component thus has an open part outside the
plateaux, where the range comparison of p.fill(ii)(c) uses its datum
(Section 8, Section 11).
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H I : Set (Label d)} {C : Set (Vec d)}

/-- The narrower balls with labels inside a whole component have closure
in that component, for a finite set of labels (Section 8). -/
theorem closure_fillBalls_subset_of_lt (hH : IsAdmissibleHierarchy p.S N H)
    (hI : I.Finite) (hsub : I ⊆ labelsInside H 3.6 C) {r : ℝ} (hr : r < 3.6) :
    closure (fillBalls I r) ⊆ C := by
  change closure (⋃ β ∈ I, eBall β.center (r * (cRad d * β.radius))) ⊆ C
  rw [hI.closure_biUnion]
  apply iUnion₂_subset
  intro β hβ
  have hb := hsub hβ
  have hclosed : IsClosed (closedEBall β.center (r * (cRad d * β.radius))) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hc : closure (eBall β.center (r * (cRad d * β.radius))) ⊆
      closedEBall β.center (r * (cRad d * β.radius)) :=
    closure_minimal (fun _ hx => (show vecEuclideanNorm (_ - β.center) < _ from hx).le) hclosed
  exact hc.trans fun x hx => hb.2
    ((show vecEuclideanNorm (x - β.center) ≤ _ from hx).trans_lt
      (mul_lt_mul_of_pos_right hr (expanded_radius_pos hH hb.1)))

/-- Every nonempty bounded whole component has positive volume off the
plateaux (Section 8, Section 11). -/
theorem volume_sdiff_fillBalls_pos (hd : 0 < d) (hC : IsOpen C)
    (hCb : Bornology.IsBounded C) (hCn : C.Nonempty)
    {r : ℝ} (hsub : closure (fillBalls I r) ⊆ C) :
    0 < volume (C \ fillBalls I r) := by
  have hne : (C \ closure (fillBalls I r)).Nonempty := by
    by_contra hn
    have hc : C = closure (fillBalls I r) :=
      Subset.antisymm (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hn)) hsub
    have hu : C = univ := (show IsClopen C from ⟨hc.symm ▸ isClosed_closure, hC⟩).eq_univ hCn
    let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [hu] at hCb
    exact NormedSpace.unbounded_univ ℝ (Vec d) hCb
  exact ((hC.sdiff isClosed_closure).measure_pos volume hne).trans_le
    (measure_mono (sdiff_subset_sdiff_right subset_closure))

end IsotropicDrift.Foundations.ConstitutiveCore
