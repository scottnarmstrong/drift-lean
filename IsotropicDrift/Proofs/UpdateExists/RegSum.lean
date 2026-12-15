/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.RegGrad
import IsotropicDrift.Proofs.UpdateBounds.HoleCount

/-!
# Locally finite sums over the selected holes are in `L^{2d}_loc`
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ} {Pm : Set (Vec d)} {st : State d}
  {ω : Realization d}

/-- A sum over the selected holes of functions in `L^{2d}` vanishing off `B̄_{1.65 r_D}(x_D)` is in
`L^{2d}` on compact sets. -/
theorem linb_selected_sum_locLp (hG : UpdResGeom p n st) {g : Hole d → Vec d → ℝ}
    (hg : ∀ D ∈ selectedHoles p n Pm st ω, MemLp (g D) (2 * d : ℕ) volume)
    (h0 : ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume,
      x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) → g D x = 0)
    {K : Set (Vec d)} (hK : IsCompact K) :
    MemLp (fun x => ∑ᶠ D ∈ selectedHoles p n Pm st ω, g D x) (2 * d : ℕ) (volume.restrict K) := by
  classical
  obtain ⟨s, hs, hfar⟩ := linb_finite_selected (Pm := Pm) (ω := ω) hG hK
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable hG).mono fun D hD => hD.1
  have hall := (ae_ball_iff hcount).mpr h0
  have hsum : MemLp (fun x => ∑ D ∈ s, g D x) (2 * d : ℕ) (volume.restrict K) :=
    memLp_finsetSum _ fun D hD => (hg D (hs hD)).mono_measure Measure.restrict_le_self
  refine hsum.ae_eq ?_
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hK.measurableSet] with x hx hxK
  rw [finsum_mem_eq_sum_of_subset (fun D => g D x) (t := s) (fun D hD => by
    by_contra hn
    exact hD.2 (hx D hD.1 (hfar x hxK D hD.1 hn))) hs]

/-- As `linb_selected_sum_locLp`, for the `k`-th component of a vector-valued sum. -/
theorem linb_selected_vecsum_locLp (hG : UpdResGeom p n st) {g : Hole d → Vec d → Vec d}
    (k : Fin d)
    (hg : ∀ D ∈ selectedHoles p n Pm st ω, MemLp (fun x => g D x k) (2 * d : ℕ) volume)
    (h0 : ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume,
      x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) → g D x = 0)
    {K : Set (Vec d)} (hK : IsCompact K) :
    MemLp (fun x => (∑ᶠ D ∈ selectedHoles p n Pm st ω, g D x) k) (2 * d : ℕ)
      (volume.restrict K) := by
  classical
  obtain ⟨s, hs, hfar⟩ := linb_finite_selected (Pm := Pm) (ω := ω) hG hK
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable hG).mono fun D hD => hD.1
  have hall := (ae_ball_iff hcount).mpr h0
  have hsum : MemLp (fun x => ∑ D ∈ s, g D x k) (2 * d : ℕ) (volume.restrict K) :=
    memLp_finsetSum _ fun D hD => (hg D (hs hD)).mono_measure Measure.restrict_le_self
  refine hsum.ae_eq ?_
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hK.measurableSet] with x hx hxK
  rw [finsum_mem_eq_sum_of_subset (fun D => g D x) (t := s) (fun D hD => by
    by_contra hn
    exact hD.2 (hx D hD.1 (hfar x hxK D hD.1 hn))) hs, Finset.sum_apply]

/-- As `linb_selected_sum_locLp`, for the `(i, j)`-entry of a matrix-valued sum. -/
theorem linb_selected_matsum_locLp (hG : UpdResGeom p n st) {g : Hole d → Vec d → Mat d}
    (i j : Fin d)
    (hg : ∀ D ∈ selectedHoles p n Pm st ω, MemLp (fun x => g D x i j) (2 * d : ℕ) volume)
    (h0 : ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume,
      x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) → g D x = 0)
    {K : Set (Vec d)} (hK : IsCompact K) :
    MemLp (fun x => (∑ᶠ D ∈ selectedHoles p n Pm st ω, g D x) i j) (2 * d : ℕ)
      (volume.restrict K) := by
  classical
  obtain ⟨s, hs, hfar⟩ := linb_finite_selected (Pm := Pm) (ω := ω) hG hK
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable hG).mono fun D hD => hD.1
  have hall := (ae_ball_iff hcount).mpr h0
  have hsum : MemLp (fun x => ∑ D ∈ s, g D x i j) (2 * d : ℕ) (volume.restrict K) :=
    memLp_finsetSum _ fun D hD => (hg D (hs hD)).mono_measure Measure.restrict_le_self
  refine hsum.ae_eq ?_
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hK.measurableSet] with x hx hxK
  rw [finsum_mem_eq_sum_of_subset (fun D => g D x) (t := s) (fun D hD => by
    by_contra hn
    exact hD.2 (hx D hD.1 (hfar x hxK D hD.1 hn))) hs, Matrix.sum_apply]

end IsotropicDrift.Construction

end
