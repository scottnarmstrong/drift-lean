/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.BallUnion
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Measure.RestrictedVolume
import IsotropicDrift.Proofs.UnitB.HarnackGeom
import Mathlib.Analysis.Convex.Measure

/-!
# The closure of a locally finite union of balls

If a locally finite family of balls meeting the open set `V` has bounded radii, then
`V ∩ closure (ballUnion θ H)` differs from `V ∩ ballUnion θ H` by finitely many spheres, which are
Lebesgue null.  Hence a property holding a.e. on `V ∩ ballUnion θ H` holds a.e. on
`V ∩ closure (ballUnion θ H)`.
-/

public section

open MeasureTheory PDE Set Filter Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem harnack_isOpen_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) : IsOpen (eBall x r) := by
  rw [← harnack_euclideanBall_eq_eBall hr]
  exact isOpen_euclideanBall x r

theorem harnack_isBounded_eBall (x : Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) := by
  refine (Metric.isBounded_ball (x := x) (r := r)).subset fun w hw => ?_
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm _).trans_lt hw

/-- Euclidean spheres are Lebesgue null. -/
theorem harnack_volume_vecNorm_sphere (c : Vec d) {r : ℝ} (hr : 0 < r) :
    volume {w : Vec d | vecEuclideanNorm (w - c) = r} = 0 := by
  have hconv : Convex ℝ (eBall c r) := by
    rw [← harnack_euclideanBall_eq_eBall hr]; exact convex_euclideanBall c r
  refine measure_mono_null ?_ (hconv.addHaar_frontier volume)
  intro w hw
  have hw' : vecEuclideanNorm (w - c) = r := hw
  rw [frontier, (harnack_isOpen_eBall c hr).interior_eq]
  refine ⟨?_, fun h => ?_⟩
  · have hlim : Tendsto (fun t : ℝ => c + t • (w - c)) (𝓝[<] 1) (𝓝 w) := by
      have : Continuous (fun t : ℝ => c + t • (w - c)) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    change vecEuclideanNorm (c + t • (w - c) - c) < r
    rw [add_sub_cancel_left, vecEuclideanNorm_smul, hw', abs_of_pos ht.1]
    nlinarith [ht.2]
  · have : vecEuclideanNorm (w - c) < r := h
    linarith

theorem harnack_ae_closure_ballUnion {n : ℕ} {old : Set (Label d)} (hold : IsHierarchy n old)
    {x : Vec d} {r ρ : ℝ} (hr : 0 < r)
    (hrad : ∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ eBall x r).Nonempty →
      β.radius ≤ ρ)
    {P : Vec d → Prop}
    (hP : ∀ᵐ w ∂volume.restrict (eBall x r ∩ ballUnion 2.10 old), P w) :
    ∀ᵐ w ∂volume.restrict (eBall x r ∩ closure (ballUnion 2.10 old)), P w := by
  set Bm : Set (Label d) :=
    {β ∈ old | (eBall β.center (2.10 * β.radius) ∩ eBall x r).Nonempty} with hBm
  have hfin : Bm.Finite := by
    refine (hold.2 _ (harnack_isBounded_eBall x (2.10 * ρ + r))).subset ?_
    rintro β ⟨hβ, y, hy1, hy2⟩
    refine ⟨hβ, ?_⟩
    have h1 := hrad β hβ ⟨y, hy1, hy2⟩
    have h2 : vecEuclideanNorm (y - β.center) < 2.10 * β.radius := hy1
    have h3 : vecEuclideanNorm (y - x) < r := hy2
    have h4 := vecEuclideanNorm_add_le (y - x) (β.center - y)
    have h5 : vecEuclideanNorm (β.center - y) = vecEuclideanNorm (y - β.center) :=
      vecEuclideanNorm_sub_comm _ _
    show vecEuclideanNorm (β.center - x) < 2.10 * ρ + r
    have : (y - x) + (β.center - y) = β.center - x := by abel
    rw [this] at h4
    linarith
  set N : Set (Vec d) := ⋃ β ∈ Bm,
    {w : Vec d | vecEuclideanNorm (w - β.center) = 2.10 * β.radius} with hN
  have hNnull : volume N = 0 := by
    refine (measure_biUnion_null_iff hfin.countable).2 fun β hβ => ?_
    exact harnack_volume_vecNorm_sphere _ (mul_pos (by norm_num) (hold.1 β hβ.1).1)
  have hsub : eBall x r ∩ closure (ballUnion 2.10 old) ⊆
      (eBall x r ∩ ballUnion 2.10 old) ∪ N := by
    rintro w ⟨hwV, hwc⟩
    have hwm : w ∈ closure (⋃ β ∈ Bm, eBall β.center (2.10 * β.radius)) := by
      rw [mem_closure_iff_nhds]
      intro t ht
      obtain ⟨u, hu1, hu2⟩ := mem_closure_iff_nhds.mp hwc _
        (inter_mem ht ((harnack_isOpen_eBall x hr).mem_nhds hwV))
      obtain ⟨u, ⟨hut, huV⟩, huU⟩ := mem_closure_iff_nhds.mp hwc _
        (inter_mem ht ((harnack_isOpen_eBall x hr).mem_nhds hwV))
      obtain ⟨β, hβ, hu⟩ := mem_iUnion₂.mp huU
      exact ⟨u, hut, mem_iUnion₂.mpr ⟨β, ⟨hβ, u, hu, huV⟩, hu⟩⟩
    rw [hfin.closure_biUnion] at hwm
    obtain ⟨β, hβ, hwβ⟩ := mem_iUnion₂.mp hwm
    have hcl : closure (eBall β.center (2.10 * β.radius)) ⊆
        {v : Vec d | vecEuclideanNorm (v - β.center) ≤ 2.10 * β.radius} :=
      closure_minimal (fun v (hv : vecEuclideanNorm (v - β.center) < 2.10 * β.radius) => hv.le)
        (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const)
    rcases lt_or_eq_of_le (show vecEuclideanNorm (w - β.center) ≤ 2.10 * β.radius from hcl hwβ) with hlt | heq
    · exact Or.inl ⟨hwV, mem_iUnion₂.mpr ⟨β, hβ.1, hlt⟩⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨β, hβ, heq⟩)
  have h1 : ∀ᵐ w ∂volume.restrict ((eBall x r ∩ ballUnion 2.10 old) ∪ N), P w :=
    (ae_restrict_union_iff _ _ _).2 ⟨hP, by rw [Measure.restrict_eq_zero.2 hNnull]; simp⟩
  exact ae_mono (Measure.restrict_mono_set volume hsub) h1

end IsotropicDrift.Construction

end
