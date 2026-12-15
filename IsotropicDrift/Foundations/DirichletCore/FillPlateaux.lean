/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.Clopen
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The annulus available to the whole-component fill

The paper, Section 8 and
Section 15.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

/-- A nonempty finite union of the outer balls has positive volume outside
the fill plateaux. The closures of the plateaux lie in the outer union. -/
theorem volume_fillBalls_sdiff_plateaux_pos [Nonempty (Fin d)] {I : Set (Label d)} (hI : I.Finite)
    (hne : I.Nonempty) (hRadius : ∀ β ∈ I, 0 < cRad d * β.radius) :
    0 < volume (fillBalls I 3.6 \ fillBalls I 3.20) := by
  let A := fillBalls I 3.6
  let B := fillBalls I 3.20
  have hA : IsOpen A := isOpen_biUnion fun β _ => isOpen_eBall β.center _
  have hBsub : closure B ⊆ A := by
    change closure (⋃ β ∈ I, eBall β.center (3.20 * (cRad d * β.radius))) ⊆ A
    rw [hI.closure_biUnion]
    refine iUnion₂_subset fun β hβ x hx => mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    have hc : IsClosed {y | vecEuclideanNorm (y - β.center) ≤ 3.20 * (cRad d * β.radius)} :=
      isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
    have hs : closure (eBall β.center (3.20 * (cRad d * β.radius))) ⊆ _ :=
      closure_minimal (fun y hy => (show vecEuclideanNorm (y - β.center) < _ from hy).le) hc
    exact (show vecEuclideanNorm (x - β.center) ≤ _ from hs hx).trans_lt
      (mul_lt_mul_of_pos_right (by norm_num) (hRadius β hβ))
  have hAb : Bornology.IsBounded A := (Bornology.isBounded_biUnion hI).mpr fun β _ => by
    apply (Metric.isBounded_ball (x := β.center) (r := 3.6 * (cRad d * β.radius))).subset
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt hx
  have hAn : A.Nonempty := by
    obtain ⟨β, hβ⟩ := hne
    refine ⟨β.center, mem_iUnion₂.mpr ⟨β, hβ, ?_⟩⟩
    change vecEuclideanNorm (β.center - β.center) < _
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_pos (by norm_num) (hRadius β hβ)
  have hNotUniv : A ≠ univ := by
    intro he
    have hb : Bornology.IsBounded (univ : Set (Vec d)) := he ▸ hAb
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
    let i : Fin d := Classical.choice (inferInstance : Nonempty (Fin d))
    let x : Vec d := fun _ => M + 1
    have hh := (norm_le_pi_norm x i).trans (hM x (mem_univ _))
    exact (not_le_of_gt (lt_add_one M)) ((le_abs_self (M + 1)).trans hh)
  have hnonempty : (A \ closure B).Nonempty := by
    by_contra hn
    have hsub : A ⊆ closure B := fun x hx => by
      by_contra h
      exact hn ⟨x, hx, h⟩
    have he := hBsub.antisymm hsub
    have ho : IsClopen A := ⟨he ▸ isClosed_closure, hA⟩
    exact hNotUniv (ho.eq_univ hAn)
  have hpos := (hA.sdiff isClosed_closure).measure_pos volume hnonempty
  exact hpos.trans_le (measure_mono (sdiff_subset_sdiff_right subset_closure))

end IsotropicDrift.Foundations.DirichletCore
