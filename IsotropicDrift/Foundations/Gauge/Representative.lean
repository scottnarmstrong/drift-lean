/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Local
import IsotropicDrift.Foundations.Scaling.MorreyBall
import IsotropicDrift.Foundations.Scaling.HolderNorm

/-! # Continuous representatives of local gauge data

Morrey's inequality on compactly contained balls gives continuous local
representatives. Their agreement almost everywhere implies agreement on
intersections, so they give a single continuous representative on the open set.
-/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Filter Set
open scoped ENNReal

private theorem exists_gauge_ball {d : ℕ} {V : Set (Vec d)} (hV : IsOpen V)
    (x : V) : ∃ r : ℝ, 0 < r ∧ euclideanClosedBall (x : Vec d) r ⊆ V := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV x x.property
  exact ⟨r / 2, half_pos hr, (euclideanClosedBall_subset_supClosedBall (half_pos hr).le).trans
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub)⟩

private theorem exists_continuousOn_euclideanBall {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : (d : ℝ) < p) {V : Set (Vec d)} {u : Vec d → ℝ}
    (hu : W1pLoc V (ENNReal.ofReal p) u) {x : Vec d} {r : ℝ}
    (hr : 0 < r) (hsub : euclideanClosedBall x r ⊆ V) :
    ∃ f : Vec d → ℝ, ContinuousOn f (euclideanBall x r) ∧
      f =ᵐ[volumeOn (euclideanBall x r)] u := by
  obtain ⟨w, hw⟩ := hu.exists_euclideanBall hr hsub
  obtain ⟨C, hC, hMorrey⟩ := Scaling.exists_holder_on_ball_of_w1p hd hp
  obtain ⟨f, hf, hHolder⟩ := hMorrey x r hr w
  have hpos : 0 < p := (by positivity : 0 ≤ (d : ℝ)).trans_lt hp
  exact ⟨f, hHolder.continuousOn (sub_pos.mpr ((div_lt_one hpos).mpr hp))
    (mul_nonneg hC.le ENNReal.toReal_nonneg), hf.trans hw⟩

private theorem glue_continuous_representatives {d : ℕ} {V : Set (Vec d)}
    {u : Vec d → ℝ} {B : V → Set (Vec d)} {f : V → Vec d → ℝ}
    (ho : ∀ x, IsOpen (B x)) (hi : ∀ x, x.val ∈ B x) (hsub : ∀ x, B x ⊆ V)
    (hc : ∀ x, ContinuousOn (f x) (B x))
    (hae : ∀ x, f x =ᵐ[volumeOn (B x)] u) :
    ∃ v : Vec d → ℝ, v =ᵐ[volumeOn V] u ∧ ContinuousOn v V := by
  obtain ⟨v, hve, hv⟩ :=
    Scaling.exists_ae_eq_of_continuous_representatives (U := V) (V := B) (f := f)
      ho hi hsub hc hae
  refine ⟨v, hve, fun x hx => ?_⟩
  let i : V := ⟨x, hx⟩
  have hcont : ContinuousOn v (B i) := (hc i).congr (hv i)
  exact ((hcont x (hi i)).continuousAt ((ho i).mem_nhds (hi i))).continuousWithinAt

/-- Local supercritical Sobolev functions have a continuous representative. -/
theorem exists_continuousOn_of_w1pLoc {d : ℕ} (hd : 2 ≤ d) {V : Set (Vec d)}
    (hV : IsOpen V) {p : ℝ} (hp : (d : ℝ) < p) {u : Vec d → ℝ}
    (hu : W1pLoc V (ENNReal.ofReal p) u) :
    ∃ v : Vec d → ℝ, v =ᵐ[volumeOn V] u ∧ ContinuousOn v V := by
  classical
  choose r hr hsub using fun x : V => exists_gauge_ball hV x
  let B (x : V) := euclideanBall (x : Vec d) (r x)
  have hB (x : V) : B x ⊆ V :=
    (euclideanBall_subset_euclideanClosedBall _ _).trans (hsub x)
  have hcenter (x : V) : (x : Vec d) ∈ B x := by
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (hr x)).mpr
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr x
  have hlocal (x : V) : ∃ f : Vec d → ℝ, ContinuousOn f (B x) ∧
      f =ᵐ[volumeOn (B x)] u :=
    exists_continuousOn_euclideanBall hd hp hu (hr x) (hsub x)
  choose f hfc hfae using hlocal
  exact glue_continuous_representatives (B := B) (f := f) (fun x => isOpen_euclideanBall (x : Vec d) (r x))
    hcenter hB hfc hfae

end IsotropicDrift.Foundations
