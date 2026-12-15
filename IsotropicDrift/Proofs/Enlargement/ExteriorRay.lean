/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Contacts
import IsotropicDrift.Foundations.GeomGram.Radial
import Mathlib.Topology.Order.Monotone

/-!
# A segment directed outward at every boundary contact stays outside the union
-/

public section

open Set PDE IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem first_time_outside_of_open {f : ℝ → Vec d} (hf : Continuous f)
    {U : Set (Vec d)} (hU : IsOpen U) (hstart : f 0 ∉ U)
    (h : {t ∈ Icc (0 : ℝ) 1 | f t ∈ U}.Nonempty) :
    f (sInf {t ∈ Icc (0 : ℝ) 1 | f t ∈ U}) ∉ U := by
  let A := {t ∈ Icc (0 : ℝ) 1 | f t ∈ U}
  let a := sInf A
  have ha₀ : 0 ≤ a := le_csInf h fun _ ht => ht.1.1
  obtain ⟨t, ht⟩ := h
  have hb : BddBelow A := ⟨0, fun _ hs => hs.1.1⟩
  have ha₁ : a ≤ 1 := (csInf_le hb ht).trans ht.1.2
  change f a ∉ U
  intro ha
  have hpos : 0 < a := by
    rcases ha₀.lt_or_eq with hp | hz
    · exact hp
    · exact (hstart (hz.symm ▸ ha)).elim
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hf) a ha
  let s := min (a / 2) (ε / 2)
  have hs : 0 < s := lt_min (by linarith only [hpos]) (by linarith only [hε])
  have hsa : s ≤ a / 2 := min_le_left _ _
  have hsε : s ≤ ε / 2 := min_le_right _ _
  have hne : a - s ∈ A := by
    refine ⟨⟨by linarith only [hsa, hpos], by linarith only [ha₁, hs]⟩, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hs]
    linarith only [hsε, hε]
  have hc := csInf_le hb hne
  linarith only [hc, hs]

theorem segment_outside_ballsUnion {U : Set (LBall d)} {q : Vec d × ℝ} {w v : Vec d}
    (hstart : w ∉ ballsUnion U)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, w + t • v ∈ eBall q.1 (10 * Real.sqrt d * q.2))
    (hfinite : (ballsMeeting (eBall q.1 (10 * Real.sqrt d * q.2)) U).Finite)
    (hdir : ∀ t ∈ Icc (0 : ℝ) 1, ∀ B ∈ contactBalls U q,
      w + t • v ∈ frontier B.ball → 0 ≤ vecDot v (unitNormal B.center (w + t • v))) :
    ∀ t ∈ Icc (0 : ℝ) 1, w + t • v ∉ ballsUnion U := by
  intro t ht htest
  let f : ℝ → Vec d := fun s => w + s • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hU : IsOpen (ballsUnion U) :=
    isOpen_iUnion fun B => isOpen_iUnion fun _ => enlargement_isOpen_eBall B.center B.radius
  let A := {s ∈ Icc (0 : ℝ) 1 | f s ∈ ballsUnion U}
  let a := sInf A
  have hA : A.Nonempty := ⟨t, ht, htest⟩
  have hb : BddBelow A := ⟨0, fun _ hs => hs.1.1⟩
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨le_csInf hA fun _ hs => hs.1.1,
    (csInf_le hb (show t ∈ A from ⟨ht, htest⟩)).trans ht.2⟩
  have hstart' : f 0 ∉ ballsUnion U := by simpa only [f, zero_smul, add_zero] using hstart
  have havoid : f a ∉ ballsUnion U := first_time_outside_of_open hf hU hstart' hA
  let I := ballsMeeting (eBall q.1 (10 * Real.sqrt d * q.2)) U
  let : Finite I := hfinite
  have hAeq : A = ⋃ B : I, {s ∈ Icc (0 : ℝ) 1 | f s ∈ B.val.ball} := by
    ext s
    constructor
    · intro hs
      obtain ⟨B, hB, hsB⟩ := mem_iUnion₂.mp hs.2
      exact mem_iUnion.mpr ⟨⟨B, hB, f s, hsB, hpath s hs.1⟩, hs.1, hsB⟩
    · intro hs
      obtain ⟨B, hsI⟩ := mem_iUnion.mp hs
      exact ⟨hsI.1, mem_iUnion₂_of_mem B.property.1 hsI.2⟩
  have haA : a ∈ closure A := csInf_mem_closure hA hb
  rw [hAeq, closure_iUnion_of_finite] at haA
  obtain ⟨B, haB⟩ := mem_iUnion.mp haA
  have hB : B.val ∈ U := B.property.1
  have hcl : f a ∈ closure B.val.ball := by
    have hsub : {s ∈ Icc (0 : ℝ) 1 | f s ∈ B.val.ball} ⊆ f ⁻¹' closure B.val.ball :=
      fun _ hs => subset_closure hs.2
    exact closure_minimal hsub (isClosed_closure.preimage hf) haB
  have hfB : f a ∈ frontier B.val.ball := by
    change f a ∈ frontier (eBall B.val.center B.val.radius)
    rw [(enlargement_isOpen_eBall B.val.center B.val.radius).frontier_eq]
    exact ⟨hcl, fun h => havoid (mem_iUnion₂_of_mem hB h)⟩
  have hfU : f a ∈ frontier (ballsUnion U) := by
    rw [hU.frontier_eq]
    exact ⟨closure_mono (subset_biUnion_of_mem (u := LBall.ball) hB) hcl, havoid⟩
  have hcontact : B.val ∈ contactBalls U q := ⟨hB, f a, ⟨hfB, hfU⟩, hpath a ha⟩
  have hpos := hdir a ha B.val hcontact hfB
  have hempty : {s ∈ Icc (0 : ℝ) 1 | f s ∈ B.val.ball} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hsa : a ≤ s := csInf_le hb ⟨hs.1, mem_iUnion₂_of_mem hB hs.2⟩
    have he : f a + (s - a) • v = f s := by
      unfold f
      rw [add_assoc, ← add_smul, show a + (s - a) = s by abel]
    have hh := zero_le_norm_add_sub_sub_vecDot B.val.center (f a) ((s - a) • v)
    change 0 ≤ vecEuclideanNorm (f a + (s - a) • v - B.val.center) -
      vecEuclideanNorm (f a - B.val.center) -
      vecDot ((s - a) • v) (unitNormal B.val.center (w + a • v)) at hh
    rw [he, norm_eq_radius_of_frontier hfB, vecDot_eq_dotProduct, smul_dotProduct,
      smul_eq_mul, ← vecDot_eq_dotProduct] at hh
    have hmul := mul_nonneg (sub_nonneg.mpr hsa) hpos
    have hlt : vecEuclideanNorm (f s - B.val.center) < B.val.radius := hs.2
    linarith only [hh, hmul, hlt]
  rw [hempty, closure_empty] at haB
  exact notMem_empty _ haB

end IsotropicDrift.Construction

end
