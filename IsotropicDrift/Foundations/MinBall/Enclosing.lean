/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import PDEFoundation.Ambient.HilbertVec
import Mathlib.Topology.Order.Compact

/-!
# Minimum enclosing balls

A bounded nonempty set has a unique minimum enclosing Euclidean ball.
The radius is at most the diameter, the estimate used for raw clusters
in Section 13.
-/

public section

namespace IsotropicDrift.MinBall

open Set Metric Bornology PDE

private theorem exists_min {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hne : S.Nonempty) {c₀ : E} {R : ℝ}
    (hcover : S ⊆ closedBall c₀ R) :
    ∃ p : E × ℝ, S ⊆ closedBall p.1 p.2 ∧
      ∀ q : E × ℝ, S ⊆ closedBall q.1 q.2 → p.2 ≤ q.2 := by
  obtain ⟨a, ha⟩ := hne
  let K : Set (E × ℝ) :=
    (closedBall a R ×ˢ Icc 0 R) ∩ ⋂ x : S, {p | dist (x : E) p.1 ≤ p.2}
  have hclosed : IsClosed (⋂ x : S, {p : E × ℝ | dist (x : E) p.1 ≤ p.2}) :=
    isClosed_iInter fun _ => isClosed_le (continuous_const.dist continuous_fst) continuous_snd
  have hcompact : IsCompact K :=
    ((isCompact_closedBall a R).prod isCompact_Icc).inter_right hclosed
  have hR := dist_nonneg.trans (hcover ha : dist a c₀ ≤ R)
  have hc₀ : (c₀, R) ∈ K :=
    ⟨⟨by simpa only [mem_closedBall, dist_comm] using hcover ha, hR, le_rfl⟩,
      mem_iInter.mpr fun x => hcover x.property⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn ⟨_, hc₀⟩ continuous_snd.continuousOn
  refine ⟨p, fun x hx => mem_iInter.mp hp.2 ⟨x, hx⟩, ?_⟩
  intro q hq
  by_cases hqR : q.2 ≤ R
  · apply hmin
    have haq : dist a q.1 ≤ q.2 := hq ha
    exact ⟨⟨by rw [mem_closedBall, dist_comm]; exact haq.trans hqR,
      dist_nonneg.trans haq, hqR⟩, mem_iInter.mpr fun x => hq x.property⟩
  · exact hp.1.2.2.trans (le_of_not_ge hqR)

private theorem midpoint_dist_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x p q : E) :
    dist x ((1 / 2 : ℝ) • (p + q)) ^ 2 =
      (dist x p ^ 2 + dist x q ^ 2) / 2 - dist p q ^ 2 / 4 := by
  have ha : (x - p) + (x - q) = (2 : ℝ) • (x - (1 / 2 : ℝ) • (p + q)) := by
    rw [smul_sub, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, two_smul]
    abel
  have hb : (x - p) - (x - q) = -(p - q) := by abel
  have h := parallelogram_law_with_norm ℝ (x - p) (x - q)
  rw [ha, hb, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at h
  simp only [dist_eq_norm]
  linarith only [h]

private theorem min_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hne : S.Nonempty) {p q : E × ℝ}
    (hp : S ⊆ closedBall p.1 p.2) (hq : S ⊆ closedBall q.1 q.2)
    (hmin : ∀ z : E × ℝ, S ⊆ closedBall z.1 z.2 → p.2 ≤ z.2)
    (heq : q.2 = p.2) : q = p := by
  obtain ⟨a, ha⟩ := hne
  have hr := dist_nonneg.trans (hp ha : dist a p.1 ≤ p.2)
  let c := (1 / 2 : ℝ) • (p.1 + q.1)
  let B := p.2 ^ 2 - dist p.1 q.1 ^ 2 / 4
  have hB (x : E) (hx : x ∈ S) : dist x c ^ 2 ≤ B := by
    have h₁ : dist x p.1 ≤ p.2 := hp hx
    have h₂ : dist x q.1 ≤ p.2 := heq ▸ (hq hx : dist x q.1 ≤ q.2)
    rw [midpoint_dist_sq]
    have h₁sq := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₂sq := pow_le_pow_left₀ dist_nonneg h₂ 2
    exact sub_le_sub_right (by linarith only [h₁sq, h₂sq]) _
  have hB₀ : 0 ≤ B := (sq_nonneg _).trans (hB a ha)
  have hle : p.2 ≤ Real.sqrt B := hmin (c, Real.sqrt B) fun x hx =>
    mem_closedBall.mpr <| Real.le_sqrt_of_sq_le (hB x hx)
  have hsq := pow_le_pow_left₀ hr hle 2
  rw [Real.sq_sqrt hB₀] at hsq
  have hzero : dist p.1 q.1 ^ 2 ≤ 0 := by
    dsimp [B] at hsq
    linarith only [hsq]
  have hc : dist p.1 q.1 = 0 :=
    mul_self_eq_zero.mp (by simpa only [pow_two] using le_antisymm hzero (sq_nonneg _))
  exact Prod.ext (dist_eq_zero.mp hc).symm heq

private theorem dist_hilbert {d : ℕ} (x y : Vec d) :
    dist x.toHilbertVec y.toHilbertVec = vecEuclideanNorm (x - y) := by
  rw [dist_eq_norm, HilbertVec.norm_eq_vecEuclideanNorm]
  rfl

private theorem hilbert_cover {d : ℕ} {S : Set (Vec d)} (hb : IsBounded S) :
    ∃ R : ℝ, Vec.toHilbertVec '' S ⊆ closedBall ((0 : Vec d).toHilbertVec) R := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : Vec d)).mp hb
  refine ⟨Real.sqrt d * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall, dist_hilbert]
  have h := mem_closedBall.mp (hR hx)
  rw [dist_eq_norm] at h
  exact (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

private theorem cover_iff {d : ℕ} {S : Set (Vec d)} (c : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    S ⊆ euclideanClosedBall c r ↔ Vec.toHilbertVec '' S ⊆ closedBall c.toHilbertVec r := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_hilbert]
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).mp (h hx)
  · intro h x hx
    apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).mpr
    rw [← dist_hilbert]
    exact h (mem_image_of_mem _ hx)

private theorem hilbert_min {d : ℕ} {S : Set (HilbertVec d)} (hne : S.Nonempty)
    {c : HilbertVec d} {R : ℝ} (hc : S ⊆ closedBall c R) :
    ∃! p : HilbertVec d × ℝ, S ⊆ closedBall p.1 p.2 ∧
      ∀ q : HilbertVec d × ℝ, S ⊆ closedBall q.1 q.2 → p.2 ≤ q.2 := by
  obtain ⟨p, hp, hmin⟩ := exists_min hne hc
  exact ⟨p, ⟨hp, hmin⟩, fun q ⟨hq, hqmin⟩ =>
    min_unique hne hp hq hmin ((hqmin p hp).antisymm (hmin q hq))⟩

/-- Existence and uniqueness on native vectors with the Euclidean norm.
The result also applies to raw clusters, which need only be bounded. -/
theorem exists_unique_minEnclosingBall {d : ℕ} {S : Set (Vec d)}
    (hb : IsBounded S) (hne : S.Nonempty) :
    ∃! p : Vec d × ℝ, 0 ≤ p.2 ∧ S ⊆ euclideanClosedBall p.1 p.2 ∧
      ∀ q : Vec d × ℝ, 0 ≤ q.2 → S ⊆ euclideanClosedBall q.1 q.2 → p.2 ≤ q.2 := by
  obtain ⟨_, hcover⟩ := hilbert_cover hb
  have hT : (Vec.toHilbertVec '' S).Nonempty := hne.image _
  obtain ⟨p, ⟨hp, hmin⟩, huniq⟩ := hilbert_min hT hcover
  have hp₀ : 0 ≤ p.2 := by
    obtain ⟨x, hx⟩ := hT
    exact dist_nonneg.trans (mem_closedBall.mp (hp hx))
  let w : Vec d × ℝ := (p.1.toVec, p.2)
  have hw : S ⊆ euclideanClosedBall w.1 w.2 := by
    apply (cover_iff w.1 hp₀).mpr
    change Vec.toHilbertVec '' S ⊆ closedBall p.1.toVec.toHilbertVec p.2
    rw [Vec.toHilbertVec_toVec]
    exact hp
  refine ⟨w, ⟨hp₀, hw, fun q hq hS => hmin (q.1.toHilbertVec, q.2)
    ((cover_iff q.1 hq).mp hS)⟩, ?_⟩
  intro q ⟨hq, hS, hqmin⟩
  have hqT := (cover_iff q.1 hq).mp hS
  have heq : q.2 = p.2 := (hqmin w hp₀ hw).antisymm (hmin (q.1.toHilbertVec, q.2) hqT)
  have h : (q.1.toHilbertVec, q.2) = p :=
    huniq _ ⟨hqT, fun z hz => heq.le.trans (hmin z hz)⟩
  exact Prod.ext (congrArg (fun z : HilbertVec d × ℝ => z.1.toVec) h) heq

/-- The diameter computed using the Euclidean norm on native vectors. -/
@[expose] noncomputable def euclideanDiameter {d : ℕ} (S : Set (Vec d)) : ℝ :=
  sSup {t | ∃ x ∈ S, ∃ y ∈ S, t = vecEuclideanNorm (x - y)}

/-- Any uniform bound on pairwise Euclidean distances also bounds the radius
of the minimum enclosing ball. -/
theorem minRadius_le_of_forall_dist_le {d : ℕ} {S : Set (Vec d)} (hne : S.Nonempty)
    {r D : ℝ}
    (hmin : ∀ c : Vec d, 0 ≤ D → S ⊆ euclideanClosedBall c D → r ≤ D)
    (hD : ∀ x ∈ S, ∀ y ∈ S, vecEuclideanNorm (x - y) ≤ D) : r ≤ D := by
  obtain ⟨y, hy⟩ := hne
  have hD₀ := (Real.sqrt_nonneg _).trans (hD y hy y hy)
  exact hmin y hD₀ fun x hx =>
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hD₀).mpr (hD x hx y hy)

/-- Existence of the unique minimum enclosing ball with the diameter bound. -/
theorem exists_unique_minEnclosingBall_le_diameter {d : ℕ} {S : Set (Vec d)}
    (hb : IsBounded S) (hne : S.Nonempty) :
    ∃! p : Vec d × ℝ, 0 ≤ p.2 ∧ S ⊆ euclideanClosedBall p.1 p.2 ∧
      (∀ q : Vec d × ℝ, 0 ≤ q.2 → S ⊆ euclideanClosedBall q.1 q.2 → p.2 ≤ q.2) ∧
      p.2 ≤ euclideanDiameter S := by
  obtain ⟨p, ⟨hp₀, hp, hmin⟩, huniq⟩ := exists_unique_minEnclosingBall hb hne
  have hbound : BddAbove {t | ∃ x ∈ S, ∃ y ∈ S, t = vecEuclideanNorm (x - y)} := by
    refine ⟨Real.sqrt d * Metric.diam S, ?_⟩
    rintro t ⟨x, hx, y, hy, rfl⟩
    have hd := Metric.dist_le_diam_of_mem hb hx hy
    rw [dist_eq_norm] at hd
    exact (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
      (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))
  have hdiam : p.2 ≤ euclideanDiameter S := by
    apply minRadius_le_of_forall_dist_le hne (fun c hr hS => hmin (c, _) hr hS)
    intro x hx y hy
    exact le_csSup hbound ⟨x, hx, y, hy, rfl⟩
  exact ⟨p, ⟨hp₀, hp, hmin, hdiam⟩, fun q ⟨hq₀, hq, hqmin, _⟩ => huniq q ⟨hq₀, hq, hqmin⟩⟩

end IsotropicDrift.MinBall
