/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.Geometry
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import PDEFoundation.Measure.BallVolume

/-!
# Star centers of the parent region

The root and attached alternatives of Definition d.attached
(Section 7) give the two regions used in Section 8. The entire
common inner ball consists of star centers for the closed parent region.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ}

/-- The set (Z_\gamma) of admissible segment centers for
`Ω = B⁺ ∩ U_{>j}` in Section 8. -/
@[expose] def sweepCenters (Ω : Set (Vec d)) : Set (Vec d) :=
  {a | StarConvex ℝ a (closure Ω)}

private theorem starConvex_closure {Ω : Set (Vec d)} {a : Vec d}
    (h : StarConvex ℝ a Ω) : StarConvex ℝ a (closure Ω) := by
  intro y hy s t hs ht hst
  let f := fun z : Vec d => s • a + t • z
  have hf : Continuous f := by fun_prop
  have hsub : f '' Ω ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact h hz hs ht hst
  exact closure_mono hsub (image_closure_subset_closure_image hf (mem_image_of_mem f hy))

/-- The set of segment centers is closed, allowing the indicator density
and the support argument in Section 8. -/
theorem isClosed_sweepCenters (Ω : Set (Vec d)) : IsClosed (sweepCenters Ω) := by
  apply closure_subset_iff_isClosed.mp
  intro a ha y hy s t hs ht hst
  let f := fun z : Vec d => s • z + t • y
  have hf : Continuous f := by fun_prop
  have hsub : f '' sweepCenters Ω ⊆ closure Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz hy hs ht hst
  have h := closure_mono hsub (image_closure_subset_closure_image hf (mem_image_of_mem f ha))
  rwa [closure_closure] at h

/-- For a nonempty parent region every star center lies in its closure
(Section 8). -/
theorem sweepCenters_subset_closure {Ω : Set (Vec d)} (hΩ : Ω.Nonempty) :
    sweepCenters Ω ⊆ closure Ω := by
  intro a ha
  obtain ⟨y, hy⟩ := hΩ
  simpa only [one_smul, zero_smul, add_zero] using
    ha (subset_closure hy) zero_le_one (le_refl (0 : ℝ)) (add_zero (1 : ℝ))

private theorem convex_eBall_of_pos {c : Vec d} {r : ℝ} (hr : 0 < r) :
    Convex ℝ (eBall c r) := by
  rw [GoodLambda.eBall_eq_roundBall c hr]
  exact convex_euclideanBall c r

private theorem convex_sweepBall (hd : 0 < d) (β : Label d) (hb : 0 < β.radius) :
    Convex ℝ (sweepBall n β) := by
  unfold sweepBall
  split
  · exact convex_eBall_of_pos (by positivity)
  · have hm : 0 < muStage d n := by
      unfold muStage
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    exact convex_eBall_of_pos (by positivity)

/-- The sweep ball of a root misses all larger-generation balls
by Section 7 and Section 8. -/
theorem sweepBall_inter_higherUnion_eq_empty_of_root (hd : 0 < d) {Bs : Set (LBall d)}
    {B : LBall d} (hb : 0 < B.radius) (hr : IsRootBall Bs B) :
    sweepBall n B.toLabel ∩ higherUnion Bs B.label.generation = ∅ := by
  apply subset_empty_iff.mp
  rw [← hr]
  exact inter_subset_inter_left _ ((sweepBall_subset_double hd B.toLabel hb).trans
    (fun x hx => by
      change vecEuclideanNorm (x - B.center) < 2 * B.radius at hx
      change vecEuclideanNorm (x - B.center) < 2.4 * B.radius
      linarith only [hx, hb]))

private theorem commonBall_subset_original (hd : 0 < d) {B : LBall d} (hb : 0 < B.radius)
    {u : Vec d} (hu : vecEuclideanNorm u = 1) :
    eBall (B.center - (1 / 2 * B.radius) • u) (B.radius / (7 * Real.sqrt d)) ⊆ B.ball := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by simpa using Real.sqrt_le_sqrt hd'
  have hr : B.radius / (7 * Real.sqrt d) ≤ B.radius / 7 :=
    div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith only [hs])
  have hnorm : vecEuclideanNorm ((B.center - (1 / 2 * B.radius) • u) - B.center) =
      1 / 2 * B.radius := by
    rw [sub_sub_cancel_left, vecEuclideanNorm_neg, vecEuclideanNorm_smul,
      abs_of_nonneg (by positivity), hu, mul_one]
  apply GoodLambda.eBall_subset_of_norm_add_le
  rw [hnorm]
  linarith only [hr, hb]

/-- In the attached case the inner ball at Section 7 consists of segment
centers for the closure of the parent region in Section 8. -/
theorem commonBall_subset_sweepCenters (hd : 0 < d) {Bs P : Set (LBall d)}
    {B : LBall d} (hb : 0 < B.radius) {ϑ : ℝ} {u : Vec d}
    (ha : IsAttachedVia ϑ Bs B P u) :
    eBall (B.center - (1 / 2 * B.radius) • u) (B.radius / (7 * Real.sqrt d)) ⊆
      sweepCenters (sweepBall n B.toLabel ∩ higherUnion Bs B.label.generation) := by
  have hβ := sweepBall_subset_double (n := n) hd B.toLabel hb
  have hparent : sweepBall n B.toLabel ∩ higherUnion Bs B.label.generation =
      sweepBall n B.toLabel ∩ ballsUnion P := by
    ext x
    constructor
    · intro hx
      have h : x ∈ eBall B.center (2 * B.radius) ∩ higherUnion Bs B.label.generation :=
        ⟨hβ hx.1, hx.2⟩
      rw [ha.2.2.2.1] at h
      exact ⟨hx.1, h.2⟩
    · intro hx
      have h : x ∈ eBall B.center (2 * B.radius) ∩ ballsUnion P := ⟨hβ hx.1, hx.2⟩
      rw [← ha.2.2.2.1] at h
      exact ⟨hx.1, h.2⟩
  intro a hsmall
  rw [hparent]
  apply starConvex_closure
  intro y hy s t hs ht hst
  obtain ⟨D, hD⟩ := mem_iUnion.mp hy.2
  obtain ⟨hDP, hyD⟩ := mem_iUnion.mp hD
  have haD := (ha.2.2.2.2 D hDP).2.2 hsmall
  have haB := subset_sweepBall (n := n) hd B.toLabel hb
    (commonBall_subset_original hd hb ha.2.2.1 hsmall)
  have hbD : 0 < D.radius :=
    (vecEuclideanNorm_nonneg (a - D.center)).trans_lt haD
  exact ⟨convex_sweepBall hd B.toLabel hb haB hy.1 hs ht hst,
    mem_iUnion.mpr ⟨D, mem_iUnion.mpr ⟨hDP,
      (convex_eBall_of_pos hbD) haD hyD hs ht hst⟩⟩⟩

/-- The attached case supplies a positive-volume set of centers inside
the sweep ball, with a volume ratio depending only on the dimension
(Section 7, Section 8). -/
theorem sweepCenter_volume_ratio (hd : 0 < d) {Bs P : Set (LBall d)}
    {B : LBall d} (hb : 0 < B.radius) {ϑ : ℝ} {u : Vec d}
    (ha : IsAttachedVia ϑ Bs B P u) {R : ℝ} (hR : 0 < R) (hR₂ : R ≤ 2 * B.radius)
    (hB : sweepBall n B.toLabel = euclideanBall B.center R) :
    let U := euclideanBall B.center R
    let Ω := U ∩ higherUnion Bs B.label.generation
    let Z := sweepCenters Ω ∩ U
    Ω.Nonempty ∧ MeasurableSet Z ∧ Z ⊆ U ∧ 0 < volume Z ∧
      Z ⊆ sweepCenters Ω ∧ (volume U).toReal / (volume Z).toReal ≤ (14 * Real.sqrt d) ^ d := by
  intro U Ω Z
  let c := B.center - (1 / 2 * B.radius) • u
  let r := B.radius / (7 * Real.sqrt d)
  let S := euclideanBall c r
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := Real.sqrt_pos.2 hd'
  have hr : 0 < r := div_pos hb (by positivity)
  have hS0 : 0 < volume S := volume_euclideanBall_pos c hr
  have hSU : S ⊆ U := by
    change euclideanBall c r ⊆ euclideanBall B.center R
    rw [← hB, ← GoodLambda.eBall_eq_roundBall c hr]
    exact (commonBall_subset_original hd hb ha.2.2.1).trans (subset_sweepBall hd B.toLabel hb)
  have hSZ : S ⊆ Z := by
    intro x hx
    refine ⟨?_, hSU hx⟩
    have h := commonBall_subset_sweepCenters (n := n) hd hb ha
    change eBall c r ⊆ _ at h
    rw [GoodLambda.eBall_eq_roundBall c hr, hB] at h
    exact h hx
  have hΩn : Ω.Nonempty := by
    obtain ⟨D, hDP⟩ := ha.1
    have hcS : c ∈ S := by
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_self,
          vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hr
    have hcD : c ∈ D.ball := (ha.2.2.2.2 D hDP).2.2 (by
      rwa [GoodLambda.eBall_eq_roundBall c hr])
    refine ⟨c, hSU hcS, ?_⟩
    exact mem_iUnion.mpr ⟨D, mem_iUnion.mpr ⟨ha.2.1 D hDP, hcD⟩⟩
  have hZfin : volume Z < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (volume_euclideanBall_ne_top B.center hR.le).lt_top
  refine ⟨hΩn, (isClosed_sweepCenters Ω).measurableSet.inter
    (measurableSet_euclideanBall ..), inter_subset_right, hS0.trans_le (measure_mono hSZ),
    inter_subset_left, ?_⟩
  have hSV : (volume S).toReal ≤ (volume Z).toReal := measureReal_mono hSZ hZfin.ne
  have hSpos : 0 < (volume S).toReal := volume_euclideanBall_toReal_pos c hr
  refine (div_le_div_of_nonneg_left ENNReal.toReal_nonneg hSpos hSV).trans ?_
  change (volume (euclideanBall B.center R)).toReal / (volume (euclideanBall c r)).toReal ≤ _
  rw [volume_euclideanBall_eq_unit_mul_of_pos B.center hR, volume_euclideanBall_eq_unit_mul_of_pos c
      hr,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _),
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rw [mul_div_mul_right _ _ (volume_euclideanBall_toReal_pos (0 : Vec d) one_pos).ne', ← div_pow]
  apply pow_le_pow_left₀ (div_nonneg hR.le hr.le)
  rw [div_le_iff₀ hr]
  have he : 14 * Real.sqrt (d : ℝ) * r = 2 * B.radius := by
    dsimp only [r]
    field_simp [hs.ne']
    ring
  rwa [he]

end IsotropicDrift.Foundations.SweepCore
