/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DriftLimit.CubeTiling

/-! # The seed of the marked closure (Section 12)

The seed `Σ` of Step 2, its closedness when only finitely many pending regions meet `Q̄`, and the
volume of a closed subset of `Q̄` all of whose points are close to the seed. -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The boundary strip `{x ∈ Q̄ : dist(x, ∂Q) ≤ w}`. -/
@[expose] def seedStrip (Q : Set (Vec d)) (w : ℝ) : Set (Vec d) :=
  {x ∈ closure Q | eucInfDist x (frontier Q) ≤ ENNReal.ofReal w}

/-- The union of the closures of the pending regions meeting `Q̄`. -/
@[expose] def seedRegions (D : Set (Hole d)) (P : Set (PendingEntry d)) (Q : Set (Vec d)) :
    Set (Vec d) :=
  ⋃ e ∈ P, ⋃ (_ : (region D (eBall e.baseCenter e.baseRadius) ∩ closure Q).Nonempty),
    closure (region D (eBall e.baseCenter e.baseRadius))

/-- The balls `B̄_{12 r̂}` of the labels of generation `m`. -/
@[expose] def seedLabelBalls (H : Set (Label d)) (m : ℕ) : Set (Vec d) :=
  ⋃ β ∈ {β ∈ H | β.generation = m}, closedEBall β.center (12 * (cRad d * β.radius))

/-- The seed `Σ` of Section 12. -/
@[expose] def stepSeed (p : ConstructionParams d) (n : ℕ) (Q : Set (Vec d)) (w : ℝ)
    (st₀ st₁ : State d) : Set (Vec d) :=
  seedStrip Q w ∪ seedRegions (holes p st₀.labels) st₀.pending Q ∪
    seedRegions (holes p st₁.labels) st₁.pending Q ∪ seedLabelBalls st₁.labels (n + 1)

theorem eucInfDist_le_ofReal_add (x y : Vec d) (E : Set (Vec d)) :
    eucInfDist x E ≤ ENNReal.ofReal (vecEuclideanNorm (x - y)) + eucInfDist y E := by
  unfold eucInfDist
  rw [ENNReal.add_iInf]
  refine le_iInf fun s => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hs => iInf₂_le_of_le s hs ?_
  rw [← ENNReal.ofReal_add (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := vecEuclideanNorm_add_le (x - y) (y - s)
  rwa [sub_add_sub_cancel] at h

theorem isClosed_seedStrip (Q : Set (Vec d)) (w : ℝ) : IsClosed (seedStrip Q w) := by
  refine isClosed_closure.inter (isClosed_of_closure_subset fun x hx => ?_)
  change eucInfDist x (frontier Q) ≤ ENNReal.ofReal w
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hU : IsOpen {z : Vec d | vecEuclideanNorm (x - z) < (ε : ℝ)} :=
    (continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_id)).isOpen_preimage _
      isOpen_Iio
  have hxU : x ∈ {z : Vec d | vecEuclideanNorm (x - z) < (ε : ℝ)} := by
    change vecEuclideanNorm (x - x) < (ε : ℝ)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact_mod_cast hε
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.mp hx _ hU hxU
  refine (eucInfDist_le_ofReal_add x z _).trans ?_
  rw [add_comm]
  refine add_le_add hz ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hzU.le

theorem isClosed_seedRegions (D : Set (Hole d)) (P : Set (PendingEntry d)) (Q : Set (Vec d))
    (hfin : {e ∈ P | (region D (eBall e.baseCenter e.baseRadius) ∩ closure Q).Nonempty}.Finite) :
    IsClosed (seedRegions D P Q) := by
  have he : seedRegions D P Q =
      ⋃ e ∈ {e ∈ P | (region D (eBall e.baseCenter e.baseRadius) ∩ closure Q).Nonempty},
        closure (region D (eBall e.baseCenter e.baseRadius)) := by
    ext x
    simp only [seedRegions, mem_iUnion, mem_ofPred_eq, exists_prop, and_assoc]
  rw [he]
  exact hfin.isClosed_biUnion fun _ _ => isClosed_closure

/-- A locally finite family of labels with bounded expanded radii gives a closed union of balls. -/
theorem isClosed_seedLabelBalls {H : Set (Label d)} {m : ℕ} {M : ℝ}
    (hfin : ∀ U : Set (Vec d), Bornology.IsBounded U → {β ∈ H | β.center ∈ U}.Finite)
    (hM : ∀ β ∈ H, β.generation = m → 12 * (cRad d * β.radius) ≤ M) :
    IsClosed (seedLabelBalls H m) := by
  unfold seedLabelBalls
  rw [biUnion_eq_iUnion]
  refine LocallyFinite.isClosed_iUnion (fun x => ?_) fun β => ?_
  · refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    have hbd := hfin (Metric.closedBall x (1 + M)) Metric.isBounded_closedBall
    refine Finite.of_finite_image (f := Subtype.val) (hbd.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨β, ⟨u, hu, hux⟩, rfl⟩
    refine ⟨β.2.1, ?_⟩
    have h1 : vecEuclideanNorm (u - β.1.center) ≤ M := hu.trans (hM β.1 β.2.1 β.2.2)
    have h2 : dist u β.1.center ≤ M := by
      rw [dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans h1
    have h3 := dist_triangle β.1.center u x
    rw [dist_comm β.1.center u] at h3
    have h4 := Metric.mem_ball.mp hux
    exact Metric.mem_closedBall.mpr (by linarith only [h2, h3, h4])
  · exact isClosed_Iic.preimage
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

private theorem le_dist_frontier_of_mem_inner {y x f : Vec d} {ℓ t : ℝ}
    (hx : x ∈ cube y (ℓ - t)) (hf : f ∈ frontier (cube y ℓ)) :
    t / 2 ≤ vecEuclideanNorm (x - f) := by
  have hnot : f ∉ cube y ℓ := by
    rw [(Foundations.PoincareForms.isOpen_cube y ℓ).frontier_eq] at hf
    exact hf.2
  obtain ⟨i, hi⟩ : ∃ i, f i ∉ Ioo (y i - ℓ / 2) (y i + ℓ / 2) := by
    by_contra h
    push Not at h
    exact hnot fun i _ => h i
  have hfar : ℓ / 2 ≤ |f i - y i| := by
    by_contra h
    push Not at h
    have h' := abs_lt.mp h
    exact hi ⟨by linarith only [h'.1], by linarith only [h'.2]⟩
  have hxi := hx i (mem_univ i)
  have hnear : |x i - y i| < (ℓ - t) / 2 :=
    abs_lt.mpr ⟨by linarith only [hxi.1], by linarith only [hxi.2]⟩
  have htri := abs_sub_le (f i) (x i) (y i)
  have hco : |x i - f i| ≤ vecEuclideanNorm (x - f) := by
    have h1 := norm_le_pi_norm (x - f) i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (norm_le_vecEuclideanNorm _)
  rw [abs_sub_comm (f i) (x i)] at htri
  linarith only [hfar, hnear, htri, hco]

private theorem volume_closedEBall_le (c : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedEBall c r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
  have hsub : closedEBall c r ⊆ Metric.closedBall c r := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans hx
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_pi_closedBall c hr, Fintype.card_fin]

private theorem volume_biUnion_closedEBall_le {κ : Type*} {ℓ : ℝ} (hℓ : 0 < ℓ) (S : Finset κ)
    (z : κ → Vec d) {r : ℝ} (hr : 0 ≤ r) :
    volume (⋃ i ∈ S, closedEBall (z i) r) ≤
      ENNReal.ofReal (S.card * (2 * r / ℓ) ^ d * ℓ ^ d) := by
  refine (measure_biUnion_finset_le S _).trans ?_
  refine (Finset.sum_le_sum fun i _ => volume_closedEBall_le (z i) hr).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc, ← mul_pow,
    div_mul_cancel₀ _ hℓ.ne']

/-- The boundary strip of width `2w` has volume fraction at most `5 d w / ℓ`. -/
theorem volume_seedStrip_le (y : Vec d) {ℓ w : ℝ} (hℓ : 0 < ℓ) (hw : 0 < w)
    (h5 : 5 * w ≤ ℓ) :
    volume (seedStrip (cube y ℓ) (2 * w)) ≤
      ENNReal.ofReal (5 * d * w / ℓ * ℓ ^ d) := by
  have hsub : seedStrip (cube y ℓ) (2 * w) ⊆ closure (cube y ℓ) \ cube y (ℓ - 5 * w) := by
    intro x hx
    refine ⟨hx.1, fun hin => ?_⟩
    have h : ENNReal.ofReal (5 * w / 2) ≤ eucInfDist x (frontier (cube y ℓ)) :=
      le_iInf₂ fun f hf => ENNReal.ofReal_le_ofReal
        (le_dist_frontier_of_mem_inner hin hf)
    have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h.trans hx.2)
    linarith only [h', hw]
  have hinner : cube y (ℓ - 5 * w) ⊆ cube y ℓ :=
    DriftLimit.cube_subset_cube _ (by linarith only [hw])
  have hcl : volume (closure (cube y ℓ)) ≤ ENNReal.ofReal (ℓ ^ d) := by
    have hc : closure (cube y ℓ) ⊆ Set.pi univ fun i => Icc (y i - ℓ / 2) (y i + ℓ / 2) :=
      closure_minimal (pi_mono fun _ _ => Ioo_subset_Icc_self)
        (isClosed_set_pi fun _ _ => isClosed_Icc)
    refine (measure_mono hc).trans_eq ?_
    rw [pi_univ_Icc, Real.volume_Icc_pi]
    simp only [show ∀ i : Fin d, y i + ℓ / 2 - (y i - ℓ / 2) = ℓ from fun i => by ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hℓ.le]
  have ht : 0 ≤ ℓ - 5 * w := by linarith only [h5]
  have hin : volume (cube y (ℓ - 5 * w)) = ENNReal.ofReal ((ℓ - 5 * w) ^ d) := by
    rw [DriftLimit.volume_cube, ENNReal.ofReal_pow ht]
  have hinclosure : cube y (ℓ - 5 * w) ⊆ closure (cube y ℓ) := hinner.trans subset_closure
  refine (measure_mono hsub).trans ?_
  rw [measure_sdiff hinclosure (DriftLimit.isOpen_cube y _).measurableSet.nullMeasurableSet
    (by rw [hin]; exact ENNReal.ofReal_ne_top)]
  refine (tsub_le_tsub_right hcl _).trans ?_
  rw [hin, ← ENNReal.ofReal_sub _ (pow_nonneg ht d)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbern : 1 + (d : ℝ) * (-(5 * w / ℓ)) ≤ (1 + -(5 * w / ℓ)) ^ d := by
    refine one_add_mul_le_pow ?_ d
    have : 5 * w / ℓ ≤ 1 := (div_le_one hℓ).mpr h5
    linarith only [this]
  have heq : (ℓ - 5 * w) ^ d = (1 + -(5 * w / ℓ)) ^ d * ℓ ^ d := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_right hbern (pow_nonneg hℓ.le d)
  rw [← heq] at h
  have hr : 5 * d * w / ℓ * ℓ ^ d = ℓ ^ d - (1 + (d : ℝ) * (-(5 * w / ℓ))) * ℓ ^ d := by ring
  rw [hr]
  linarith only [h]

/-- Section 12. A subset of `Q̄` whose points are within `38 b` of seed points of three kinds (near the
boundary, in finitely many owner balls, in finitely many label balls) has small volume. -/
theorem volume_le_of_near_seed {ι : Type*} (y : Vec d) {ℓ w b R : ℝ} (hℓ : 0 < ℓ) (hw : 0 < w)
    (h5 : 5 * w ≤ ℓ) (hb : 0 ≤ b) (hR : 0 ≤ R) (hbw : 38 * b ≤ w)
    (O : Finset ι) (c : ι → Vec d) (B : Finset (Label d)) {F : Set (Vec d)}
    (hF : F ⊆ closure (cube y ℓ))
    (hnear : ∀ x ∈ F, ∃ s : Vec d, vecEuclideanNorm (x - s) ≤ 38 * b ∧
      (eucInfDist s (frontier (cube y ℓ)) ≤ ENNReal.ofReal w ∨
        (∃ i ∈ O, vecEuclideanNorm (s - c i) ≤ R) ∨
        ∃ β ∈ B, vecEuclideanNorm (s - β.center) ≤ 12 * b)) :
    volume F ≤ ENNReal.ofReal
      ((5 * d * w / ℓ + O.card * (2 * (R + 38 * b) / ℓ) ^ d +
        B.card * (100 * b / ℓ) ^ d) * ℓ ^ d) := by
  have hcover : F ⊆ seedStrip (cube y ℓ) (2 * w) ∪
      (⋃ i ∈ O, closedEBall (c i) (R + 38 * b)) ∪
      ⋃ β ∈ B, closedEBall β.center (50 * b) := by
    intro x hx
    obtain ⟨s, hxs, h | ⟨i, hi, h⟩ | ⟨β, hβ, h⟩⟩ := hnear x hx
    · refine Or.inl (Or.inl ⟨hF hx, ?_⟩)
      refine (eucInfDist_le_ofReal_add x s _).trans ?_
      refine (add_le_add (ENNReal.ofReal_le_ofReal hxs) h).trans ?_
      rw [← ENNReal.ofReal_add (by linarith only [hb]) hw.le]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hbw])
    · refine Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hi, ?_⟩))
      have ht := vecEuclideanNorm_add_le (x - s) (s - c i)
      rw [sub_add_sub_cancel] at ht
      change vecEuclideanNorm (x - c i) ≤ R + 38 * b
      linarith only [ht, hxs, h]
    · refine Or.inr (mem_iUnion₂.mpr ⟨β, hβ, ?_⟩)
      have ht := vecEuclideanNorm_add_le (x - s) (s - β.center)
      rw [sub_add_sub_cancel] at ht
      change vecEuclideanNorm (x - β.center) ≤ 50 * b
      linarith only [ht, hxs, h]
  have h1 := volume_seedStrip_le y hℓ hw h5
  have h2 := volume_biUnion_closedEBall_le hℓ O c (show 0 ≤ R + 38 * b by positivity)
  have h3 := volume_biUnion_closedEBall_le hℓ B (fun β : Label d => β.center) (show 0 ≤ 50 * b by positivity)
  rw [show 2 * (50 * b) = 100 * b by ring] at h3
  refine (measure_mono hcover).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  have hn1 : 0 ≤ 5 * d * w / ℓ * ℓ ^ d := by positivity
  have hn2 : 0 ≤ (O.card : ℝ) * (2 * (R + 38 * b) / ℓ) ^ d * ℓ ^ d := by positivity
  have hn3 : 0 ≤ (B.card : ℝ) * (100 * b / ℓ) ^ d * ℓ ^ d := by positivity
  rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3]
  congr 1
  ring

end IsotropicDrift.Construction

end
