/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Extension.Scales
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Hierarchy.Window
import IsotropicDrift.Foundations.GeomCount.CubeCover
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform small-generation coverage in the extension proof

The single-generation estimate follows the calculation in
`Proofs/Hierarchy/Coverage.lean`. Here the threshold is uniform over the
Section 8 input parameters and the sum uses their volume budget.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem extension_volume_fraction_of_cover (S : ScaleParameters K α) {n : ℕ}
    {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) (k : ℕ)
    (y : PDE.Vec d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s)
    (hr : ∀ β ∈ H, β.generation = k → 6 * cAttach d * (cRad d * β.radius) ≤ t)
    (Q : Finset (PDE.Vec d))
    (hQ : closedEBall y (2 * s) ⊆ ⋃ q ∈ Q, cube q (S.r k)) :
    coveredFraction H y s k ≤ ENNReal.ofReal
      ((Q.card : ℝ) * (10 ^ d * (20 + (S.capN (k + 3) : ℝ))) * (t / s) ^ d) := by
  obtain ⟨F, hF, hcard⟩ := finite_generation_in_cubes hH k Q
  have hsub : eBall y s ∩ (⋃ β ∈ {β ∈ H | β.generation = k},
      eBall β.center (6 * cAttach d * (cRad d * β.radius))) ⊆ ⋃ β ∈ F, eBall β.center t := by
    rintro w ⟨hwy, hw⟩
    obtain ⟨β, hβ, hwβ⟩ := mem_iUnion₂.mp hw
    have hwβ' : PDE.vecEuclideanNorm (w - β.center) < t := (show _ < _ from hwβ).trans_le
      (hr β hβ.1 hβ.2)
    have hdist : PDE.vecEuclideanNorm (β.center - y) < 2 * s := by
      rw [← sub_add_sub_cancel β.center w y]
      apply (PDE.vecEuclideanNorm_add_le _ _).trans_lt
      rw [PDE.vecEuclideanNorm_sub_comm β.center w]
      have hy : PDE.vecEuclideanNorm (w - y) < s := hwy
      linarith only [hwβ', hy, hts]
    have hβF : β ∈ (↑F : Set (Label d)) := by
      rw [hF]
      exact ⟨hβ.1, hβ.2, hQ hdist.le⟩
    exact mem_iUnion₂.mpr ⟨β, hβF, hwβ'⟩
  have hv := (measure_mono (μ := volume) hsub).trans
    (measure_biUnion_finset_le (μ := volume) F (fun β => eBall β.center t))
  simp only [volume_eBall_scale y _ hs ht, Finset.sum_const, nsmul_eq_mul] at hv
  unfold coveredFraction
  calc
    _ ≤ ((F.card : ℝ≥0∞) * (ENNReal.ofReal ((t / s) ^ d) * volume (eBall y s))) /
        volume (eBall y s) := ENNReal.div_le_div_right hv _
    _ = (F.card : ℝ≥0∞) * ENNReal.ofReal ((t / s) ^ d) := by
      rw [← mul_assoc, ENNReal.mul_div_cancel_right (volume_eBall_pos y hs) (volume_eBall_ne_top y s)]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem extension_covered_bound_of_power (S : ScaleParameters K α) {n : ℕ}
    {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) (k : ℕ) (hk : 9 ≤ k)
    (y : PDE.Vec d) {s : ℝ} (hs : 0 < s) (kmax : ℕ) (hmax : IsKMax S s kmax)
    (hk' : k < kmax ∨ S.r k ≤ s)
    (hC : 0 < cAttach d)
    (hscale : (60 * 3 ^ (8 : ℝ) * cRad d * cAttach d) ≤ S.r (k - 9) ^ (0.35 * K.tau α))
    (hcount : ( (4 * (60 * 3 ^ (8 : ℝ) * cRad d * cAttach d)) ^ d * 10 ^ d) *
      (20 + (S.capN (k + 3) : ℝ)) ≤ S.r (k - 9) ^ (K.tau α / 100))
    (hd : 1 ≤ d) :
    coveredFraction H y s k ≤ ENNReal.ofReal (S.r (k - 9) ^ (-((d : ℝ) * K.tau α / 8))) := by
  let C : ℝ := 60 * 3 ^ (8 : ℝ) * cRad d * cAttach d
  let u := S.r (k - 9) ^ (-0.35 * K.tau α)
  have hτ : 0 < K.tau α := hierarchy_tau_pos S.one_lt_alpha
  have hu : 0 < u := Real.rpow_pos_of_pos (hierarchy_radius_pos S _) _
  have hCpos : 0 < C := by dsimp [C, cRad]; positivity
  have hRad : 1 ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have hcbase : 60 ≤ 60 * 3 ^ (8 : ℝ) * cRad d :=
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (by norm_num) (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) hRad)
  have hC6 : 6 * cAttach d ≤ C :=
     mul_le_mul_of_nonneg_right ((by norm_num : (6 : ℝ) ≤ 60).trans hcbase) hC.le
  have hC30 : 30 * cAttach d ≤ 4 * C := by
    have h := mul_le_mul_of_nonneg_right ((by norm_num : (30 : ℝ) ≤ 60).trans hcbase) hC.le
    exact h.trans (le_mul_of_one_le_left hCpos.le (by norm_num))
  have hCu : C * u ≤ 1 := by
    dsimp [u]
    rw [show -0.35 * K.tau α = -(0.35 * K.tau α) by ring,
      Real.rpow_neg (hierarchy_radius_pos S _).le, ← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos (hierarchy_radius_pos S _) _)).mpr hscale
  have hupper (β : Label d) (hβ : β ∈ H) (hg : β.generation = k) :
      cRad d * β.radius ≤ S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k := by
    have h := (hH.2.2.1 β hβ).2
    rwa [hg] at h
  have hdecay : S.r (k - 1) ^ (-(2.25 * K.tau α)) ≤ u := by
    apply (Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _)
      (show -(2.25 * K.tau α) ≤ -0.35 * K.tau α by linarith only [hτ])).trans
    exact Real.rpow_le_rpow_of_nonpos (hierarchy_radius_pos S _)
      (hierarchy_radius_mono S (by omega)) (by linarith only [hτ])
  have hgeom :
      coveredFraction H y s k ≤ ENNReal.ofReal
        (((4 * C) ^ d * 10 ^ d) * (20 + (S.capN (k + 3) : ℝ)) * u ^ d) := by
    by_cases hrs : S.r k ≤ s
    · let t := (6 * cAttach d * u) * S.r k
      have ht : 0 < t := by dsimp [t]; exact mul_pos (by positivity) (hierarchy_radius_pos S _)
      have htu := (mul_le_mul_of_nonneg_right hC6 hu.le).trans hCu
      have hts : t ≤ s := (mul_le_of_le_one_left (hierarchy_radius_pos S _).le htu).trans hrs
      obtain ⟨Q, hQcard, hQ⟩ :=
        Foundations.cover_euclidean_ball_by_five_pow y (hierarchy_radius_pos S k) hrs
      refine (extension_volume_fraction_of_cover S hH k y hs ht hts ?_ Q hQ).trans ?_
      · intro β hβ hg
        exact (mul_le_mul_of_nonneg_left (hupper β hβ hg) (by positivity)).trans
          (by
            dsimp [t]
            rw [mul_assoc (6 * cAttach d) u (S.r k)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdecay (hierarchy_radius_pos S _).le) (by positivity))
      · apply ENNReal.ofReal_le_ofReal
        have hh : (5 * s / S.r k) * (t / s) = (30 * cAttach d) * u := by
          dsimp [t]
          field_simp [(hierarchy_radius_pos S k).ne', hs.ne']
          ring
        calc
          _ ≤ (5 * s / S.r k) ^ d * (10 ^ d * (20 + (S.capN (k + 3) : ℝ))) *
              (t / s) ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQcard (by positivity))
              (by positivity)
          _ = ((30 * cAttach d) ^ d * 10 ^ d) * (20 + (S.capN (k + 3) : ℝ)) * u ^ d := by
              calc
              _ = ((5 * s / S.r k) * (t / s)) ^ d *
                  (10 ^ d * (20 + (S.capN (k + 3) : ℝ))) := by rw [mul_pow]; ring
              _ = _ := by rw [hh, mul_pow]; ring
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC30 d)
                (by positivity)) (by positivity)) (by positivity)
    · have hkk := hk'.resolve_right hrs
      have hwin := hierarchy_next_window S k hk
      have hcond : S.r k ^ (2.1 * K.tau α) * S.r (k - 8) ≤ 10 * cRad d * s := by
        rcases hmax with ⟨hm, hcond, _⟩ | ⟨h8, _⟩
        · unfold KMaxCondition at hcond
          have hi : k + 2 ≤ kmax + 1 := by omega
          have hpow : S.r k ≤ (3 : ℝ) ^ S.mShifted (kmax + 1) := by
            simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
            exact pow_le_pow_right₀ (by norm_num)
              ((Scales.exponent_strictMono hτ S.one_le_mBase).monotone hi)
          exact (mul_le_mul (Real.rpow_le_rpow (hierarchy_radius_pos S _).le hpow (by positivity))
            (hierarchy_radius_mono S (by omega)) (hierarchy_radius_pos S _).le
            (by positivity)).trans hcond
        · omega
      let t := C * u * s
      have ht : 0 < t := by dsimp [t]; positivity
      have hts : t ≤ s := mul_le_of_le_one_left hs.le hCu
      obtain ⟨Q, hQcard, hQ⟩ := Foundations.cover_euclidean_ball_by_four_pow y
        (hierarchy_radius_pos S k) (show 0 ≤ 2 * s by positivity)
        (by linarith only [lt_of_not_ge hrs])
      refine (extension_volume_fraction_of_cover S hH k y hs ht hts ?_ Q hQ).trans ?_
      · intro β hβ hg
        have h := (hupper β hβ hg).trans (hwin.trans
          (mul_le_mul_of_nonneg_left hcond (by positivity)))
        calc
          _ ≤ (6 * cAttach d) * ((3 : ℝ) ^ (8 : ℝ) * u * (10 * cRad d * s)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = t := by dsimp [t, C]; ring
      · apply ENNReal.ofReal_le_ofReal
        have hQcard' : (Q.card : ℝ) ≤ 4 ^ d := by exact_mod_cast hQcard
        rw [show t / s = C * u by dsimp [t]; exact mul_div_cancel_right₀ _ hs.ne']
        calc
          _ ≤ 4 ^ d * (10 ^ d * (20 + (S.capN (k + 3) : ℝ))) * (C * u) ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQcard' (by positivity))
              (by positivity)
          _ = _ := by rw [mul_pow (4 : ℝ), mul_pow C]; ring
  refine hgeom.trans (ENNReal.ofReal_le_ofReal ?_)
  have hu' : u ^ d = S.r (k - 9) ^ ((-0.35 * K.tau α) * (d : ℝ)) := by
    rw [Real.rpow_mul (hierarchy_radius_pos S _).le, Real.rpow_natCast]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcoef : K.tau α / 100 + (-0.35 * K.tau α) * (d : ℝ) ≤
      -((d : ℝ) * K.tau α / 8) := by
    nlinarith only [hτ, mul_nonneg hτ.le (sub_nonneg.mpr hd')]
  calc
    _ ≤ S.r (k - 9) ^ (K.tau α / 100) * u ^ d :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ _ := by
      rw [hu', ← Real.rpow_add (hierarchy_radius_pos S _)]
      exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _) hcoef

/-- The extension proof needs the sum of the low-generation measures in
the observation ball, with the dimension fixed before the input scales. -/
theorem exists_uniform_lower_generation_volume (hd : 3 ≤ d) :
    ∃ M : ℝ, 100 ≤ M ∧ ∀ {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α),
      M ≤ K.tau α * (S.mBase : ℝ) →
      ∀ {n : ℕ} {H : Set (Label d)}, IsAdmissibleHierarchy S n H →
      ∀ (y : Vec d) {s : ℝ}, 0 < s → ∀ {j : ℕ}, 9 ≤ j → KMaxCondition S s j →
      ∀ {v : ℝ}, Summable (fun i : ℕ => S.r i ^ (-((d : ℝ) * K.tau α / 8))) →
      (∑' i : ℕ, S.r i ^ (-((d : ℝ) * K.tau α / 8))) ≤ v →
      volume (eBall y s ∩ ⋃ β ∈ {β ∈ H | β.generation < j},
        eBall β.center (6 * cAttach d * (cRad d * β.radius))) ≤
        ENNReal.ofReal v * volume (eBall y s) := by
  let C := (60 * 3 ^ (8 : ℝ) * cRad d * cAttach d)
  have hc : 0 < cAttach d := zero_lt_one.trans_le (one_le_cAttach d)
  have hC : 0 < C := by dsimp [C, cRad]; positivity
  obtain ⟨M, hM, hThreshold⟩ :=
    exists_uniform_extension_scale_bounds (d := d) C ((4 * C) ^ d * 10 ^ d) hC (by positivity)
  refine ⟨M, hM, ?_⟩
  intro K α S hS n H hH y s hs j hj hjmax v hsum hvol
  obtain ⟨kmax, hmax, _⟩ := kMax_existsUnique_at_scales hd S s hs
  have hjle : j ≤ kmax := hmax.elim (fun h => h.2.2 _ hj hjmax)
    (fun h => (h.2 _ hj hjmax).elim)
  let T := {k : ℕ // 9 ≤ k ∧ k < j}
  let E (k : T) := eBall y s ∩ ⋃ β ∈ {β ∈ H | β.generation = k.val},
    eBall β.center (6 * cAttach d * (cRad d * β.radius))
  have hsub :
      eBall y s ∩ ⋃ β ∈ {β ∈ H | β.generation < j},
        eBall β.center (6 * cAttach d * (cRad d * β.radius)) ⊆ ⋃ k : T, E k := by
    rintro x ⟨hx, hxU⟩
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hxU
    exact mem_iUnion.mpr ⟨⟨β.generation, (hH.1.1 _ hβ.1).2.1, hβ.2⟩, hx,
      mem_iUnion₂.mpr ⟨β, ⟨hβ.1, rfl⟩, hxβ⟩⟩
  let w (i : ℕ) := ENNReal.ofReal (S.r i ^ (-((d : ℝ) * K.tau α / 8)))
  have hb (k : T) : volume (E k) ≤ w (k.val - 9) * volume (eBall y s) := by
    obtain ⟨hscale, hcap⟩ := hThreshold S hS k.val k.property.1
    have hfrac := extension_covered_bound_of_power S hH k.val k.property.1 y hs kmax hmax
      (Or.inl (k.property.2.trans_le hjle)) hc hscale hcap (by omega)
    have he : volume (E k) = coveredFraction H y s k.val * volume (eBall y s) := by
      unfold coveredFraction
      rw [ENNReal.div_mul_cancel (volume_eBall_pos y hs) (volume_eBall_ne_top y s)]
    rw [he]
    exact mul_le_mul_left hfrac _
  let f (k : T) : ℕ := k.val - 9
  have hfinj : Function.Injective f := by
    intro k l he
    apply Subtype.ext
    have h₁ := k.property.1
    have h₂ := l.property.1
    change k.val - 9 = l.val - 9 at he
    omega
  calc
    _ ≤ volume (⋃ k : T, E k) := measure_mono hsub
    _ ≤ ∑' k : T, volume (E k) := measure_iUnion_le _
    _ ≤ ∑' k : T, w (f k) * volume (eBall y s) := ENNReal.tsum_le_tsum hb
    _ ≤ ENNReal.ofReal v * volume (eBall y s) := by
      rw [ENNReal.tsum_mul_right]
      apply mul_le_mul_left
      refine (ENNReal.summable.tsum_le_tsum_of_inj f hfinj (fun _ _ => zero_le) (fun _ => le_rfl)
        ENNReal.summable).trans ?_
      dsimp only [w]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i => Real.rpow_nonneg (hierarchy_radius_pos S i).le _) hsum]
      exact ENNReal.ofReal_le_ofReal hvol

end IsotropicDrift.Construction

end
