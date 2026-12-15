/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.KernelLp
public import PDEFoundation.Measure.CubeVolume
public import PDEFoundation.Measure.NormalizedLp
public import Mathlib.MeasureTheory.Measure.Module

/-! # Normalized Newtonian profiles on cubes

Section 9 of an earlier version equation C.12. The cube side is the cutoff in the
near-pole estimate, and the distance to the cube controls the far estimate.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Euclidean distance to a set for the manuscript's coordinate vector carrier. -/
def euclideanDistTo (y : Vec d) (E : Set (Vec d)) : ℝ :=
  sInf (Set.image (fun x => vecEuclideanNorm (x - y)) E)

private theorem cube_profile_constant (hd : 3 ≤ d) {q : ℝ} (hq : 0 < q)
    (hsub : ((d : ℝ) - 2) * q < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z y : Vec d) {ℓ : ℝ}, 0 < ℓ →
      eLpNorm (fun x => vecEuclideanNorm (x - y) ^ (2 - (d : ℝ))) (ENNReal.ofReal q)
        (normalizedVolumeOn (axisCube z ℓ)) ≤
      ENNReal.ofReal (C * (ℓ + euclideanDistTo y (axisCube z ℓ)) ^ (2 - (d : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  let s := 2 - (d : ℝ)
  let k := 2 + Real.sqrt (d : ℝ)
  let A := (((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal /
    (s * q + d)) ^ q⁻¹) * k ^ (s + (d : ℝ) / q)
  have hs : -(d : ℝ) < s * q := by dsimp [s]; linarith
  have hs₀ : s ≤ 0 := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [s]
    linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (by linarith)) _)
      (Real.rpow_nonneg hk.le _)
  refine ⟨(max A 1) * 2 ^ (-s), by positivity, fun z y ℓ hℓ => ?_⟩
  let E := axisCube z ℓ
  let δ := euclideanDistTo y E
  let r := fun x : Vec d => vecEuclideanNorm (x - y)
  let g := fun x : Vec d => r x ^ s
  have hg : Measurable g :=
    (measurable_vecEuclideanNorm.comp (measurable_id.sub measurable_const)).pow_const _
  have hEm : MeasurableSet E := (isOpen_axisCube z ℓ).measurableSet
  have hne : (Set.image r E).Nonempty := (axisCube_nonempty z hℓ).image r
  have hlb : BddBelow (Set.image r E) := ⟨0, fun t ⟨x, _, hx⟩ => hx ▸ vecEuclideanNorm_nonneg _⟩
  have hδ : 0 ≤ δ := le_csInf hne (fun t ⟨x, _, hx⟩ => hx ▸ vecEuclideanNorm_nonneg _)
  have hδ_le (x : Vec d) (hx : x ∈ E) : δ ≤ r x := csInf_le hlb ⟨x, hx, rfl⟩
  have hsum : 0 < ℓ + δ := add_pos_of_pos_of_nonneg hℓ hδ
  have hEmass := volume_axisCube_pos z hℓ
  have hEfin := volume_axisCube_ne_top z ℓ
  have hscale {a : ℝ} (ha : 0 < a) (h : ℓ + δ ≤ 2 * a) :
      a ^ s ≤ 2 ^ (-s) * (ℓ + δ) ^ s := by
    have ht : 0 < (ℓ + δ) / 2 := by positivity
    calc
      _ ≤ ((ℓ + δ) / 2) ^ s := Real.rpow_le_rpow_of_nonpos ht
        ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by linarith)) hs₀
      _ = _ := by
        rw [div_eq_mul_inv, Real.mul_rpow hsum.le (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm]
  change eLpNorm g (ENNReal.ofReal q) (normalizedVolumeOn E) ≤ _
  by_cases hnear : δ ≤ ℓ
  · have hb : E ⊆ euclideanBall y (k * ℓ) := by
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hdist⟩ :=
        exists_lt_of_csInf_lt hne (show δ < δ + ℓ by linarith)
      intro x hx
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hk hℓ)]
      have hdia := hasEuclideanDiameterLE_axisCube z hℓ.le hx hx₀
      have htri := vecEuclideanNorm_add_le (x - x₀) (x₀ - y)
      rw [sub_add_sub_cancel] at htri
      change vecEuclideanNorm (x₀ - y) < δ + ℓ at hdist
      dsimp [k]
      linarith
    have he : eLpNorm g (ENNReal.ofReal q) (volume.restrict E) ≤
        ENNReal.ofReal (A * ℓ ^ (s + (d : ℝ) / q)) := by
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hb)).trans
        ((eLpNorm_radialPower_ball hq hs (mul_pos hk hℓ) y).trans_eq ?_)
      congr 1
      rw [Real.mul_rpow hk.le hℓ.le]
      unfold A
      ring
    have hv : volume E = ENNReal.ofReal (ℓ ^ d) := by
      rw [← volume_axisCube_toReal z hℓ.le, ENNReal.ofReal_toReal hEfin]
    rw [normalizedVolumeOn,
      eLpNorm_smul_measure_of_ne_zero_of_ne_top (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top]
    change (volume E)⁻¹ ^ (1 / ENNReal.ofReal q).toReal *
      eLpNorm g (ENNReal.ofReal q) (volume.restrict E) ≤ _
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hq.le, hv]
    refine le_trans (mul_le_mul_right he _) ?_
    have hv₀ : 0 < ℓ ^ d := pow_pos hℓ _
    rw [← ENNReal.ofReal_inv_of_pos hv₀, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    apply ENNReal.ofReal_le_ofReal
    have hcancel : (ℓ ^ d)⁻¹ ^ (1 / q) * (A * ℓ ^ (s + (d : ℝ) / q)) = A * ℓ ^ s := by
      rw [Real.inv_rpow hv₀.le, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le,
        ← Real.rpow_neg hℓ.le, ← mul_left_comm, ← Real.rpow_add hℓ]
      congr 2
      ring
    rw [hcancel]
    have hbound := hscale hℓ (by linarith)
    calc
      _ ≤ A * (2 ^ (-s) * (ℓ + δ) ^ s) := mul_le_mul_of_nonneg_left hbound hA
      _ = A * 2 ^ (-s) * (ℓ + δ) ^ s := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hδ₀ : 0 < δ := hℓ.trans (lt_of_not_ge hnear)
    let μ := normalizedVolumeOn E
    have hm : μ univ = 1 := normalizedVolumeOn_apply_univ_of_pos_of_lt_top hEmass hEfin.lt_top
    have hb := eLpNorm_le_of_ae_bound (μ := μ) (p := ENNReal.ofReal q) hg.aestronglyMeasurable
      (C := δ ^ s) (by
        have hae : ∀ᵐ x ∂(volume.restrict E), x ∈ E := ae_restrict_mem hEm
        filter_upwards [Measure.ae_smul_measure hae (volume E)⁻¹] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)]
        exact Real.rpow_le_rpow_of_nonpos hδ₀ (hδ_le x hx) hs₀)
    rw [hm, ENNReal.one_rpow, one_mul] at hb
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (hscale hδ₀ (by linarith [lt_of_not_ge hnear])).trans ?_
    have h := mul_le_mul_of_nonneg_right (le_max_right A 1)
      (mul_nonneg (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (-s)) (Real.rpow_nonneg hsum.le s))
    simpa only [one_mul, mul_assoc] using h

/-- Section 9 of an earlier version, equation C.12, with the whole cube volume in the normalization.
The exponent may be any positive q with (d−2)q < d. -/
theorem eLpNorm_newtonProfile_axisCube_le (hd : 3 ≤ d) {q : ℝ} (hq : 0 < q)
    (hsub : ((d : ℝ) - 2) * q < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z y : Vec d) {ℓ a : ℝ}, 0 < ℓ → 0 ≤ a →
      eLpNorm (fun x => (a / vecEuclideanNorm (x - y)) ^ ((d : ℝ) - 2)) (ENNReal.ofReal q)
        (normalizedVolumeOn (axisCube z ℓ)) ≤
      ENNReal.ofReal (C * (a / (ℓ + euclideanDistTo y (axisCube z ℓ))) ^ ((d : ℝ) - 2)) := by
  obtain ⟨C, hC, h⟩ := cube_profile_constant hd hq hsub
  refine ⟨C, hC, fun z y ℓ a hℓ ha => ?_⟩
  have he (t : ℝ) (ht : 0 ≤ t) :
      (a / t) ^ ((d : ℝ) - 2) = a ^ ((d : ℝ) - 2) * t ^ (2 - (d : ℝ)) := by
    rw [Real.div_rpow ha ht, div_eq_mul_inv, show 2 - (d : ℝ) = -((d : ℝ) - 2) by ring,
      Real.rpow_neg ht]
  have hδ : 0 ≤ euclideanDistTo y (axisCube z ℓ) :=
    le_csInf ((axisCube_nonempty z hℓ).image _) (fun t ⟨_, _, hx⟩ =>
      hx ▸ vecEuclideanNorm_nonneg _)
  have hr : 0 ≤ a ^ ((d : ℝ) - 2) := Real.rpow_nonneg ha _
  have heq :
      (fun x : Vec d => (a / vecEuclideanNorm (x - y)) ^ ((d : ℝ) - 2)) =
        a ^ ((d : ℝ) - 2) • (fun x => vecEuclideanNorm (x - y) ^ (2 - (d : ℝ))) := by
    funext x
    exact he _ (vecEuclideanNorm_nonneg _)
  rw [heq, he _ (add_nonneg hℓ.le hδ)]
  refine eLpNorm_const_smul_le.trans ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hr]
  refine (mul_le_mul_right (h z y hℓ) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hr]
  congr 1
  ring

end

end IsotropicDrift.Foundations.NewtonGreen
