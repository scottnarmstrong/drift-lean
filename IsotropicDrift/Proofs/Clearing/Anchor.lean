/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall
import PDEFoundation.Ambient.Basis
public import IsotropicDrift.Foundations.DeRham.RayKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Foundations.GeomGram.SumDirection
import IsotropicDrift.Foundations.NewtonGreen.Mollifier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The protected segment seed window

The common normal direction and segment avoidance of Section 8 of an earlier version.
-/

public section

open Set PDE MeasureTheory IsotropicDrift.Foundations
open IsotropicDrift.Foundations.DeRham IsotropicDrift.Foundations.NewtonGreen

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Smooth nonnegative probability densities supported inside the
given ball, with a scale-invariant supremum bound. -/
private theorem exists_smooth_anchor_density (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : Vec d) {R : ℝ}, 0 < R →
      ∃ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
        tsupport ψ ⊆ euclideanBall a R ∧ (∀ x, 0 ≤ ψ x) ∧ (∫ x, ψ x) = 1 ∧
        ∀ x, |ψ x| ≤ M / R ^ d := by
  let C := radialMollifierNormalizer d * expNegInvGlue 1
  let M := (2 : ℝ) ^ d * C
  have hC : 0 ≤ C := mul_nonneg (radialMollifierNormalizer_pos d).le (expNegInvGlue.nonneg _)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro a R hR
  let S := R / 2
  have hS : 0 < S := by dsimp [S]; positivity
  let ψ : Vec d → ℝ := fun x => radialMollifier S (x - a)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (contDiff_radialMollifier d S).comp (contDiff_id.sub contDiff_const)
  have hK : IsCompact (euclideanClosedBall a S) := isCompact_euclideanClosedBall a hS.le
  have hSupp : tsupport ψ ⊆ euclideanClosedBall a S := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    have h0 : x - a ∈ euclideanBall (0 : Vec d) S := by
      rw [← support_radialMollifier_eq_ball d hS]
      exact hx
    have hn := (mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mp h0
    rw [sub_zero] at hn
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mpr hn.le
  refine ⟨ψ, hψ, hK.of_isClosed_subset isClosed_closure hSupp, ?_,
    fun x => radialMollifier_nonneg hS (x - a), ?_, ?_⟩
  · intro x hx
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR]
    exact ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp (hSupp hx)).trans_lt (by dsimp [S]; linarith)
  · unfold ψ
    rw [integral_sub_right_eq_self, integral_radialMollifier d hS]
  · intro x
    refine (radialMollifier_le hS (x - a)).trans_eq ?_
    rw [Real.rpow_neg hS.le, Real.rpow_natCast]
    change C * ((R / 2) ^ d)⁻¹ = M / R ^ d
    rw [div_pow, inv_div]
    unfold M
    ring

private theorem vecDot_smul_left (t : ℝ) (u v : Vec d) :
    vecDot (t • u) v = t * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem vecDot_add_left (a b c : Vec d) :
    vecDot (a + b) c = vecDot a c + vecDot b c := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The anchor ball at distance (6\sqrt d R) has an outward
component of at least (R) along any unit source normal satisfying
the manuscript's cosine bound. -/
private theorem anchor_vecDot_ge {z y a v n : Vec d} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (hn : vecEuclideanNorm n = 1)
    (hcos : 1 / (2 * Real.sqrt d) ≤ vecDot v n)
    (hy : y ∈ euclideanBall z R)
    (ha : a ∈ euclideanBall (z + (6 * Real.sqrt d * R) • v) R) :
    R ≤ vecDot (a - y) n := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdR
  let b := z + (6 * Real.sqrt d * R) • v
  have h₁ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp ha
  have h₂ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
  have h₃ : vecEuclideanNorm (z - y) < R := by rwa [vecEuclideanNorm_sub_comm]
  have hr₁ : -R ≤ vecDot (a - b) n := by
    have h := (neg_le_neg (abs_vecDot_le_vecEuclideanNorm_mul (a - b) n)).trans (neg_abs_le _)
    rw [hn, mul_one] at h
    exact (neg_le_neg h₁.le).trans h
  have hr₂ : -R ≤ vecDot (z - y) n := by
    have h := (neg_le_neg (abs_vecDot_le_vecEuclideanNorm_mul (z - y) n)).trans (neg_abs_le _)
    rw [hn, mul_one] at h
    exact (neg_le_neg h₃.le).trans h
  have he : a - y = (6 * Real.sqrt d * R) • v + (a - b) + (z - y) := by dsimp [b]; abel
  have hh : 3 * R ≤ (6 * Real.sqrt d * R) * vecDot v n := by
    calc
      _ = (6 * Real.sqrt d * R) * (1 / (2 * Real.sqrt d)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcos (by positivity)
  rw [he, vecDot_add_left, vecDot_add_left, vecDot_smul_left]
  linarith only [hr₁, hr₂, hh]

/-- Under the outward-normal condition, the segment from a source
point to the anchor stays strictly outside the corresponding
closed older ball, including at both endpoints. -/
private theorem anchor_segment_subset_compl_oldBall
    {z y a v p : Vec d} (hd : 0 < d) {R b : ℝ} (hR : 0 < R) (hb : 0 < b)
    (hout : b < vecEuclideanNorm (y - p))
    (hcos : 1 / (2 * Real.sqrt d) ≤ vecDot v ((vecEuclideanNorm (y - p))⁻¹ • (y - p)))
    (hy : y ∈ euclideanBall z R)
    (ha : a ∈ euclideanBall (z + (6 * Real.sqrt d * R) • v) R) :
    segment ℝ y a ⊆ (euclideanClosedBall p b)ᶜ := by
  have hr := hb.trans hout
  let n := radialDir p y
  have hyp : y ≠ p := by
    intro he
    simp [he, vecEuclideanNorm_zero_vec] at hr
  have hn : vecEuclideanNorm n = 1 := vecEuclideanNorm_radialDir hyp
  have hdot := anchor_vecDot_ge hd hR hn hcos hy ha
  rw [segment_eq_image_lineMap]
  rintro x ⟨t, ht, rfl⟩
  have h := zero_le_norm_add_sub_sub_vecDot p y (t • (a - y))
  rw [vecDot_smul_left] at h
  have hpos : 0 ≤ t * vecDot (a - y) n := mul_nonneg ht.1 (hR.le.trans hdot)
  have hnorm : vecEuclideanNorm (y - p) ≤ vecEuclideanNorm (y + t • (a - y) - p) := by
    change 0 ≤ vecEuclideanNorm (y + t • (a - y) - p) - vecEuclideanNorm (y - p) -
      t * vecDot (a - y) n at h
    linarith only [h, hpos]
  rw [AffineMap.lineMap_apply_module', add_comm]
  exact fun hx => (not_lt_of_ge ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hb.le).mp hx))
    (hout.trans_le hnorm)

private theorem exists_clearing_outward_direction {ι : Type} [Fintype ι]
    (hd : 0 < d) (p : ι → Vec d) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    {z : Vec d} {R : ℝ} (hR : 0 < R)
    (hbig : ∀ i, 10 * Real.sqrt d * R ≤ b i)
    (hclose : ∀ i, (3 / 4) * b i ≤ vecEuclideanNorm (z - p i))
    (hGram : Pairwise (fun i j =>
      |vecDot (radialDir (p i) z) (radialDir (p j) z)| ≤ 1 / (10 * (d : ℝ)))) :
    ∃ v : Vec d, vecEuclideanNorm v = 1 ∧ ∀ i y, y ∈ euclideanBall z R →
      1 / (2 * Real.sqrt d) ≤ vecDot v (radialDir (p i) y) := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
    let N (i : ι) := radialDir (p i) z
    have hz (i : ι) : 0 < vecEuclideanNorm (z - p i) :=
      (mul_pos (by norm_num) (hb i)).trans_le (hclose i)
    have hne (i : ι) : z ≠ p i := by
      intro he
      have h := hz i
      simp [he, vecEuclideanNorm_zero_vec] at h
    have hunit (i : ι) : vecEuclideanNorm (N i) = 1 := vecEuclideanNorm_radialDir (hne i)
    have hsmall : (d : ℝ) * (1 / (10 * (d : ℝ))) ≤ 1 / 10 := by field_simp; exact le_rfl
    let v := normalizedSum N
    have hv := (@le_vecDot_normalizedSum_of_dim d ι _ ⟨i₀⟩ N hunit _ _ (by positivity) hGram hsmall
      (by norm_num)).2.1
    refine ⟨v, hv, fun i y hy => ?_⟩
    have hdif := vecEuclideanNorm_radialDir_add_sub_le (hne i) (y - z)
    rw [show z + (y - z) = y by abel] at hdif
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
    have hdist : vecEuclideanNorm (radialDir (p i) y - N i) ≤ (3 / 10) / Real.sqrt d := by
      apply hdif.trans
      apply (div_le_div_iff₀ (hz i) hs).mpr
      have hRnorm := mul_le_mul_of_nonneg_right hy'.le hs.le
      rw [mul_comm R] at hRnorm
      have hSR := mul_nonneg hs.le hR.le
      have hl := mul_le_mul_of_nonneg_left (hbig i) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      linarith only [hl, hRnorm, hclose i, hSR]
    have hCo := @le_vecDot_normalizedSum_eightyFive d ι _ ⟨i₀⟩ N hunit _ (by positivity) hGram hsmall i
    rw [vecDot_comm] at hCo
    have hDot := (abs_vecDot_le_vecEuclideanNorm_mul v (radialDir (p i) y - N i))
    change vecEuclideanNorm v = 1 at hv
    rw [hv, one_mul, show vecDot v (radialDir (p i) y - N i) =
        vecDot v (radialDir (p i) y) - vecDot v (N i) by
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]] at hDot
    have hL := (abs_le.mp hDot).1
    have he : 1 / (2 * Real.sqrt d) ≤ (85 / 100) / Real.sqrt d - (3 / 10) / Real.sqrt d := by
      rw [← sub_div, ← div_div]
      exact div_le_div_of_nonneg_right (by norm_num) hs.le
    linarith only [hdist, hCo, hL, he]
  · exact ⟨basisVec ⟨0, hd⟩, vecEuclideanNorm_basisVec _, fun i => (hι ⟨i⟩).elim⟩

/-- The old walls relevant to the seed are represented by the finite
observed list. Its true radial normals give the source anchor, and every
source-to-anchor segment stays in the protected observation window. -/
theorem exists_clearing_protected_anchor (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι], ∀ (p : ι → Vec d) (b : ι → ℝ) (_hb : ∀ i, 0 < b i)
      (z : Vec d) (R : ℝ), 0 < R →
      (∀ i, 10 * Real.sqrt d * R ≤ b i) →
      (∀ i, (3 / 4) * b i ≤ vecEuclideanNorm (z - p i)) →
      Pairwise (fun i j =>
        |vecDot ((vecEuclideanNorm (z - p i))⁻¹ • (z - p i))
          ((vecEuclideanNorm (z - p j))⁻¹ • (z - p j))| ≤ 1 / (10 * (d : ℝ))) →
      ∀ (E O : Set (Vec d)),
        O ∩ euclideanBall z (8 * Real.sqrt d * R) ⊆ ⋃ i, euclideanClosedBall (p i) (b i) →
        Disjoint E (⋃ i, euclideanClosedBall (p i) (b i)) →
        ∃ (v : Vec d) (ψ : Vec d → ℝ),
          vecEuclideanNorm v = 1 ∧ ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ⊆ euclideanBall (z + (6 * Real.sqrt d * R) • v) R ∧
          (∀ x, 0 ≤ ψ x) ∧ (∫ x, ψ x) = 1 ∧ (∀ x, |ψ x| ≤ C / R ^ d) ∧
          (∀ y ∈ euclideanBall z R ∩ E, ∀ a ∈ Function.support ψ,
            Disjoint (segment ℝ y a) O) ∧
          segmentRegion (tsupport ψ) (closure (euclideanBall z R ∩ E)) ⊆
            euclideanBall z (8 * Real.sqrt d * R) := by
  obtain ⟨C, hC, hψ⟩ := exists_smooth_anchor_density d
  refine ⟨C, hC, ?_⟩
  intro ι inst p b hb z R hR hlarge hclose hgram E O hO hE
  obtain ⟨v, hv, hcos⟩ := exists_clearing_outward_direction hd p b hb hR hlarge hclose hgram
  let a₀ := z + (6 * Real.sqrt d * R) • v
  obtain ⟨ψ, hs, hc, hp, hnonneg, hone, hbound⟩ := hψ a₀ hR
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hS : 1 ≤ Real.sqrt (d : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd₁
  have hSR : R ≤ Real.sqrt (d : ℝ) * R := le_mul_of_one_le_left hR.le hS
  let W := euclideanBall z (8 * Real.sqrt d * R)
  have hW : Convex ℝ W := convex_euclideanBall _ _
  have hWP : 0 < 8 * Real.sqrt (d : ℝ) * R := by positivity
  have hyW : closure (euclideanBall z R ∩ E) ⊆ W := by
    apply ((closure_mono inter_subset_left).trans
      (closure_minimal (euclideanBall_subset_euclideanClosedBall z R) (isClosed_euclideanClosedBall _ _))).trans
    exact euclideanClosedBall_subset_euclideanBall hR.le (by nlinarith only [hSR, hR])
  have haW : tsupport ψ ⊆ W := by
    intro x hx
    have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp (hp hx)
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hWP).mpr
    have htri := vecEuclideanNorm_add_le (x - a₀) (a₀ - z)
    rw [sub_add_sub_cancel] at htri
    have hA : a₀ - z = (6 * Real.sqrt d * R) • v := by dsimp only [a₀]; abel
    rw [hA, vecEuclideanNorm_smul, hv, mul_one, abs_of_nonneg (by positivity)] at htri
    linarith only [h, htri, hSR, hR]
  refine ⟨v, ψ, hv, hs, hc, hp, hnonneg, hone, hbound, ?_, ?_⟩
  · rintro y ⟨hyB, hyE⟩ a ha
    apply Set.disjoint_left.mpr
    intro x hx hxO
    have hsegW := hW.segment_subset (hyW (subset_closure ⟨hyB, hyE⟩)) (haW (subset_tsupport _ ha)) hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hO ⟨hxO, hsegW⟩)
    have hOut : b i < vecEuclideanNorm (y - p i) := by
      apply lt_of_not_ge
      intro h
      exact Set.disjoint_left.mp hE hyE (mem_iUnion.mpr
        ⟨i, (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hb i).le).mpr h⟩)
    exact (anchor_segment_subset_compl_oldBall hd hR (hb i) hOut
      (hcos i y hyB) hyB (hp (subset_tsupport _ ha)) hx) hi
  · rintro x ⟨a, ha, y, hy, hx⟩
    exact hW.segment_subset (haW ha) (hyW hy) hx

end IsotropicDrift.Construction
