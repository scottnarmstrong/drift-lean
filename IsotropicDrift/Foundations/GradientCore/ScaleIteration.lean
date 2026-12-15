/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.EnergyScale
import IsotropicDrift.Foundations.GradientCore.ObstructedScales
import IsotropicDrift.Foundations.GradientCore.SparseScales

/-! # The geometric iteration for the homogeneous part -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem geometric_stop {ψ r q : ℝ} (hψ₁ : ψ < 1)
    (hr : 0 < r) (hq : 0 < q) (hqr : q ≤ r) :
    ∃ m : ℕ, ψ ^ (m + 1) * r < q ∧ q ≤ ψ ^ m * r := by
  classical
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hq hr) hψ₁
  have hE : ∃ j : ℕ, ψ ^ j * r < q := ⟨k, (lt_div_iff₀ hr).1 hk⟩
  have hk₀ : Nat.find hE ≠ 0 := by
    intro he
    have hlt := Nat.find_spec hE
    rw [he, pow_zero, one_mul] at hlt
    exact hlt.not_ge hqr
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
  refine ⟨m, ?_, ?_⟩
  · have hh := Nat.find_spec hE
    rw [hm] at hh
    exact hh
  · exact le_of_not_gt (Nat.find_min hE (hm ▸ Nat.lt_succ_self m))

private theorem centered_scale_bound {x : Vec d} {r s t : ℝ} (ht : 0 < t)
    (hts : t ≤ s) (hsr : s ≤ r) {f : Vec d → Vec d}
    (hf : MemVectorL2On (eBall x (4 * r)) f) :
    Real.sqrt (ballEnergy f x (4 * t)).toReal ≤
      (s / t) ^ ((d : ℝ) / 2) * Real.sqrt (ballEnergy f x (4 * s)).toReal := by
  have hst : s / t * (4 * t) = 4 * s := by
    rw [mul_comm (4 : ℝ) t, ← mul_assoc, div_mul_cancel₀ _ ht.ne', mul_comm s 4]
  have hc := div_pos (ht.trans_le hts) ht
  have hsub : eBall x (4 * t) ⊆ eBall x (s / t * (4 * t)) := by
    rw [hst]
    intro y hy
    exact (show vecEuclideanNorm (y - x) < 4 * t from hy).trans_le
      (mul_le_mul_of_nonneg_left hts (by norm_num))
  have hμ : volume.restrict (eBall x (4 * s)) ≤ volume.restrict (eBall x (4 * r)) := by
    apply Measure.restrict_mono _ le_rfl
    intro y hy
    exact (show vecEuclideanNorm (y - x) < 4 * s from hy).trans_le
      (mul_le_mul_of_nonneg_left hsr (by norm_num))
  have hlocal : MemVectorL2On (eBall x (s / t * (4 * t))) f := by
    rw [hst]
    exact fun i => (hf i).mono_measure hμ
  simpa only [hst] using sqrt_energy_le_dilate (by positivity : 0 < 4 * t) hc hsub hlocal

private theorem centered_scale_bound_of_ratio {x : Vec d} {r s t ψ : ℝ} (hψ : 0 < ψ)
    (ht : 0 < t) (hts : t ≤ s) (hsr : s ≤ r) (hψs : ψ * s ≤ t) {f : Vec d → Vec d}
    (hf : MemVectorL2On (eBall x (4 * r)) f) :
    Real.sqrt (ballEnergy f x (4 * t)).toReal ≤
      ψ ^ (-(d : ℝ) / 2) * Real.sqrt (ballEnergy f x (4 * s)).toReal := by
  have hratio : s / t ≤ ψ⁻¹ := by
    rw [div_le_iff₀ ht, inv_mul_eq_div, le_div_iff₀ hψ, mul_comm s ψ]
    exact hψs
  have hpow := Real.rpow_le_rpow (div_nonneg (ht.trans_le hts).le ht.le) hratio
    (show 0 ≤ (d : ℝ) / 2 by positivity)
  rw [Real.inv_rpow hψ.le, ← Real.rpow_neg hψ.le, ← neg_div] at hpow
  exact (centered_scale_bound ht hts hsr hf).trans
    (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))

/-- The homogeneous iteration e.grad.iter through partial and obstructed
scales (Section 8). The input field is f_h. The comparison
fields and their local bounds are those supplied by e.grad.harm at η = 1/K. -/
theorem iterate_homogeneous_scales {ι : Type*} (I : Finset ι) (c : ι → Vec d)
    (a : ι → ℝ) (k : ι → ℕ) (x : Vec d) {ψ ν r q u₀ K ρ g Cₕ Φ : ℝ}
    (hψ : 0 < ψ) (hψ₁ : ψ ≤ 1 / 8) (hν : 0 ≤ ν) (hu : 0 < u₀)
    (hq : u₀ ≤ q) (hqr : q ≤ r) (hl : (obstacleCutoff I c a x : ℝ) ≤ q)
    (hK : 1 ≤ K) (hg : 0 ≤ g)
    (hρ : 2 * K + 1 ≤ ρ) (hgap : g * (500 * r) ≤ u₀ / K)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, k i < k j → a i ≤ g * a j)
    (hsame : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → k i = k j →
      ρ * (a i + a j) ≤ vecEuclideanNorm (c i - c j))
    (hCₕ : 0 ≤ Cₕ) (hconstant : Cₕ + (3 / (10 * ψ)) ^ ((d : ℝ) / 2) * Φ ≤ ψ ^ (-ν))
    (f : Vec d → Vec d) (hf : MemVectorL2On (eBall x (4 * r)) f) :
    let e := fun s : ℝ => Real.sqrt (ballEnergy f x (4 * s)).toReal
    let J := 1 + Real.log (500 * K) / |Real.log ψ|
    (∀ s : ℝ, q ≤ s → s ≤ r →
      (∀ i ∈ I, (eBall (c i) (a i) ∩ eBall x (2 * s)).Nonempty → a i ≤ s / K) →
      ∃ L : Vec d → Vec d,
        AEStronglyMeasurable L (volume.restrict (eBall x (6 * s / 5))) ∧
        (∀ y ∈ eBall x (6 * s / 5), vecEuclideanNorm (L y) ≤ Cₕ * e s) ∧
        Real.sqrt (ballEnergy (fun y => f y - L y) x (6 * s / 5)).toReal ≤ Φ * e s) →
    e q ≤ ψ ^ (-(J + 1) * d / 2) * (r / u₀) ^ ν * e r := by
  classical
  dsimp only
  intro hcompare
  let e := fun s : ℝ => Real.sqrt (ballEnergy f x (4 * s)).toReal
  let J := 1 + Real.log (500 * K) / |Real.log ψ|
  have hq₀ := hu.trans_le hq
  have hr := hq₀.trans_le hqr
  have hψlt : ψ < 1 := hψ₁.trans_lt (by norm_num)
  obtain ⟨m, hm₁, hm₂⟩ := geometric_stop hψlt hr hq₀ hqr
  let s := fun j : ℕ => ψ ^ j * r
  let bad := fun j : ℕ => ∃ i ∈ I, s j / K < a i ∧
    (eBall (c i) (a i) ∩ eBall x (2 * s j)).Nonempty
  have hsq (j : ℕ) (hj : j ≤ m) : q ≤ s j :=
    hm₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hψ.le hψlt.le hj) hr.le)
  have hsr (j : ℕ) : s j ≤ r :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ hψ.le hψlt.le) hr.le).trans_eq (one_mul r)
  have hsc (j : ℕ) : s (j + 1) = ψ * s j := by dsimp only [s]; rw [pow_succ]; ring
  have hn := obstructed_scale_count I c a k x hψ hψlt hr hK hu hg hρ hgap hcross hsame
    ((Finset.range m).filter bad) (by
      intro j hj
      obtain ⟨hj', hb⟩ := Finset.mem_filter.mp hj
      have hqj := hsq j (Nat.le_of_lt (Finset.mem_range.mp hj'))
      exact ⟨hq.trans hqj, hl.trans hqj, hb⟩)
  have hstep (j : ℕ) (hj : j < m) :
      e (s (j + 1)) ≤ (if bad j then ψ ^ (-(d : ℝ) / 2) else ψ ^ (-ν)) * e (s j) := by
    have hqj := hsq j hj.le
    have hs := hq₀.trans_le hqj
    rw [hsc]
    by_cases hb : bad j
    · rw [ite_eq_left hb]
      exact centered_scale_bound_of_ratio hψ (mul_pos hψ hs)
        (mul_le_of_le_one_left hs.le hψlt.le) (hsr j) le_rfl hf
    · rw [ite_eq_right hb]
      have hsmall (i : ι) (hi : i ∈ I)
          (hmeet : (eBall (c i) (a i) ∩ eBall x (2 * s j)).Nonempty) : a i ≤ s j / K :=
        le_of_not_gt (fun h => hb ⟨i, hi, h, hmeet⟩)
      obtain ⟨L, hL, hsup, herr⟩ := hcompare (s j) hqj (hsr j) hsmall
      let c' : ℝ := 3 / (10 * ψ)
      have hc : 0 < c' := by dsimp [c']; positivity
      have hrad : c' * (4 * (ψ * s j)) = 6 * s j / 5 := by
        dsimp only [c']
        field_simp [hψ.ne']
        ring
      have hsub : eBall x (4 * (ψ * s j)) ⊆ eBall x (c' * (4 * (ψ * s j))) := by
        rw [hrad]
        intro y hy
        have hle := mul_le_mul_of_nonneg_right hψ₁ hs.le
        exact (show vecEuclideanNorm (y - x) < 4 * (ψ * s j) from hy).trans_le
          (by linarith only [hle, hs])
      have hf' : MemVectorL2On (eBall x (c' * (4 * (ψ * s j)))) f := by
        rw [hrad]
        intro i
        apply (hf i).mono_measure (Measure.restrict_mono _ le_rfl)
        intro y hy
        exact (show vecEuclideanNorm (y - x) < 6 * s j / 5 from hy).trans_le
          (by linarith only [hsr j, hs])
      have hval := sqrt_energy_le_of_comparison (by positivity : 0 < 4 * (ψ * s j)) hc
        (mul_nonneg hCₕ (Real.sqrt_nonneg _)) hsub hf' (by rwa [hrad]) (by rwa [hrad])
      rw [hrad] at hval
      calc
        _ ≤ Cₕ * e (s j) + c' ^ ((d : ℝ) / 2) *
            Real.sqrt (ballEnergy (fun y => f y - L y) x (6 * s j / 5)).toReal := hval
        _ ≤ Cₕ * e (s j) + c' ^ ((d : ℝ) / 2) * (Φ * e (s j)) := by
          exact add_le_add_right (mul_le_mul_of_nonneg_left herr (Real.rpow_nonneg hc.le _)) _
        _ = (Cₕ + c' ^ ((d : ℝ) / 2) * Φ) * e (s j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hconstant (Real.sqrt_nonneg _)
  have hpartial : e q ≤ ψ ^ (-(d : ℝ) / 2) * e (s m) := by
    apply centered_scale_bound_of_ratio hψ hq₀ hm₂ (hsr m) _ hf
    change s (m + 1) < q at hm₁
    rw [hsc] at hm₁
    exact hm₁.le
  have he : e (s 0) ≥ 0 := Real.sqrt_nonneg _
  have h := scale_error_le d hψ hψlt.le hν hu m (hq.trans hm₂) bad hn
    (fun j => e (s j)) (e q) he hstep hpartial
  simpa only [s, pow_zero, one_mul, e] using h

end IsotropicDrift.Foundations.GradientCore

end
