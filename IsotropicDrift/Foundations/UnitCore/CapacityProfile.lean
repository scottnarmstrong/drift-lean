/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.UnitCore.BallPotential
import IsotropicDrift.Foundations.UnitCore.CapacityHierarchy
import IsotropicDrift.Foundations.UnitCore.ConductorUniqueness

/-!
# Uniform local estimates for fixed conductor potentials

The potential in Section 13, is fixed before the observation
point. Its local essential bounds follow from the far-field estimate
of the paper and from the range bound near its conductor.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open Construction RoughDrift

private theorem norm_triangle {d : ℕ} (a b c : Vec d) :
    vecEuclideanNorm (a - c) ≤ vecEuclideanNorm (a - b) + vecEuclideanNorm (b - c) := by
  rw [← sub_add_sub_cancel a b c]
  exact vecEuclideanNorm_add_le _ _

/-- A single conductor potential has local caps at every observation
point. The profile scale may differ from its padded radius by a factor
of up to four, which is absorbed into the dimensional constant. -/
theorem exists_ball_potential_with_local_caps (d : ℕ) (hd : 3 ≤ d) (Λ CH : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun _ _ S =>
    ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ (z c : Vec d) (R ℓ b : ℝ), 0 < R → 0 < ℓ → 0 < b → ℓ ≤ 4 * b →
      let W := euclideanBall z (2 * R)
      let B := euclideanBall z (8 * R)
      let G := euclideanClosedBall c ℓ
      G ⊆ W →
    ∀ Ω ⊆ W, euclideanBall c (1.14 * ℓ) \ G ⊆ Ω →
      (∀ β ∈ H, (closedEBall β.center (2.10 * β.radius) ∩
        (euclideanBall c (1.14 * ℓ) \ G)).Nonempty → 2.10 * β.radius ≤ 0.0001 * ℓ) →
    ∀ K : Set (Vec d), MeasurableSet K → ballUnion 2.10 H ⊆ K → K ⊆ ballUnion 2.6 H →
      (∀ w : H1Function (univ : Set (Vec d)),
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Kᶜ)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Kᶜ)).toReal) →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ → IsBoundedCoercive a B κ M →
      (∀ᵐ x ∂volumeOn B, x ∉ ballUnion 2.10 H → ∀ ξ : Vec d,
        (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
    ∀ X ⊆ W, (∀ x ∈ X, x ≠ c) →
      (∀ x ∈ X, let D := vecEuclideanNorm (x - c); 5 * ℓ ≤ D →
        let V := euclideanBall x (0.8 * D)
        let T := euclideanBall x (0.2 * D)
        (∀ β ∈ H, (eBall β.center (3 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.0001 * D) ∧
        ∀ h : H1Function V, IsWeakDivergenceFormHarmonicOn a V h →
          (∀ᵐ y ∂volumeOn V, 0 < h y) →
          ∃ lo hi, hi - lo ≤ CH ∧ ∀ᵐ y ∂volumeOn T, Real.log (h y) ∈ Icc lo hi) →
    ∃ p : H10Function B,
      (∀ᵐ y ∂volumeOn G, p y = 1) ∧
      (∀ v : H10Function B, (∀ᵐ y ∂volumeOn G, v y = 0) →
        ∫ y in B, vecDot (matVecMul (a y) (p.grad y)) (v.grad y) = 0) ∧
      (∀ᵐ y ∂volumeOn B, p y ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ X, ∀ᵐ y ∂volumeOn (euclideanBall x (0.2 * vecEuclideanNorm (x - c))),
        p y ≤ C * min 1 (b / vecEuclideanNorm (x - c)) ^ (d - 2) := by
  obtain ⟨C₀, hC₀, hdecay⟩ := capacitary_decay_of_hierarchy d hd Λ CH
  let C := (C₀ + 1) * 20 ^ (d - 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  unfold ForHierarchyScales EventuallyDim EventuallyScales at *
  filter_upwards [hdecay] with γ hdecay
  filter_upwards [hdecay] with c₁ hdecay
  filter_upwards [hdecay] with sep hdecay
  filter_upwards [hdecay] with shell hdecay
  filter_upwards [hdecay] with drift hdecay
  filter_upwards [hdecay] with cap hdecay
  filter_upwards [hdecay] with dep hdecay
  filter_upwards [hdecay] with ε hdecay
  intro K₀ hγ hc hsep hshell hε I hdrift hcap hdep α hα hαd
  have hdecay' := hdecay K₀ hγ hc hsep hshell hε I hdrift hcap hdep α hα hαd
  filter_upwards [hdecay'] with m hdecay'
  filter_upwards [hdecay'] with η hdecay'
  intro S hS n H hH z c R ℓ b hR hℓ hb hℓb W B G hGW Ω hΩW hcollar hsmall
    K hK hK₁ hK₂ hSob a κ M hκ ha hsharp X hXW hXc hfar
  have h2R : 0 < 2 * R := by positivity
  have h8R : 0 < 8 * R := by positivity
  have hWB : W ⊆ B := euclideanBall_mono h2R.le (by linarith only [hR])
  have hGB := hGW.trans hWB
  have hcover : euclideanBall c (1.14 * ℓ) ⊆ B := by
    intro y hy
    by_cases h : y ∈ G
    · exact hGB h
    · exact hWB (hΩW (hcollar ⟨hy, h⟩))
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hBb : Bornology.IsBounded B := Metric.isBounded_ball.subset (euclideanBall_subset_supBall h8R)
  obtain ⟨p, hp, hpeq, hprange⟩ := exists_ball_conductor_potential hd hB hBb c hℓ hcover a hκ ha
  refine ⟨p, hp, hpeq, hprange, ?_⟩
  intro x hx
  let D := vecEuclideanNorm (x - c)
  let T := euclideanBall x (0.2 * D)
  change ∀ᵐ y ∂volumeOn T, p y ≤ C * min 1 (b / D) ^ (d - 2)
  have hD : 0 < D := lt_of_le_of_ne (vecEuclideanNorm_nonneg _) (fun h =>
    hXc x hx (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp h.symm)))
  have hcx := (mem_euclideanBall_iff_vecEuclideanNorm_lt h2R).mp (hXW hx)
  have hcG : c ∈ G := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hℓ.le).mpr (by
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hℓ.le)
  have hcc := (mem_euclideanBall_iff_vecEuclideanNorm_lt h2R).mp (hGW hcG)
  have hDR : D ≤ 4 * R := by
    have ht := norm_triangle x z c
    rw [vecEuclideanNorm_sub_comm z c] at ht
    linarith only [ht, hcx, hcc]
  have hTB : T ⊆ B := by
    intro y hy
    have hyx := (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (show 0 < 0.2 * D by positivity)).mp hy
    have ht := norm_triangle y x z
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt h8R).mpr
      (by linarith only [ht, hyx, hcx, hDR, hR])
  have hTrange : ∀ᵐ y ∂volumeOn T, p y ∈ Icc (0 : ℝ) 1 := ae_mono (Measure.restrict_mono_set volume hTB) hprange
  have hscale : 0 ≤ min 1 (b / D) := le_min zero_le_one (div_nonneg hb.le hD.le)
  by_cases hreach : 5 * ℓ ≤ D
  · obtain ⟨hsmall', hHarnack⟩ := hfar x hx hreach
    obtain ⟨q, hq, hqeq, _, hqcap⟩ :=
      hdecay' S hS n H hH z c x R ℓ hR hℓ hGW (hXW hx) hreach Ω hΩW hcollar hsmall
        hsmall' K hK hK₁ hK₂ hSob a κ M hκ ha hsharp hHarnack
    have heq := (conductor_potential_ae_eq hd hB hκ ha p q hp hq hpeq hqeq).1
    have hess : essSup p.toFun (volumeOn T) ≤ C₀ * (ℓ / D) ^ (d - 2) := by
      rw [essSup_congr_ae (ae_mono (Measure.restrict_mono_set volume hTB) heq)]
      exact hqcap
    have hab : ℓ / D ≤ 20 * min 1 (b / D) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 20), mul_one]
      refine le_min ((div_le_iff₀ hD).mpr (by linarith only [hreach, hD])) ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hℓb, hb]) hD.le
    have hpow := pow_le_pow_left₀ (div_nonneg hℓ.le hD.le) hab (d - 2)
    rw [mul_pow] at hpow
    have hbound : C₀ * (ℓ / D) ^ (d - 2) ≤ C * min 1 (b / D) ^ (d - 2) := by
      have ht : C₀ * 20 ^ (d - 2) ≤ C := by
        dsimp [C]
        gcongr
        linarith only
      exact (mul_le_mul_of_nonneg_left hpow hC₀).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht (pow_nonneg hscale _))
    have hbounded : IsBoundedUnder (· ≤ ·) (ae (volumeOn T)) p.toFun := ⟨1, hTrange.mono fun _ h => h.2⟩
    filter_upwards [ae_le_essSup hbounded] with y hy
    exact hy.trans (hess.trans hbound)
  · have hDb : D ≤ 20 * b := by linarith only [not_le.mp hreach, hℓb]
    have hcap : 1 ≤ 20 * min 1 (b / D) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 20), mul_one, ← mul_div_assoc]
      exact le_min (by norm_num) ((one_le_div hD).mpr hDb)
    have hone : 1 ≤ (20 * min 1 (b / D)) ^ (d - 2) := one_le_pow₀ hcap
    rw [mul_pow] at hone
    have hbound : 1 ≤ C * min 1 (b / D) ^ (d - 2) := by
      apply hone.trans
      have hcoef : (20 : ℝ) ^ (d - 2) ≤ C := by
        dsimp [C]
        calc
          _ = 1 * 20 ^ (d - 2) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) (by positivity)
      exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg hscale _)
    exact hTrange.mono fun _ h => h.2.trans hbound

end IsotropicDrift.Foundations.UnitCore
