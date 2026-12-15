/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.UnitCore.CapacityProfile
import IsotropicDrift.Foundations.UnitCore.ProfileComparison
import IsotropicDrift.Foundations.UnitCore.ProfileReadout

/-!
# Application of the capacitary comparison

The maximum-principle step at Section 13. The geometric
conditions are the collar and observation conditions of the paper for the
padded conductors, discharged using (c), (d), and (T3).
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open Construction RoughDrift

/-- The pointwise profile estimate, from the homogeneous split, the
forced cap of the paper, and the local zero-drift Harnack band in the
observation region (Section 4). -/
theorem exists_pointwise_repair_profile (d : ℕ) (hd : 3 ≤ d) (Λ CH : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun _ _ S =>
    ∀ n (old : Set (Label d)), IsAdmissibleHierarchy S n old →
    ∀ (z : Vec d) (R r τ H₀ : ℝ), 0 < R → 1 ≤ r → 0 ≤ τ → 2 ≤ H₀ →
    ∀ (N J : ℕ), 0 < N →
    ∀ (y : Fin N → Vec d) (ρ : Fin N → ℝ) (c : Fin J → Vec d) (hat : Fin J → ℝ),
      (∀ i, 0 < ρ i) → (∀ j, 0 < hat j) →
      let W := euclideanBall z (2 * R)
      let B := euclideanBall z (8 * R)
      let H := ⋃ i, euclideanClosedBall (y i) (3.5 * ρ i)
      let G := ⋃ j, euclideanClosedBall (c j) (4 * hat j)
      let Ω := W \ H
      let P := fun i => euclideanClosedBall (y i) (3.501 * ρ i)
      let Q := fun j => euclideanClosedBall (c j) (4.01 * hat j)
      H ⊆ G → (∀ i, P i ⊆ W) → (∀ j, Q j ⊆ W) →
      (∀ i, euclideanBall (y i) (1.14 * (3.501 * ρ i)) \ P i ⊆ Ω) →
      (∀ j, euclideanBall (c j) (1.14 * (4.01 * hat j)) \ Q j ⊆ Ω) →
      (∀ i, ∀ β ∈ old, (closedEBall β.center (2.10 * β.radius) ∩
        (euclideanBall (y i) (1.14 * (3.501 * ρ i)) \ P i)).Nonempty →
        2.10 * β.radius ≤ 0.0001 * (3.501 * ρ i)) →
      (∀ j, ∀ β ∈ old, (closedEBall β.center (2.10 * β.radius) ∩
        (euclideanBall (c j) (1.14 * (4.01 * hat j)) \ Q j)).Nonempty →
        2.10 * β.radius ≤ 0.0001 * (4.01 * hat j)) →
    ∀ X ⊆ Ω, (∀ x ∈ X, ∀ j, x ≠ c j) →
      (∀ x ∈ X, ∀ i, ∀ β ∈ old, β.radius ≤ 0.0001 * vecEuclideanNorm (x - y i)) →
      (∀ x ∈ X, ∀ j, 5 * (4.01 * hat j) ≤ vecEuclideanNorm (x - c j) →
        ∀ β ∈ old, β.radius ≤ 0.0001 * vecEuclideanNorm (x - c j)) →
    ∀ K : Set (Vec d), MeasurableSet K → ballUnion 2.10 old ⊆ K → K ⊆ ballUnion 2.6 old →
      (∀ w : H1Function (univ : Set (Vec d)),
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Kᶜ)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Kᶜ)).toReal) →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ → IsBoundedCoercive a B κ M →
      (∀ᵐ x ∂volumeOn B, x ∉ ballUnion 2.10 old → ∀ ξ : Vec d,
        (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
      (∀ x ∈ X, ∀ D : ℝ, 0 < D → D ≤ 4 * R →
        let V := euclideanBall x (0.8 * D)
        (∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.0004 * D) →
        ∀ h : H1Function V, IsWeakDivergenceFormHarmonicOn a V h →
          (∀ᵐ w ∂volumeOn V, 0 < h w) →
          ∃ lo hi, hi - lo ≤ CH ∧
            ∀ᵐ w ∂volumeOn (euclideanBall x (0.2 * D)), Real.log (h w) ∈ Icc lo hi) →
    ∀ F : Vec d → Vec d, (∀ᵐ x ∂volumeOn (W \ G), F x = 0) →
    ∀ u : H1Function W, MemH10 W (fun x => u x - 1) → ContinuousOn u.toFun W →
      (∀ᵐ x ∂volumeOn Ω, u x ∈ Icc (0 : ℝ) (H₀ ^ N)) →
      (∀ (hΩ : IsOpen Ω), IsWeakDivergenceFormH10SolutionOn a Ω (u.restrict hΩ sdiff_subset) 0 F) →
    ∀ v : H10Function Ω, IsWeakDivergenceFormH10SolutionOn a Ω v.toH1Function 0 F →
      (∀ᵐ x ∂volumeOn Ω, |v x| ≤ r ^ (-(2.60 * τ))) →
    ∀ x ∈ X,
      |u x - 1| ≤ C * (H₀ ^ N * (∑ i, (ρ i / vecEuclideanNorm (x - y i)) ^ (d - 2)) +
        r ^ (-(2.05 * τ)) * (∑ j, (min 1 (4 * hat j / vecEuclideanNorm (x - c j))) ^ (d - 2))) := by
  obtain ⟨C, hC, hpot⟩ := exists_ball_potential_with_local_caps d hd Λ CH
  refine ⟨C, hC, ?_⟩
  unfold ForHierarchyScales EventuallyDim EventuallyScales at *
  filter_upwards [hpot] with γ hpot
  filter_upwards [hpot] with c₁ hpot
  filter_upwards [hpot] with sep hpot
  filter_upwards [hpot] with shell hpot
  filter_upwards [hpot] with drift hpot
  filter_upwards [hpot] with cap hpot
  filter_upwards [hpot] with dep hpot
  filter_upwards [hpot] with ε hpot
  intro K₀ hγ hc hsep hshell hε I hdrift hcap hdep α hα hαd
  have hpot' := hpot K₀ hγ hc hsep hshell hε I hdrift hcap hdep α hα hαd
  filter_upwards [hpot'] with m hpot'
  filter_upwards [hpot'] with η hpot'
  intro S hS n old hold z R r τ H₀ hR hr hτ hH₀ N J hN y ρ c hat hρ hhat W B H G Ω P Q
    hHG hPW hQW hPcol hQcol hPsmall hQsmall X hXΩ hXj hPi hQj K hK hK₁ hK₂ hSob
    a κ M hκ ha hsharp hHarnack F hF u htrace hcont huRange hu v hv hvRange
  classical
  have hW : IsOpen W := isOpen_euclideanBall _ _
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hBb : Bornology.IsBounded B :=
    Metric.isBounded_ball.subset (euclideanBall_subset_supBall (by positivity))
  have hWB : W ⊆ B := euclideanBall_mono (by positivity) (by linarith only [hR])
  have hH : IsCompact H := isCompact_iUnion fun i =>
    isCompact_euclideanClosedBall _ (mul_nonneg (by norm_num) (hρ i).le)
  have hG : IsCompact G := isCompact_iUnion fun j =>
    isCompact_euclideanClosedBall _ (mul_nonneg (by norm_num) (hhat j).le)
  have hΩ : IsOpen Ω := hW.sdiff hH.isClosed
  have hXW : X ⊆ W := hXΩ.trans sdiff_subset
  have horigin (i : Fin N) : y i ∈ H := by
    apply mem_iUnion.mpr
    refine ⟨i, (mem_euclideanClosedBall_iff_vecEuclideanNorm_le
      (mul_nonneg (by norm_num) (hρ i).le)).mpr ?_⟩
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg (by norm_num) (hρ i).le
  have distBound {o x : Vec d} (ho : o ∈ W) (hx : x ∈ X) :
      vecEuclideanNorm (x - o) ≤ 4 * R := by
    have hρR : 0 < 2 * R := by positivity
    have h₁ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hρR).mp ho
    have h₂ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hρR).mp (hXW hx)
    have htri := vecEuclideanNorm_add_le (x - z) (z - o)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm z o] at htri
    linarith only [h₁, h₂, htri]
  have localBand {o x : Vec d} (ho : o ∈ W) (hx : x ∈ X) {ℓ : ℝ}
      (hℓ : 0 < ℓ) (hfar : 5 * ℓ ≤ vecEuclideanNorm (x - o))
      (hsmall : ∀ β ∈ old, β.radius ≤ 0.0001 * vecEuclideanNorm (x - o)) :
      let D := vecEuclideanNorm (x - o)
      let V := euclideanBall x (0.8 * D)
      let T := euclideanBall x (0.2 * D)
      (∀ β ∈ old, (eBall β.center (3 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.0001 * D) ∧
      ∀ h : H1Function V, IsWeakDivergenceFormHarmonicOn a V h →
        (∀ᵐ w ∂volumeOn V, 0 < h w) →
        ∃ lo hi, hi - lo ≤ CH ∧ ∀ᵐ w ∂volumeOn T, Real.log (h w) ∈ Icc lo hi := by
    dsimp only
    have hD : 0 < vecEuclideanNorm (x - o) := (mul_pos (by norm_num) hℓ).trans_le hfar
    refine ⟨fun β hβ _ => hsmall β hβ, hHarnack x hx _ hD (distBound ho hx) ?_⟩
    intro β hβ _
    exact (hsmall β hβ).trans (by linarith only [hD])
  have hP (i : Fin N) := hpot' S hS n old hold z (y i) R (3.501 * ρ i) (ρ i)
    hR (mul_pos (by norm_num) (hρ i)) (hρ i) (by linarith only [hρ i])
    (hPW i) Ω sdiff_subset (hPcol i) (hPsmall i) K hK hK₁ hK₂ hSob a κ M hκ ha hsharp
    X hXW (fun x hx he => (hXΩ hx).2 (he ▸ horigin i))
    (fun x hx hfar => localBand (hPW i (by
      apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le
        (mul_nonneg (by norm_num) (hρ i).le)).mpr
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (by norm_num) (hρ i).le)) hx (mul_pos (by norm_num) (hρ i)) hfar (hPi x hx i))
  have hQ (j : Fin J) := hpot' S hS n old hold z (c j) R (4.01 * hat j) (4 * hat j)
    hR (mul_pos (by norm_num) (hhat j)) (mul_pos (by norm_num) (hhat j))
    (by linarith only [hhat j]) (hQW j) Ω sdiff_subset (hQcol j) (hQsmall j)
    K hK hK₁ hK₂ hSob a κ M hκ ha hsharp X hXW (fun x hx => hXj x hx j)
    (fun x hx hfar => localBand (hQW j (by
      apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le
        (mul_nonneg (by norm_num) (hhat j).le)).mpr
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (by norm_num) (hhat j).le)) hx (mul_pos (by norm_num) (hhat j)) hfar (hQj x hx j hfar))
  choose p hp hpeq hprange hpcap using hP
  choose q hq hqeq hqrange hqcap using hQ
  let O₁ := ⋃ i, euclideanBall (y i) (3.501 * ρ i)
  let O₂ := ⋃ j, euclideanBall (c j) (4.01 * hat j)
  have hO₁ : IsOpen O₁ := isOpen_iUnion fun _ => isOpen_euclideanBall _ _
  have hO₂ : IsOpen O₂ := isOpen_iUnion fun _ => isOpen_euclideanBall _ _
  have hh₁ : H ⊆ O₁ := by
    rintro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨i, euclideanClosedBall_subset_euclideanBall
      (mul_nonneg (by norm_num) (hρ i).le) (by linarith only [hρ i]) hi⟩
  have hh₂ : G ⊆ O₂ := by
    rintro w hw
    obtain ⟨j, hj⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨j, euclideanClosedBall_subset_euclideanBall
      (mul_nonneg (by norm_num) (hhat j).le) (by linarith only [hhat j]) hj⟩
  have hh₃ : O₁ ⊆ ⋃ i, P i := iUnion_mono fun i => euclideanBall_subset_euclideanClosedBall _ _
  have hh₄ : O₂ ⊆ ⋃ j, Q j := iUnion_mono fun j => euclideanBall_subset_euclideanClosedBall _ _
  have hA : 2 ≤ H₀ ^ N := hH₀.trans (by simpa only [pow_one] using
    (pow_le_pow_right₀ (show 1 ≤ H₀ by linarith only [hH₀]) (show 1 ≤ N by omega)))
  have hL₀ : 0 ≤ r ^ (-(2.60 * τ)) := Real.rpow_nonneg (zero_le_one.trans hr) _
  have hL₁ : r ^ (-(2.60 * τ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith only [hτ])
  have hcompare := ae_repair_le_weighted_potentials hd hB hBb hW hWB hH hG hHG hO₁ hO₂ hh₁ hh₂
    hκ ha hF u htrace (hu hΩ) v hv hA hL₀ hL₁ huRange hvRange P
    (fun i => (hPW i).trans hWB) hh₃ p hp hprange hpeq Q (fun j => (hQW j).trans hWB)
    hh₄ q hq hqrange hqeq
  intro x hx
  apply pointwise_repair_profile_of_local_caps hΩ (hXΩ hx) (hcont.mono sdiff_subset)
    (fun i => (p i).toFun) (fun j => (q j).toFun) y c ρ hat (fun j => (hhat j).le)
    (by linarith only [hH₀]) hr hτ hC hcompare
  · intro i
    have hD : 0 < vecEuclideanNorm (x - y i) := lt_of_le_of_ne (vecEuclideanNorm_nonneg _)
      (fun he => (hXΩ hx).2 ((sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp he.symm)) ▸ horigin i))
    refine ⟨0.2 * vecEuclideanNorm (x - y i), mul_pos (by norm_num) hD, ?_⟩
    filter_upwards [hpcap i x hx] with w hw
    exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (le_min zero_le_one (div_nonneg (hρ i).le hD.le)) (min_le_right _ _) _) hC)
  · intro j
    have hD : 0 < vecEuclideanNorm (x - c j) := lt_of_le_of_ne (vecEuclideanNorm_nonneg _)
      (fun he => hXj x hx j (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp he.symm)))
    exact ⟨0.2 * vecEuclideanNorm (x - c j), mul_pos (by norm_num) hD, hqcap j x hx⟩

end IsotropicDrift.Foundations.UnitCore
