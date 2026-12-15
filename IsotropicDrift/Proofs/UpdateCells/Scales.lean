/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Foundations.UnitCore.QuotientRamp
public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Frozen.Defs.BallUnion
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Foundations.ConstitutiveCore.Thresholds
import IsotropicDrift.Proofs.Excess.ScaleGeometry
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# The scale thresholds of the cell solutions

The cells of the update have side `H = r_{n-1}` (Section 11).  For a large base
exponent every label of an admissible hierarchy at stage `n` has expanded radius at most
`H / 10⁶`, and the standing relations of Section 8 hold.  This file collects these facts and
turns them into the quantifier prefix `ForParamsK` of the final statements.
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open scoped Topology
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCells

variable {d : ℕ}

private theorem base_le_mShifted {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (k : ℕ) : S.mBase ≤ S.mShifted k := by
  have hτ := Construction.hierarchy_tau_pos (K := K) S.one_lt_alpha
  rw [Construction.mShifted_eq_exponent]
  exact (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent hτ S.one_le_mBase _)

/-- For a large base exponent, every label of an admissible hierarchy at stage `n` has
expanded radius at most `r_{n-1} / 10⁶`; here `r_{n-1} = 3 ^ m_{n-1}` is `rShifted (n+1)`. -/
theorem exists_cell_radius_threshold {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
        ∀ β ∈ H, cRad d * β.radius ≤ (3 : ℝ) ^ S.mShifted (n + 1) / 10 ^ 6 := by
  have hτ := Construction.hierarchy_tau_pos (K := K) hα
  have hlim : Tendsto (fun m : ℕ => (3 : ℝ) ^ ((m : ℝ) * (1.75 * K.tau α))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (by norm_num) hτ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (3 * 10 ^ 6))
  refine ⟨max M 40, fun S hS n H hH β hβ => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_right _ _).trans hS
  have hgen := (hH.1.1 β hβ).2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 8 ≤ k := by omega
  have hrad := Construction.label_expanded_radius_le S h40 hH hβ
  have hm : S.mShifted (k + 1 + 1) = S.m k := rfl
  rw [hm]
  set R : ℝ := (3 : ℝ) ^ S.m k with hR
  have hr : S.r k = R := rfl
  have hRpos : 0 < R := by positivity
  have hRr : R = (3 : ℝ) ^ ((S.m k : ℝ)) := (Real.rpow_natCast 3 _).symm
  have hmb : S.mBase ≤ S.m k := base_le_mShifted S (k + 2)
  have hbig : 3 * 10 ^ 6 ≤ R ^ (1.75 * K.tau α) := by
    rw [hRr, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact hM (S.m k) ((le_max_left _ _).trans (hS.trans hmb))
  have hsplit : R ^ (1 - 1.75 * K.tau α) * R ^ (1.75 * K.tau α) = R := by
    rw [← Real.rpow_add hRpos]
    norm_num
  rw [hr] at hrad
  refine hrad.trans ?_
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 6)]
  calc 3 * R ^ (1 - 1.75 * K.tau α) * 10 ^ 6
      = R ^ (1 - 1.75 * K.tau α) * (3 * 10 ^ 6) := by ring
    _ ≤ R ^ (1 - 1.75 * K.tau α) * R ^ (1.75 * K.tau α) :=
        mul_le_mul_of_nonneg_left hbig (Real.rpow_nonneg hRpos.le _)
    _ = R := hsplit

/-- The standing facts of the cell estimates hold under the prefix `ForParamsK`.  The constant
`C κ` is chosen after the kit constants and before every other parameter. -/
theorem forParamsK_of_standing (hd : 3 ≤ d)
    (Ψ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop)
    (C : KitConstants d → ℝ) (hC : ∀ κ, 1 ≤ C κ)
    (h : ∀ (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d),
      κ.Standing p → FillIISpec κ p kit.fillComp → p.K.cEff ≤ 1 / 8 →
      1 ≤ p.Lam → p.Lam ≤ 1 + p.K.c0 →
      (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
        (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
          cRad d * β.radius ≤ gHole p.S * (cRad d * γ.radius)) ∧
        ∀ β ∈ H, cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6) →
      0 ≤ gHole p.S → gHole p.S ≤ 1 / 100 →
      (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
        ∀ (c : Vec d) (ℓ : ℝ), 0 < ℓ →
        (∀ β ∈ H, (closedEBall β.center (2.10 * β.radius) ∩
          (eBall c (1.14 * ℓ) \ closedEBall c ℓ)).Nonempty → 2.10 * β.radius ≤ 0.0001 * ℓ) →
        ∃ ξ : Vec d → ℝ,
          EucLip (((1.12 - 1.03) * ℓ)⁻¹) ξ ∧
          tsupport ξ ⊆ eBall c (1.14 * ℓ) ∧
          (∀ x ∈ closedEBall c ℓ, ξ x = 1) ∧
          (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ ((1.12 - 1.03) * ℓ)⁻¹) ∧
          ∀ β ∈ H, ∀ x ∈ eBall β.center (2.10 * β.radius), classicalGradient ξ x = 0) →
      (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
        ballUnion 2.50 H ⊆ oldObstacleSet H) →
      Ψ κ (C κ) p kit) :
    ForParamsK Ψ := by
  intro κ
  refine ⟨C κ, hC κ, ?_⟩
  let A := 2 * cRad d * cAttach d
  have hA : 0 < A :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hown : EventuallyDim d fun K _ => K.cEff ≤ min κ.cStar (1 / 8) ∧
      max ((κ.RStar + 1) * A) (90001 * A + A) ≤ K.rSep := by
    unfold EventuallyDim
    refine Eventually.of_forall fun γA => ?_
    have hpos : 0 < min κ.cStar (1 / 8) := lt_min κ.cStar_pos (by norm_num)
    filter_upwards [(eventually_le_nhds hpos).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))] with cEff hcEff
    filter_upwards [eventually_ge_atTop (max ((κ.RStar + 1) * A) (90001 * A + A))] with rSep hrSep
    refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => ?_
    intro K _ hc hr _ _ E _ _ _
    exact ⟨hc ▸ hcEff, hr ▸ hrSep⟩
  have hboth := Construction.eventuallyDim_and hown
    (Construction.eventuallyDim_and (Foundations.UnitCore.exists_conductor_quotient_ramp hd)
      (obstacle_nesting hd))
  refine Construction.eventuallyDim_mono ?_ hboth
  rintro K E ⟨⟨hcE, hrS⟩, hramp, hnest⟩ α hα hαd
  have hsep : 90001 * A + A ≤ K.rSep := (le_max_right _ _).trans hrS
  have hRs : κ.RStar ≤ K.rSep / A - 1 :=
    le_sub_iff_add_le.mpr ((le_div_iff₀ hA).mpr ((le_max_left _ _).trans hrS))
  obtain ⟨M₁, h₁⟩ :=
    Foundations.ConstitutiveCore.exists_constitutive_scale_threshold hd hα κ hsep
  obtain ⟨M₂, h₂⟩ := exists_cell_radius_threshold (K := K) hα
  have hr' := Construction.eventuallyScales_and (hramp α hα hαd) (hnest α hα hαd)
  unfold EventuallyScales at hr' ⊢
  filter_upwards [hr', eventually_ge_atTop (max (max M₁ M₂) (κ.mThr K α))] with m hm hmM
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ K.c0 :=
    (eventually_le_nhds K.c0_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [hm, hη] with η hη1 hη2
  intro S hS Lam hL1 hL2 kit hspec
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hm1 : M₁ ≤ S.mBase := hS ▸ (le_max_left M₁ M₂).trans ((le_max_left _ _).trans hmM)
  have hm2 : M₂ ≤ S.mBase := hS ▸ (le_max_right M₁ M₂).trans ((le_max_left _ _).trans hmM)
  have hm3 : κ.mThr K α ≤ S.mBase := hS ▸ (le_max_right _ _).trans hmM
  obtain ⟨hg0, hg100, hgS, hsum, hsumle, hadm⟩ := h₁ S hm1
  have hstand : κ.Standing p :=
    ⟨hd, hcE.trans (min_le_left _ _), hRs, hgS, hsum, hsumle, hm3⟩
  refine h κ p kit hstand hspec.2.2.2.1 (hcE.trans (min_le_right _ _)) hL1
    (hL2.trans (by linarith only [hη2])) ?_ hg0 hg100 (hη1 S hS).1
    (fun n H hH => ((hη1 S hS).2 n H hH).1)
  intro n H hH
  exact ⟨(hadm n H hH).1, fun β hβ => h₂ S hm2 n H hH β hβ⟩

end IsotropicDrift.UpdateCells

end
