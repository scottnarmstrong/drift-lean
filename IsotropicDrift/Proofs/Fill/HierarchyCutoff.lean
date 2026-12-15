/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Proofs.Fill.Cutoff
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring

/-!
# The free balls of a scalar fill cutoff

Only earlier generations in the label's sampling component enter its
quotient distance. The two radius choices in the paper share the same
hierarchy estimates.
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The earlier labels in the sampling component of the given label. -/
@[expose] def fillEarlierLabels (I : Set (Label d)) (p₄ : ℝ) (β : Label d) : Set (Label d) :=
  {β' ∈ I | β'.generation < β.generation ∧
    β'.center ∈ connectedComponentIn (fillBalls I p₄) β.center}

private def centeredFillList (I : Set (Label d)) (p : ℝ) : Set (LBall d) :=
  (fun β : Label d => (⟨β, β.center, p * (cRad d * β.radius)⟩ : LBall d)) '' I

/-- The family collapsed by the ramp, as closed balls with physical radii. -/
@[expose] def fillFreeBalls (I : Set (Label d)) (p₃ p₄ : ℝ) (β : Label d) : Set (Vec d × ℝ) :=
  (fun β' : Label d => (β'.center, p₃ * (cRad d * β'.radius))) '' fillEarlierLabels I p₄ β

private theorem ballsOfList_centeredFillList (I : Set (Label d)) (p : ℝ) :
    ballsOfList (centeredFillList I p) =
      (fun β : Label d => (β.center, p * (cRad d * β.radius))) '' I := by
  rw [ballsOfList, centeredFillList, image_image]

private theorem centeredFillList_rescaled {n : ℕ} {H I : Set (Label d)} {p : ℝ}
    (hH : IsHierarchy n H) (hI : I ⊆ H) (hp : 1 ≤ p) :
    IsRescaledList H (p * cRad d) (centeredFillList I p) := by
  have hc : 1 ≤ cRad d := by unfold cRad; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  constructor
  · rintro _ ⟨b, _, rfl⟩ _ ⟨b', _, rfl⟩ h
    have he : b = b' := h
    rw [he]
  · rintro _ ⟨b, hb, rfl⟩
    have hrad := (hH.1 b (hI hb)).1
    have hm : 1 ≤ p * cRad d := one_le_mul_of_one_le_of_one_le hp hc
    refine ⟨hI hb, ?_, ?_, ?_⟩
    · change b.radius ≤ p * (cRad d * b.radius)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hrad.le hm
    · change p * (cRad d * b.radius) ≤ (p * cRad d) * b.radius
      rw [mul_assoc]
    · change vecEuclideanNorm (b.center - b.center) ≤ (p * cRad d) * b.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (zero_le_one.trans hm) hrad.le

private theorem exists_gHole_le (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → gHole S ≤ 1 / 10000 := by
  let B := 2 * cRad d * cAttach d
  have hc : 0 < cRad d := by unfold cRad; positivity
  have hca := hc.trans ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
    (cRad_lt_mAttach_pow_lt_cAttach hd).2)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hτ := hierarchy_tau_pos (K := K) hα
  obtain ⟨N, hN⟩ := hierarchy_scale_threshold (K := K) hα
    (10000 * B) (by positivity) (K.tau α / 4) (by positivity)
  refine ⟨N, fun S hS => ?_⟩
  have hr := hierarchy_radius_pos S 0
  have hpow := Real.rpow_pos_of_pos hr (K.tau α / 4)
  have h := hN S hS 0
  rw [gHole, gammaStar, neg_div, Real.rpow_neg hr.le, ← div_eq_mul_inv]
  apply (div_le_iff₀ hpow).2
  linarith only [h]

/-- The scalar fill cutoff at a label, as in Section 8. -/
@[expose] noncomputable def hierarchyFillCutoff (I : Set (Label d))
    (p₁ p₂ p₃ p₄ : ℝ) (β : Label d) : Vec d → ℝ :=
  let a := cRad d * β.radius
  fillCutoff (fillFreeBalls I p₃ p₄ β) β.center (p₁ * a) (0.99 * p₂ * a)

/-- The plateau, support, Lipschitz and free-ball properties of the fill cutoff.
The radius assumptions cover both choices in Section 8. -/
theorem hierarchyFillCutoff_bounds (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H I : Set (Label d)),
      IsAdmissibleHierarchy S n H → I ⊆ H → I.Finite →
      ∀ (p₁ p₂ p₃ p₄ : ℝ), p₁ < 0.99 * p₂ → 1 ≤ p₂ → p₂ ≤ p₃ → p₃ ≤ 9 →
      ∀ β ∈ I,
        let a := cRad d * β.radius
        let ξ := hierarchyFillCutoff I p₁ p₂ p₃ p₄ β
        let L := (0.99 * p₂ * a - p₁ * a)⁻¹
        EucLip L ξ ∧
        (∀ x, ξ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ closedEBall β.center (p₁ * a), ξ x = 1) ∧
        tsupport ξ ⊆ closedEBall β.center (p₂ * a) ∧
        (∀ x ∉ eBall β.center (p₂ * a), ξ x = 0) ∧
        (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ L) ∧
        ∀ β' ∈ fillEarlierLabels I p₄ β, ∀ x ∈ closedEBall β'.center (p₃ * (cRad d * β'.radius)),
          ∀ y ∈ closedEBall β'.center (p₃ * (cRad d * β'.radius)), ξ x = ξ y := by
  let B := 2 * cRad d * cAttach d
  have hc : 0 < cRad d := by unfold cRad; positivity
  have hca := hc.trans ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
    (cRad_lt_mAttach_pow_lt_cAttach hd).2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  apply forFillScales_of_threshold (90001 * B + B)
  intro K hK α hα
  obtain ⟨Nsep, hsep⟩ := hierarchy_separation_threshold hd
    (α := α) (hK.trans' (le_add_of_nonneg_left (by positivity : 0 ≤ 90001 * B)))
  obtain ⟨Npaid, hpaid⟩ := quotientDistBalls_fill_lower_bound hd hα hK
  obtain ⟨Ng, hg⟩ := exists_gHole_le hd (K := K) hα
  refine ⟨max (max Nsep Npaid) Ng, ?_⟩
  intro S hS n H I hH hI hfin p₁ p₂ p₃ p₄ hp₁ hp₂ hp₂₃ hp₃ β hβ
  let a := cRad d * β.radius
  let E := fillEarlierLabels I p₄ β
  let F := fillFreeBalls I p₃ p₄ β
  let L₃ := centeredFillList E p₃
  have hp₃₁ := hp₂.trans hp₂₃
  have hap : 0 < a := mul_pos hc (hH.1.1 _ (hI hβ)).1
  have hp₃B : p₃ * cRad d ≤ B := by
    have hc' : 6 ≤ cRad d := by unfold cRad; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    calc
      _ ≤ 9 * cRad d := mul_le_mul_of_nonneg_right hp₃ hc.le
      _ ≤ (2 * cAttach d) * cRad d :=
        mul_le_mul_of_nonneg_right (by linarith only [hc', show cRad d < cAttach d from
          (cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2]) hc.le
      _ = B := by dsimp only [B]; ring
  have hA : 1 ≤ p₃ * cRad d := one_le_mul_of_one_le_of_one_le hp₃₁
    (by unfold cRad; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d])
  have hlist := centeredFillList_rescaled hH.1 hI hp₃₁
  have hsub : E ⊆ H := fun _ h => hI h.1
  have hlist₃ := centeredFillList_rescaled hH.1 hsub hp₃₁
  have hf : ballsOfList L₃ = F := ballsOfList_centeredFillList E p₃
  have hgap := hg S ((le_max_right _ _).trans hS)
  have hrad : ∀ b ∈ ballsOfList L₃, b.2 ≤ (9 / 10000) * a := by
    rw [hf]
    rintro _ ⟨β', hβ', rfl⟩
    have hmem (b : Label d) (hb : b ∈ I) :
        (⟨b, b.center, p₃ * (cRad d * b.radius)⟩ : LBall d) ∈ centeredFillList I p₃ :=
      ⟨b, hb, rfl⟩
    have hsmall := (hsep S ((le_max_left _ _).trans ((le_max_left _ _).trans hS))
      n H hH _ hA hp₃B _ hlist).1 _ (hmem _ hβ'.1) _ (hmem _ hβ) hβ'.2.1
    change p₃ * (cRad d * β'.radius) ≤ gHole S * (p₃ * a) at hsmall
    calc
      _ ≤ (1 / 10000) * (p₃ * a) :=
        hsmall.trans (mul_le_mul_of_nonneg_right hgap (mul_nonneg (zero_le_one.trans hp₃₁) hap.le))
      _ = (p₃ / 10000) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hp₃]) hap.le
  have hlower (x : Vec d) (hx : p₂ * a ≤ vecEuclideanNorm (x - β.center)) :
      0.99 * vecEuclideanNorm (x - β.center) ≤ quotientDistBalls F x β.center := by
    rw [← hf]
    apply hpaid S ((le_max_right _ _).trans ((le_max_left _ _).trans hS))
      n H hH _ hA hp₃B _ hlist₃ _ hrad x β.center
    have h := mul_le_mul_of_nonneg_right hp₂ hap.le
    linarith only [hx, h, hap]
  obtain ⟨hLip, hVal, hOne, hSupp, hGrad⟩ := fillCutoff_ramp_bounds F β.center
    (mul_lt_mul_of_pos_right hp₁ hap)
  refine ⟨hLip, hVal, hOne, ?_, ?_, hGrad, ?_⟩
  · intro x hx
    have hx' : quotientDistBalls F x β.center ≤ 0.99 * p₂ * a := hSupp hx
    change vecEuclideanNorm (x - β.center) ≤ p₂ * a
    by_contra! hlt
    have h := hlower x hlt.le
    have hlt' := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 0.99)
    linarith only [hx', h, hlt']
  · intro x hx
    change ¬ vecEuclideanNorm (x - β.center) < p₂ * a at hx
    apply Foundations.HarnackTools.ramp_eq_zero
    have h := mul_le_mul_of_nonneg_left (le_of_not_gt hx) (by norm_num : (0 : ℝ) ≤ 0.99)
    exact (by simpa only [mul_assoc] using h : 0.99 * p₂ * a ≤ _).trans
      (hlower x (le_of_not_gt hx))
  · intro β' hβ' x hx y hy
    exact fillCutoff_eq_on_free_ball ((hfin.subset (fun _ h => h.1 : E ⊆ I)).image _)
      β.center _ _ ⟨β', hβ', rfl⟩ hx hy

/-- A single numerical upper bound for the ratio of physical radii at
different occupied generations, with the stage and hierarchy arbitrary. -/
theorem hierarchyFill_radius_gap (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ (1 / 10000) * (cRad d * γ.radius) := by
  let B := 2 * cRad d * cAttach d
  apply forFillScales_of_threshold B
  intro K hK α hα
  obtain ⟨Nsep, hsep⟩ := hierarchy_separation_threshold hd (α := α) hK
  obtain ⟨Ng, hg⟩ := exists_gHole_le hd (K := K) hα
  refine ⟨max Nsep Ng, ?_⟩
  intro S hS n H hH β hβ γ hγ hgen
  have hc : 6 ≤ cRad d := by unfold cRad; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hca : cRad d < cAttach d :=
    (cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2
  have hmax : 1 * cRad d ≤ B := by
    rw [one_mul]
    calc
      _ ≤ (2 * cAttach d) * cRad d :=
        le_mul_of_one_le_left (by linarith only [hc]) (by linarith only [hc, hca])
      _ = B := by dsimp only [B]; ring
  have hlist := centeredFillList_rescaled hH.1 (subset_rfl : H ⊆ H) (p := 1) le_rfl
  have hm (b : Label d) (hb : b ∈ H) :
      (⟨b, b.center, 1 * (cRad d * b.radius)⟩ : LBall d) ∈ centeredFillList H 1 := ⟨b, hb, rfl⟩
  have h := (hsep S ((le_max_left _ _).trans hS) n H hH _ (by linarith only [hc])
    hmax _ hlist).1 _ (hm β hβ) _ (hm γ hγ) hgen
  change 1 * (cRad d * β.radius) ≤ gHole S * (1 * (cRad d * γ.radius)) at h
  simp only [one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hg S ((le_max_right _ _).trans hS))
    (mul_nonneg (by linarith only [hc]) (hH.1.1 _ hγ).1.le))

end IsotropicDrift.Construction

end
