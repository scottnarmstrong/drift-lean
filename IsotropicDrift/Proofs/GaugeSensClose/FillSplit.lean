/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FillFixes
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Proofs.Fill.DualSupport
import IsotropicDrift.Proofs.Fill.FieldOperators

/-!
# The splitting estimate for the flattened tests

The paper, Section 12, equation `e.S.flat`, and Section 12 (the same
splitting with `(D₀, D₀^♭)` in place of `(F, F ∖ H(6))`).

For a region `S` containing `closure H(9)` and a field `Y`, write
`Y = 1_{S∖H(6)} Y + 1_{H(6)} Y + (Y − …)`: the middle term is annihilated by both fills, the last
vanishes on `S` and is fixed. So on `S` the fills of `Y` are those of `1_{S∖H(6)} Y`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
  {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}

private theorem aesm_vecEuclideanNorm_of_vecMemLp {S : Set (Vec d)} {G : Vec d → Vec d}
    {t : ℝ≥0∞} (hG : VecMemLp t S G) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) (volume.restrict S) :=
  (GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn S t G from hG)).aestronglyMeasurable

/-- Localizing a field to a measurable set does not increase its norm. -/
theorem vecLpNorm_indicator_le {Ω S : Set (Vec d)} (hS : MeasurableSet S) {t s : ℝ≥0∞}
    {G : Vec d → Vec d} (hG : VecMemLp s Ω G) :
    vecLpNorm t Ω (S.indicator G) ≤ vecLpNorm t Ω G := by
  have hm := aesm_vecEuclideanNorm_of_vecMemLp hG
  have hind : AEStronglyMeasurable (fun x => vecEuclideanNorm (S.indicator G x))
      (volume.restrict Ω) := by
    have : (fun x => vecEuclideanNorm (S.indicator G x)) =
        S.indicator (fun x => vecEuclideanNorm (G x)) := by
      funext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    rw [this]
    exact hm.indicator hS
  refine eLpNorm_mono hind fun x => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _),
    abs_of_nonneg (vecEuclideanNorm_nonneg _)]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx, vecEuclideanNorm_eq_zero_iff.mpr rfl, vecEuclideanNorm_nonneg]

/-- The splitting estimate: on `S ⊇ closure H(9)` the fills of `Y` are those of
`Y' = 1_{S∖H(6)} Y`, both vanish on `H(6)`, and `(c)` at `t = 4d` bounds the localized fills. -/
theorem fill_split (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p) {n : ℕ}
    {I : Set (Label d)} {Ω : Set (Vec d)} (hI : FillHypI p n I Ω)
    (hpos : ∀ β ∈ I, 0 < β.radius) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (hmeas : FillMeas L Ls I Ω) {S : Set (Vec d)} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    (hcl : closure (fillBalls I 9) ⊆ S) {Y : Vec d → Vec d} (hY : VecMemLp 2 Ω Y)
    (hY' : VecMemLp ((4 * d : ℕ) : ℝ≥0∞) Ω ((S \ fillBalls I 6).indicator Y)) :
    (L I Ω Y =ᵐ[volume.restrict S] L I Ω ((S \ fillBalls I 6).indicator Y)) ∧
    (Ls I Ω Y =ᵐ[volume.restrict S] Ls I Ω ((S \ fillBalls I 6).indicator Y)) ∧
    (∀ᵐ x ∂volume, x ∈ fillBalls I 6 → L I Ω Y x = 0 ∧ Ls I Ω Y x = 0) ∧
    vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) Ω (S.indicator (L I Ω Y)) +
        vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) Ω (S.indicator (Ls I Ω Y)) ≤
      ENNReal.ofReal (κ.C ^ (n + 1)) *
        vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) Ω ((S \ fillBalls I 6).indicator Y) := by
  have hSo : MeasurableSet (fillBalls I 6) := (isOpen_fillBalls I 6).measurableSet
  have hSS : MeasurableSet (S \ fillBalls I 6) := hS.diff hSo
  set Y' := (S \ fillBalls I 6).indicator Y with hY'def
  set Y₂ := (fillBalls I 6).indicator Y with hY₂def
  set Y₃ : Vec d → Vec d := fun x => Y x - Y' x - Y₂ x with hY₃def
  have hY2' : VecMemLp 2 Ω Y' :=
    vecMemLp_mono_exponent hfin (by
      have : (2 : ℕ) ≤ 4 * d := by omega
      exact_mod_cast this) hY'
  have hY2₂ : VecMemLp 2 Ω Y₂ := fillVecMemLp_indicator hSo hY
  have hY2₃ : VecMemLp 2 Ω Y₃ := fun i => ((hY i).sub (hY2' i)).sub (hY2₂ i)
  have hYd := fillDomL_of_two hd hfin hY
  have hYd' := fillDomL_of_two hd hfin hY2'
  have hYd₂ := fillDomL_of_two hd hfin hY2₂
  have hYd₃ := fillDomL_of_two hd hfin hY2₃
  have hsum : Y = fun x => Y' x + (1 : ℝ) • (Y₂ x + (1 : ℝ) • Y₃ x) := by
    funext x
    simp only [Y₃, one_smul]
    abel
  have hW2 : VecMemLp 2 Ω (fun x => Y₂ x + (1 : ℝ) • Y₃ x) := fun i =>
    (hY2₂ i).add ((hY2₃ i).const_mul 1)
  have hW := fillDomL_of_two hd hfin hW2
  obtain ⟨-, hb1, hb2, hb3, hc, -, -, -, -, -, hlin, -⟩ := hspec hst n I Ω hI
  obtain ⟨l1, l1s⟩ := hlin Y' (fun x => Y₂ x + (1 : ℝ) • Y₃ x) hYd' hW 1
  obtain ⟨l2, l2s⟩ := hlin Y₂ Y₃ hYd₂ hYd₃ 1
  rw [← hsum] at l1 l1s
  have hrest : volume.restrict S ≤ volume.restrict Ω := Measure.restrict_mono hSΩ le_rfl
  have hY₂zero : ∀ᵐ x ∂volume, x ∈ Ω \ fillBalls I 6 → Y₂ x = 0 :=
    ae_of_all _ fun x hx => indicator_of_notMem hx.2 _
  have z := hb3 Y₂ hYd₂ hY₂zero
  have hz1 : L I Ω Y₂ =ᵐ[volume.restrict Ω] 0 := (ae_restrict_iff' hΩ).mpr
    (by filter_upwards [z] with x hx hxΩ using (hx hxΩ).1)
  have hz2 : Ls I Ω Y₂ =ᵐ[volume.restrict Ω] 0 := (ae_restrict_iff' hΩ).mpr
    (by filter_upwards [z] with x hx hxΩ using (hx hxΩ).2)
  have hY₃S : ∀ x ∈ S, Y₃ x = 0 := by
    intro x hx
    by_cases h6 : x ∈ fillBalls I 6
    · have a : Y' x = 0 := indicator_of_notMem (fun h : x ∈ S \ fillBalls I 6 => h.2 h6) _
      have b : Y₂ x = Y x := indicator_of_mem h6 _
      simp only [Y₃, a, b]
      simp
    · have a : Y' x = Y x := indicator_of_mem (show x ∈ S \ fillBalls I 6 from ⟨hx, h6⟩) _
      have b : Y₂ x = 0 := indicator_of_notMem h6 _
      simp only [Y₃, a, b]
      simp
  have hz9 : ∀ᵐ x ∂volume.restrict (fillBalls I 9), Y₃ x = 0 :=
    ae_restrict_of_forall_mem (isOpen_fillBalls I 9).measurableSet fun x hx =>
      hY₃S x (hcl (subset_closure hx))
  obtain ⟨hn1, hn2⟩ := fill_zero_on_nine hspec hst hI hpos hYd₃ hz9
  have hSo9 : MeasurableSet (Ω \ fillBalls I 9) := hΩ.diff (isOpen_fillBalls I 9).measurableSet
  have hL3 : L I Ω Y₃ =ᵐ[volume.restrict S] 0 := by
    have h1 : ∀ᵐ x ∂volume, x ∈ fillBalls I 9 → L I Ω Y₃ x = 0 :=
      (ae_restrict_iff' (isOpen_fillBalls I 9).measurableSet).mp hn1
    refine (ae_restrict_iff' hS).mpr ?_
    filter_upwards [h1, hb1 Y₃ hYd₃] with x a b hxS
    by_cases h9 : x ∈ fillBalls I 9
    · exact a h9
    · rw [b ⟨hSΩ hxS, fun hc8 => h9 (closure_fillBalls_eight_subset_nine hI.1 hpos hc8)⟩]
      exact hY₃S x hxS
  have hLs3 : Ls I Ω Y₃ =ᵐ[volume.restrict S] 0 := by
    have h1 : ∀ᵐ x ∂volume, x ∈ fillBalls I 9 → Ls I Ω Y₃ x = 0 :=
      (ae_restrict_iff' (isOpen_fillBalls I 9).measurableSet).mp hn2
    have h2 : ∀ᵐ x ∂volume, x ∈ Ω \ fillBalls I 9 → Ls I Ω Y₃ x = Y₃ x :=
      (ae_restrict_iff' hSo9).mp
        (fillLs_eq_off_nine hd hspec hst hI hpos hΩ hfin hmeas hY2₃)
    refine (ae_restrict_iff' hS).mpr ?_
    filter_upwards [h1, h2] with x a b hxS
    by_cases h9 : x ∈ fillBalls I 9
    · exact a h9
    · rw [b ⟨hSΩ hxS, h9⟩]
      exact hY₃S x hxS
  have e1 : L I Ω Y =ᵐ[volume.restrict S] L I Ω Y' := by
    filter_upwards [ae_mono hrest l1, ae_mono hrest l2, ae_mono hrest hz1, hL3] with x a b c e
    have : L I Ω (fun x => Y₂ x + (1 : ℝ) • Y₃ x) x = 0 := by
      rw [b, c, e]; simp
    rw [a, this]; simp
  have e2 : Ls I Ω Y =ᵐ[volume.restrict S] Ls I Ω Y' := by
    filter_upwards [ae_mono hrest l1s, ae_mono hrest l2s, ae_mono hrest hz2, hLs3] with x a b c e
    have : Ls I Ω (fun x => Y₂ x + (1 : ℝ) • Y₃ x) x = 0 := by
      rw [b, c, e]; simp
    rw [a, this]; simp
  refine ⟨e1, e2, hb2 Y hYd, ?_⟩
  have ht : ((4 * d : ℕ) : ℝ≥0∞) ∈ ({2, ((4 * d : ℕ) : ℝ≥0∞), conjExp (4 * d)} : Set ℝ≥0∞) := by
    simp
  have hcY := hc _ ht Y' hYd' hY'
  have hm' := hmeas Y' hYd'
  have step (F G : Vec d → Vec d) (hF : VecMemLp (conjExp (4 * d)) Ω G)
      (h : F =ᵐ[volume.restrict S] G) :
      vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) Ω (S.indicator F) ≤
        vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) Ω G := by
    have hae : S.indicator F =ᵐ[volume.restrict Ω] S.indicator G := by
      refine (ae_restrict_iff' hΩ).mpr ?_
      filter_upwards [(ae_restrict_iff' hS).mp h] with x hx hxΩ
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS, indicator_of_mem hxS, hx hxS]
      · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]
    calc vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) Ω (S.indicator F)
        = vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) Ω (S.indicator G) :=
          eLpNorm_congr_ae (hae.mono fun x hx => congrArg vecEuclideanNorm hx)
      _ ≤ _ := vecLpNorm_indicator_le hS hF
  exact (add_le_add (step _ _ hm'.1 e1) (step _ _ hm'.2 e2)).trans hcY

end IsotropicDrift.Construction

end
