/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
import IsotropicDrift.Proofs.UpdateCompetitor.Mask
import IsotropicDrift.Proofs.UpdateCompetitor.Scales
import IsotropicDrift.Foundations.ConstitutiveCore.RadiusGap
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The paragraph *The strip* (Section 11) for large base scales

* `cmp_strip_components`: the components `D̂` of `H(3.6)` satisfy
  `diam D̂ ≤ 24 r^{1-2τ} < 0.05 H`; a component whose part in `U` misses `Σ_H` is whole and lies in
  `3W/2` for every cell with `π_W ≠ 0` on it, all of which are in `𝒮'`; the components meeting
  `Σ_H` lie, with the cells meeting them, in `Σ_H^+`.
* `cmp_strip_volume`: from (R5), `|Σ_H^+ ∩ U| ≤ C N_{n+8} H S^{d-1}` and
  `(N_{n+8} H / S)^{1/2} ≤ r^{-0.2τ}`, for `U = B_{6S}(z₀) ⊆ z + 54T□₀` at sup-distance at least
  `S/2` from its boundary.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-- `24 r_n^{1-2τ} < 0.05 r_{n-1}` at all large base scales (Section 11). -/
private theorem cmp_diam_scale {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      24 * S.r n ^ (1 - 2 * K.tau α) < 0.05 * (3 : ℝ) ^ S.mShifted (n + 1) := by
  have ht := K.tau_pos hα
  have ht' : K.tau α ≤ 1 / 128 := by
    unfold DimensionalConstants.tau
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (by linarith only [K.gammaA_le]))
  obtain ⟨M, hM⟩ := exists_nat_ge (5 / K.tau α)
  refine ⟨M, fun S hS n => ?_⟩
  set a : ℝ := (S.mShifted (n + 1) : ℝ) with ha
  set b : ℝ := (S.mShifted (n + 2) : ℝ) with hb
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact Nat.cast_nonneg _
  have hstep : b ≤ (1 + K.tau α / 2) * a + 1 := by
    have h := (Scales.exponent_step_bounds (m₀ := S.mBase) ht.le (n + 1)).2
    rw [← Construction.mShifted_eq_exponent S, ← Construction.mShifted_eq_exponent S] at h
    exact h.le
  have hbig : 5 ≤ K.tau α * a := by
    have hm : (M : ℝ) ≤ a := by
      have h : M ≤ S.mShifted (n + 1) := by
        rw [Construction.mShifted_eq_exponent]
        exact hS.trans ((Nat.le_add_right _ _).trans
          (Scales.base_add_le_exponent ht S.one_le_mBase (n + 1)))
      rw [ha]
      exact_mod_cast h
    have := (div_le_iff₀ ht).mp (hM.trans hm)
    rwa [mul_comm] at this
  have h3 : (1 : ℝ) < 3 := by norm_num
  have hr : S.r n ^ (1 - 2 * K.tau α) = (3 : ℝ) ^ (b * (1 - 2 * K.tau α)) := by
    have h : S.r n = (3 : ℝ) ^ b := by
      rw [hb, Real.rpow_natCast]
      rfl
    rw [h, ← Real.rpow_mul (by norm_num)]
  have hH : (3 : ℝ) ^ S.mShifted (n + 1) = (3 : ℝ) ^ a := by rw [ha, Real.rpow_natCast]
  have h1t : 0 ≤ 1 - 2 * K.tau α := by linarith only [ht']
  have hexp : b * (1 - 2 * K.tau α) ≤ a + (-(1.5 * K.tau α * a) + 1) := by
    have hprod : (1 + K.tau α / 2) * (1 - 2 * K.tau α) ≤ 1 - 1.5 * K.tau α := by
      nlinarith only [ht, ht']
    calc b * (1 - 2 * K.tau α)
        ≤ ((1 + K.tau α / 2) * a + 1) * (1 - 2 * K.tau α) :=
          mul_le_mul_of_nonneg_right hstep h1t
      _ = ((1 + K.tau α / 2) * (1 - 2 * K.tau α)) * a + (1 - 2 * K.tau α) := by ring
      _ ≤ (1 - 1.5 * K.tau α) * a + 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hprod ha0) (by linarith only [ht])
      _ = _ := by ring
  have hsmall : (3 : ℝ) ^ (-(1.5 * K.tau α * a) + 1) ≤ (3 : ℝ) ^ (-6 : ℝ) :=
    (Real.rpow_le_rpow_left_iff h3).mpr (by linarith only [hbig])
  have h6 : (3 : ℝ) ^ (-6 : ℝ) = 1 / 729 := by
    rw [Real.rpow_neg (by norm_num), show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hapos : 0 < (3 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) _
  have hmain : S.r n ^ (1 - 2 * K.tau α) ≤ (3 : ℝ) ^ a * (1 / 729) := by
    rw [hr]
    refine ((Real.rpow_le_rpow_left_iff h3).mpr hexp).trans ?_
    rw [Real.rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hsmall.trans h6.le) hapos.le
  rw [hH]
  linarith only [hmain, hapos]

/-- **The components of `H(3.6)` and the strip** (Section 11). -/
theorem cmp_strip_components (hd : 3 ≤ d) {π : Vec d → ℝ} (hπ : PartitionSpec π) :
    ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ) (st : State d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let H := p.rShifted (n + 1)
      let S := substepScale p n (ν + 1)
      IsAdmissibleHierarchy T n st.labels →
      ∀ (z z0 : Fin d → ℤ) (Pm : Set (Vec d)),
      let U := eBall (latticePoint z0) (6 * S)
      24 * T.r n ^ (1 - 2 * K.tau α) < 0.05 * H ∧
      ∀ x ∈ fillBalls st.labels 3.6,
        let C := connectedComponentIn (fillBalls st.labels 3.6) x
        (∀ y ∈ C, ∀ w ∈ C,
          vecEuclideanNorm (y - w) ≤ 24 * T.r n ^ (1 - 2 * K.tau α)) ∧
        ((U ∩ C).Nonempty → Disjoint (U ∩ C) (cmpSigmaH U Pm H) →
          C ⊆ U ∧ ∀ k : Fin d → ℤ,
            (∃ y ∈ C, cmpCellWeight π H (cellCenter p n z k) y ≠ 0) →
            C ⊆ cube (cellCenter p n z k) (1.5 * H) ∧ k ∈ cmpCells p n ν z z0 Pm) ∧
        ((U ∩ C ∩ cmpSigmaH U Pm H).Nonempty →
          C ⊆ cmpSigmaHPlus U Pm H ∧
            ∀ xW : Vec d, (cube xW (2 * H) ∩ C).Nonempty →
              cube xW (2 * H) ⊆ cmpSigmaHPlus U Pm H) := by
  have hbase : ForHierarchyScales d fun K α T =>
      (∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
        let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
        let H := p.rShifted (n + 1)
        let s := substepScale p n (ν + 1)
        0 < H ∧ 0 < s ∧ T.r n ≤ s ∧ 1000 * H ≤ s ∧
          H / s ≤ T.r n ^ (-(0.4 * K.tau α)) ∧
          (T.capN (n + 8) : ℝ) * H / s ≤ T.r n ^ (-(0.4 * K.tau α)) ∧
          T.r n ^ (1 - K.tau α) ≤ H ∧
          ∀ H' : Set (Label d), IsAdmissibleHierarchy T n H' → ∀ β ∈ H',
            cRad d * β.radius ≤ H / 10 ^ 6 ∧
              cRad d * β.radius ≤ 3 * T.r n ^ (1 - 2 * K.tau α)) ∧
      (0 ≤ gHole T ∧ gHole T ≤ 1 / 100 ∧
        ∀ (N : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy T N H →
          ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
            cRad d * β.radius ≤ gHole T * (cRad d * γ.radius)) ∧
      ∀ n : ℕ, 24 * T.r n ^ (1 - 2 * K.tau α) < 0.05 * (3 : ℝ) ^ T.mShifted (n + 1) := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    obtain ⟨M₁, h₁⟩ := exists_cmpScale_threshold (K := K) hd hα
    obtain ⟨M₂, h₂⟩ := eventually_atTop.mp
      (Foundations.ConstitutiveCore.eventually_expanded_radius_gap K α hα)
    obtain ⟨M₃, h₃⟩ := cmp_diam_scale (K := K) hα
    refine ⟨max M₁ (max M₂ M₃), fun S hS => ?_⟩
    obtain ⟨hM₁, hM₂, hM₃⟩ := by simpa only [max_le_iff] using hS
    exact ⟨h₁ S hM₁, h₂ S.mBase hM₂ S rfl, h₃ S hM₃⟩
  apply ForHierarchyScales.mono hbase
  rintro K α T ⟨hsc, ⟨hg0, hg100, hgap⟩, hdiam⟩ E η Λ n ν st p H S hadm z z0 Pm U
  obtain ⟨hH, -, -, -, -, -, -, hlab⟩ := hsc E η Λ n ν
  change 0 < H at hH
  have hd0 : 0 < d := by omega
  refine ⟨hdiam n, fun x hx => ?_⟩
  intro C
  have hrad := hlab st.labels hadm
  have hr0 : 0 ≤ T.r n ^ (1 - 2 * K.tau α) := by
    refine Real.rpow_nonneg ?_ _
    unfold ScaleParameters.r
    positivity
  have h24 : ∀ y ∈ C, ∀ w ∈ C,
      vecEuclideanNorm (y - w) ≤ 24 * T.r n ^ (1 - 2 * K.tau α) := by
    intro y hy w hw
    have h := cmp_component_diam (p := p) hadm hg0 hg100 (hgap n st.labels hadm)
      (mul_nonneg (by norm_num) hr0) (fun β hβ => (hrad β hβ).2) hx y hy w hw
    linarith only [h]
  have hsmall : ∀ y ∈ C, ∀ w ∈ C, vecEuclideanNorm (y - w) ≤ H / 10 ^ 4 := by
    intro y hy w hw
    have h := cmp_component_diam (p := p) hadm hg0 hg100 (hgap n st.labels hadm)
      (show 0 ≤ H / 10 ^ 6 by positivity) (fun β hβ => (hrad β hβ).1) hx y hy w hw
    linarith only [h, hH]
  refine ⟨h24, fun hmeet hmiss => ?_, fun hS => ?_⟩
  · refine ⟨cmp_component_whole hd0 hH hsmall hmeet hmiss, fun k hk => ?_⟩
    obtain ⟨y, hyC, hπy⟩ := hk
    exact cmp_component_in_cells hd0 hπ p n ν z z0 Pm hsmall hmeet hmiss k hyC hπy
  · refine cmp_component_in_strip hd0 hH hsmall ?_
    obtain ⟨y, hy, hyS⟩ := hS
    exact ⟨y, hy.2, hyS⟩

/-- **The volume of the strip** (Section 11): `|Σ_H^+ ∩ U| ≤ C N_{n+8} H S^{d-1}` from (R5), and
`(N_{n+8} H/S)^{1/2} ≤ r^{-0.2τ}`. -/
theorem cmp_strip_volume (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (ω : Realization d)
        (good : ℕ → (Fin d → ℤ) → Prop) (st : ℕ → State d) (upd : ℕ → FieldPair d)
        (n ν : ℕ) (z z0 : Fin d → ℤ),
      let c : RepairCtx d := ⟨⟨K, E, α, T, η, Λ⟩, ω, good, st, upd⟩
      let H := c.p.rShifted (n + 1)
      let S := substepScale c.p n (ν + 1)
      let U := eBall (latticePoint z0) (6 * S)
      Real.sqrt ((c.p.S.capN (n + 8) : ℝ) * H / S) ≤
          c.p.S.r n ^ (-(0.2 * c.p.K.tau c.p.α)) ∧
      ((∀ y ∈ U, cube y S ⊆ cube (latticePoint z) (54 * c.p.S.r (n + 1))) →
        {B : Set (Vec d) | (∃ q ∈ c.activeAfter n, c.IsBase q (n + 1) B) ∧
            (B ∩ cube (latticePoint z) (54 * c.p.S.r (n + 1))).Nonempty}.encard <
          ((9 * c.p.S.capN (n + 8) : ℕ) : ℕ∞) →
        (∀ q ∈ c.activeAfter n, ∀ B, c.IsBase q (n + 1) B →
          (∃ (y : Vec d) (ρ : ℝ), B = eBall y ρ ∧ 0 ≤ ρ ∧ ρ ≤ 2.2 * c.aRad n) ∧
          ∀ D ∈ c.holes n, (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty →
            (∀ x ∈ D.carrier, ∃ u ∈ B, vecEuclideanNorm (x - u) ≤ 2.86 * D.rootRadius) ∧
              2.86 * D.rootRadius ≤ c.p.S.r n ^ (1 - c.p.K.tau c.p.α)) →
        2.2 * c.aRad n ≤ S →
        volume (cmpSigmaHPlus U (c.mask n) H ∩ U) ≤
          ENNReal.ofReal (C * (c.p.S.capN (n + 8) : ℝ) * H * S ^ (d - 1))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, hC, hvol⟩ := exists_cmp_volume_strip_mask_le d hd0
  refine ⟨C, hC, ?_⟩
  have hbase : ForHierarchyScales d fun K α T =>
      (∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
        let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
        let H := p.rShifted (n + 1)
        let s := substepScale p n (ν + 1)
        0 < H ∧ 0 < s ∧ T.r n ≤ s ∧ 1000 * H ≤ s ∧
          H / s ≤ T.r n ^ (-(0.4 * K.tau α)) ∧
          (T.capN (n + 8) : ℝ) * H / s ≤ T.r n ^ (-(0.4 * K.tau α)) ∧
          T.r n ^ (1 - K.tau α) ≤ H ∧
          ∀ H' : Set (Label d), IsAdmissibleHierarchy T n H' → ∀ β ∈ H',
            cRad d * β.radius ≤ H / 10 ^ 6 ∧
              cRad d * β.radius ≤ 3 * T.r n ^ (1 - 2 * K.tau α)) ∧
      ∀ n : ℕ, 4 * (10 * Real.sqrt d + 1) ≤ T.r n ^ (0.4 * K.tau α) := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    obtain ⟨M₁, h₁⟩ := exists_cmpScale_threshold (K := K) hd hα
    obtain ⟨M₂, h₂⟩ := ScaleParameters.eventually_const_le_r_rpow K hα
      (4 * (10 * Real.sqrt d + 1)) (show 0 < 0.4 * K.tau α by
        have := K.tau_pos hα
        positivity)
    refine ⟨max M₁ M₂, fun S hS => ?_⟩
    exact ⟨h₁ S ((le_max_left _ _).trans hS), h₂ S ((le_max_right _ _).trans hS)⟩
  apply ForHierarchyScales.mono hbase
  rintro K α T ⟨hsc, hbig⟩ E η Λ ω good st upd n ν z z0 c H S U
  obtain ⟨hH, hS, -, hHS, hHSr, hN, hrH, -⟩ := hsc E η Λ n ν
  change 0 < H at hH
  change 0 < S at hS
  change 1000 * H ≤ S at hHS
  change H / S ≤ T.r n ^ (-(0.4 * K.tau α)) at hHSr
  change (T.capN (n + 8) : ℝ) * H / S ≤ T.r n ^ (-(0.4 * K.tau α)) at hN
  change T.r n ^ (1 - K.tau α) ≤ H at hrH
  have hr0 : 0 ≤ T.r n := by
    unfold ScaleParameters.r
    positivity
  refine ⟨?_, fun hU hcard hbases hAS => ?_⟩
  · change Real.sqrt ((T.capN (n + 8) : ℝ) * H / S) ≤ T.r n ^ (-(0.2 * K.tau α))
    refine (Real.sqrt_le_sqrt hN).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0]
    congr 1
    ring
  have hrpos : 0 < T.r n := by
    unfold ScaleParameters.r
    positivity
  have hsmall : (10 * Real.sqrt d + 1) * H ≤ S / 4 := by
    have h1 : H / S * T.r n ^ (0.4 * K.tau α) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hHSr
        (Real.rpow_nonneg hr0 (0.4 * K.tau α))
      rwa [← Real.rpow_add hrpos, neg_add_cancel, Real.rpow_zero] at h
    have h2 := (mul_le_mul_of_nonneg_left (hbig n)
      (div_nonneg hH.le hS.le)).trans h1
    rw [div_mul_eq_mul_div, div_le_one hS] at h2
    linarith only [h2]
  have hthick : eBall (latticePoint z0) (6 * S + 10 * Real.sqrt d * H + H) ⊆
      cube (latticePoint z) (54 * T.r (n + 1)) := by
    intro w hw
    have hw' : vecEuclideanNorm (w - latticePoint z0) <
        6 * S + 10 * Real.sqrt d * H + H := hw
    -- a point of `U` within `S/2` of `w`
    set t : ℝ := min 1 ((6 * S - S / 8) / vecEuclideanNorm (w - latticePoint z0)) with ht
    set y : Vec d := latticePoint z0 + t • (w - latticePoint z0) with hy
    have hn0 := vecEuclideanNorm_nonneg (w - latticePoint z0)
    have ht0 : 0 ≤ t := le_min zero_le_one (div_nonneg (by linarith only [hS]) hn0)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htn : t * vecEuclideanNorm (w - latticePoint z0) =
        min (vecEuclideanNorm (w - latticePoint z0)) (6 * S - S / 8) := by
      rcases hn0.eq_or_lt with h | h
      · rw [← h, mul_zero, min_eq_left (by linarith only [hS])]
      · rw [ht, min_mul_of_nonneg _ _ hn0, one_mul, div_mul_cancel₀ _ h.ne']
    have hyU : y ∈ U := by
      change vecEuclideanNorm (y - latticePoint z0) < 6 * S
      rw [hy, add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_nonneg ht0, htn]
      exact (min_le_right _ _).trans_lt (by linarith only [hS])
    have hwy : vecEuclideanNorm (w - y) < S / 2 := by
      have he : w - y = (1 - t) • (w - latticePoint z0) := by
        rw [hy, sub_smul, one_smul]
        abel
      rw [he, vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr ht1), sub_mul, one_mul, htn]
      rcases le_total (vecEuclideanNorm (w - latticePoint z0)) (6 * S - S / 8) with h | h
      · rw [min_eq_left h, sub_self]
        linarith only [hS]
      · rw [min_eq_right h]
        have e : (10 * Real.sqrt d + 1) * H = 10 * Real.sqrt d * H + H := by ring
        linarith only [hw', hsmall, e, hS]
    refine hU y hyU (cmp_mem_cube.mpr fun i => ?_)
    have h := (abs_apply_le_vecEuclideanNorm (w - y) i).trans_lt hwy
    rwa [Pi.sub_apply] at h
  exact hvol _ n z z0 hH (by linarith only [hHS, hH]) hrH hr0 hthick hcard hbases hAS

end IsotropicDrift.UpdateCompetitor
