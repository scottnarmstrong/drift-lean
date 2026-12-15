/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Proofs.UpdateStep7.Cover
import IsotropicDrift.Proofs.Excess.IncrementBound
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# `p.update`, Step 7: the passing condition (Section 11)

A selected hole `D` meeting `Q_{34T}` lies in a cube of side `r` and meets at most `2^d` cubes
of the grid `z + r ℤ^d`; with `ℐ_n(z)`, `|D| ≥ c r_D^d` and `ρ_n ≤ r^{δ₁}` on `D`,
`2 r^{2δ₁} r_D ‖ρ_n Δb_n‖_{L̲^{2d}(D)} ≤ C r^{3δ₁} r_D (r/r_D)^{1/2} max_Q ‖Δb_n‖_{L̲^{2d}(Q)}`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateStep7

variable {d : ℕ}

/-- The components of `b_m` of a realization of the realization space are a.e. strongly measurable
on `ℝ^d`. -/
theorem b_aestronglyMeasurable {Lam : ℝ} {ω : Realization d} (hω : InRealizationSpace Lam ω)
    (m : ℕ) : AEStronglyMeasurable (ω.b m) (volume : Measure (Vec d)) := by
  refine (aemeasurable_pi_iff.mpr fun i => ?_).aestronglyMeasurable
  have h : ∀ j : ℕ, AEStronglyMeasurable (fun x => ω.b m x i)
      (volume.restrict (Metric.closedBall (0 : Vec d) j)) := fun j =>
    (hω.2.2 m _ (isCompact_closedBall _ _) i).aestronglyMeasurable
  have h' : AEStronglyMeasurable (fun x => ω.b m x i)
      (volume.restrict (⋃ j : ℕ, Metric.closedBall (0 : Vec d) j)) :=
    aestronglyMeasurable_iUnion_iff.mpr h
  rw [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h'
  exact h'.aemeasurable

/-- `‖Δb_n‖` is a.e. strongly measurable. -/
theorem deltaB_norm_aestronglyMeasurable {p : ConstructionParams d} {n : ℕ} {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (deltaB p n ω x)) (volume : Measure (Vec d)) :=
  continuous_vecEuclideanNorm.comp_aestronglyMeasurable
    ((b_aestronglyMeasurable hω _).sub (b_aestronglyMeasurable hω _))

/-- **One grid cube** (`ℐ_n(z)`): the plain `L^{2d}` norm of `Δb_n` on a cube `Q` of the grid
`z + r ℤ^d` meeting `z + 59.5 T □₀`. -/
theorem piece_eLpNorm_le (hd : 0 < d) {p : ConstructionParams d} {n : ℕ} {z : Fin d → ℤ}
    {ω : Realization d} (hinc : incrementEvent p n z ω) (hr : 0 < p.S.r n) {k : Fin d → ℤ}
    (hmeet : (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n) ∩
      cube (latticePoint z) (59.5 * p.S.r (n + 1))).Nonempty) :
    eLpNorm (fun x => vecEuclideanNorm (deltaB p n ω x)) (2 * d : ℕ)
        (volume.restrict (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n))) ≤
      ENNReal.ofReal (Real.sqrt (p.S.r n)) *
        ENNReal.ofReal (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α)) := by
  rw [eLpNorm_cube_eq hd _ hr]
  exact mul_le_mul' le_rfl (hinc k hmeet)

theorem two_pow_rpow (hd : 0 < d) :
    (((((1 : ℕ) + 1) ^ d : ℕ) : ℝ≥0∞)) ^ (((2 * d : ℕ) : ℝ≥0∞).toReal)⁻¹ =
      ENNReal.ofReal (Real.sqrt 2) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ENNReal.toReal_natCast, Nat.cast_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((1 : ℕ) + 1 : ℕ) = 2 by norm_num, Nat.cast_ofNat,
    show (d : ℝ) * (((2 * d : ℕ) : ℝ))⁻¹ = 1 / 2 by push_cast; field_simp,
    ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    Real.sqrt_eq_rpow]

/-- **A set in a cube of side `r`** costs at most `2^d` grid cubes (`ℐ_n(z)`):
`‖Δb_n‖_{L^{2d}(D)} ≤ √2 · √r · C_b η r^{-α+2δ₁}` for `D ⊆ c + r □₀ ⊆ z + 59.5 T □₀`. -/
theorem hole_eLpNorm_deltaB_le (hd : 0 < d) {p : ConstructionParams d} {n : ℕ} {z : Fin d → ℤ}
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hinc : incrementEvent p n z ω)
    (hr : 0 < p.S.r n) {c : Vec d}
    (hcube : cube c (p.S.r n) ⊆ cube (latticePoint z) (59.5 * p.S.r (n + 1)))
    {D : Set (Vec d)} (hD : D ⊆ cube c (p.S.r n)) :
    eLpNorm (fun x => vecEuclideanNorm (deltaB p n ω x)) (2 * d : ℕ) (volume.restrict D) ≤
      ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal (Real.sqrt (p.S.r n)) *
        ENNReal.ofReal (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α))) := by
  classical
  obtain ⟨K, hcard, hcover⟩ := exists_finset_grid_cover c (latticePoint z) hr 1
  rw [Nat.cast_one, one_mul] at hcover
  have hcover' : D ≤ᵐ[volume] ⋃ k : K,
      (cube c (p.S.r n) ∩ cube (latticePoint z + p.S.r n • latticePoint (k : Fin d → ℤ))
        (p.S.r n) : Set (Vec d)) :=
    Filter.EventuallyLE.trans (Filter.Eventually.of_forall fun x hx => hD hx) hcover
  have hq0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < 2 * d := by omega
    exact_mod_cast this.ne'
  have hqt : ((2 * d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hB : ∀ k : K, eLpNorm (fun x => vecEuclideanNorm (deltaB p n ω x)) (2 * d : ℕ)
      (volume.restrict (cube c (p.S.r n) ∩ cube (latticePoint z +
        p.S.r n • latticePoint (k : Fin d → ℤ)) (p.S.r n))) ≤
      ENNReal.ofReal (Real.sqrt (p.S.r n)) *
        ENNReal.ofReal (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α)) := by
    intro k
    by_cases hne : (cube c (p.S.r n) ∩ cube (latticePoint z +
        p.S.r n • latticePoint (k : Fin d → ℤ)) (p.S.r n)).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, eLpNorm_measure_zero]
      exact zero_le
    obtain ⟨x, hx1, hx2⟩ := hne
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume inter_subset_right)).trans ?_
    exact piece_eLpNorm_le hd hinc hr ⟨x, hx2, hcube hx1⟩
  have h := eLpNorm_le_of_finite_cover hq0 hqt (deltaB_norm_aestronglyMeasurable hω) hcover' hB
  rw [Fintype.card_coe, hcard, two_pow_rpow hd] at h
  exact h

/-- `|D| ≥ (2 r_D/√d)^d`: the cube of side `2 r_D/√d` lies in the ball `B_{r_D}`. -/
theorem volume_ge_of_ball (hd : 0 < d) {c : Vec d} {R : ℝ} (hR : 0 < R) {D : Set (Vec d)}
    (hball : eBall c R ⊆ D) :
    volume (cube c (2 * R / Real.sqrt d)) ≤ volume D := by
  refine measure_mono (Subset.trans ?_ hball)
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hs : 0 < 2 * R / Real.sqrt d := by positivity
  intro x hx
  rw [Foundations.PoincareForms.cube_eq_metric_ball _ hs, Metric.mem_ball] at hx
  have h1 := UpdateRecords.euclidean_le_sqrt_mul_dist x c
  change vecEuclideanNorm (x - c) < R
  have h2 : Real.sqrt d * dist x c < Real.sqrt d * (R / Real.sqrt d) :=
    mul_lt_mul_of_pos_left (by rw [show 2 * R / Real.sqrt d / 2 = R / Real.sqrt d by ring] at hx; exact hx) hsq
  rw [mul_div_cancel₀ _ hsq.ne'] at h2
  exact h1.trans_lt h2

/-- The normalized norm on a set containing a cube of side `a`. -/
theorem avgLpNorm_le_of_cube_le (hd : 0 < d) {D : Set (Vec d)} {c : Vec d} {a : ℝ} (ha : 0 < a)
    (hge : volume (cube c a) ≤ volume D) (hfin : volume D ≠ ⊤) (F : Vec d → ℝ) :
    avgLpNorm (2 * d : ℕ) D F ≤
      ENNReal.ofReal (Real.sqrt a)⁻¹ * eLpNorm F (2 * d : ℕ) (volume.restrict D) := by
  unfold avgLpNorm
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr hfin), smul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  have h1 : (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = (2 * (d : ℝ))⁻¹ := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    rfl
  rw [h1, ENNReal.inv_rpow]
  have h2 : volume (cube c a) ^ ((2 * (d : ℝ))⁻¹) ≤ volume D ^ ((2 * (d : ℝ))⁻¹) :=
    ENNReal.rpow_le_rpow hge (by positivity)
  rw [DriftLimit.volume_cube_rpow hd c ha, ← Real.sqrt_eq_rpow] at h2
  calc (volume D ^ ((2 * (d : ℝ))⁻¹))⁻¹ ≤ (ENNReal.ofReal (Real.sqrt a))⁻¹ :=
        ENNReal.inv_le_inv.mpr h2
    _ = ENNReal.ofReal (Real.sqrt a)⁻¹ :=
        (ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.mpr ha)).symm

/-- The real-number core of the passing bound: `2 P₂ r_D · (√(2 r_D/√d))^{-1} · P₁ √2 √r B ≤
2 d r P₂ P₁ B` for `r_D ≤ r/4`. -/
theorem pass_real (hd : 1 ≤ d) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hRr : R ≤ r / 4)
    {P₁ P₂ B : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hB : 0 ≤ B) :
    2 * P₂ * R * (Real.sqrt (2 * R / Real.sqrt d))⁻¹ *
        (P₁ * (Real.sqrt 2 * (Real.sqrt r * B))) ≤ 2 * d * r * (P₂ * P₁ * B) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set s := Real.sqrt d with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hd'
  have hs0 : 0 < s := by linarith only [hs1]
  have hss : s * s = d := Real.mul_self_sqrt (by linarith only [hd'])
  set u := Real.sqrt (2 * R / s) with hu
  have ha : 0 < 2 * R / s := by positivity
  have hu0 : 0 < u := Real.sqrt_pos.mpr ha
  have hu2 : u * u = 2 * R / s := Real.mul_self_sqrt ha.le
  have hRu : 2 * R = u * u * s := by rw [hu2]; field_simp
  have h1 : u * Real.sqrt r ≤ r := by
    have : u * Real.sqrt r = Real.sqrt (2 * R / s * r) := by
      rw [hu, ← Real.sqrt_mul ha.le]
    rw [this]
    calc Real.sqrt (2 * R / s * r) ≤ Real.sqrt (r * r) := by
          apply Real.sqrt_le_sqrt
          have : 2 * R / s ≤ r := by
            rw [div_le_iff₀ hs0]; nlinarith only [hRr, hs1, hr]
          nlinarith only [this, hr]
      _ = r := Real.sqrt_mul_self hr.le
  have h2 : s * Real.sqrt 2 ≤ 2 * d := by
    have : s * Real.sqrt 2 = Real.sqrt (d * 2) := by
      rw [hs, ← Real.sqrt_mul (by linarith only [hd'])]
    rw [this]
    calc Real.sqrt (d * 2) ≤ Real.sqrt ((2 * d) * (2 * d)) := by
          apply Real.sqrt_le_sqrt; nlinarith only [hd']
      _ = 2 * d := Real.sqrt_mul_self (by linarith only [hd'])
  have hkey : 2 * R * u⁻¹ * Real.sqrt 2 * Real.sqrt r ≤ 2 * d * r := by
    have e1 : 2 * R * u⁻¹ = u * s := by rw [hRu]; field_simp
    rw [e1]
    have h3 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
    calc u * s * Real.sqrt 2 * Real.sqrt r = (s * Real.sqrt 2) * (u * Real.sqrt r) := by ring
      _ ≤ (2 * d) * r := mul_le_mul h2 h1 (by positivity) (by linarith only [hd'])
  have hPB : 0 ≤ P₂ * P₁ * B := by positivity
  calc 2 * P₂ * R * u⁻¹ * (P₁ * (Real.sqrt 2 * (Real.sqrt r * B)))
      = (2 * R * u⁻¹ * Real.sqrt 2 * Real.sqrt r) * (P₂ * P₁ * B) := by ring
    _ ≤ (2 * d * r) * (P₂ * P₁ * B) := mul_le_mul_of_nonneg_right hkey hPB

/-- **The passing bound** (Section 11): for a hole `D` of root `(x_D, r_D)`, `r_D ≤ r/4`,
`B_{r_D}(x_D) ⊆ D ⊆ B_{1.01 r_D}(x_D)`, meeting `z + 34T□₀`, a continuous `ρ` with
`|ρ| ≤ r^{δ₁}` on `D`, and `ℐ_n(z)`:
`2 r^{2δ₁} r_D ‖ρ Δb_n‖_{L̲^{2d}(D)} ≤ 2d C_b η r^{1-α+5δ₁}`. -/
theorem passing_bound (hd : 0 < d) {p : ConstructionParams d} {n : ℕ} {z : Fin d → ℤ}
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hinc : incrementEvent p n z ω)
    (hr : 0 < p.S.r n) (hrT : p.S.r n ≤ p.S.r (n + 1)) {D : Hole d}
    (hDm : MeasurableSet D.carrier) (hR : 0 < D.rootRadius) (hRle : D.rootRadius ≤ p.S.r n / 4)
    (hsub : D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hball : eBall D.rootCenter D.rootRadius ⊆ D.carrier)
    (hmeet : (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty)
    (hη : 0 ≤ p.η) {rho : Vec d → ℝ} (hrho : Continuous rho)
    (hρ : ∀ x ∈ D.carrier, |rho x| ≤ p.S.r n ^ p.K.delta1 p.α) :
    ENNReal.ofReal (2 * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius) *
        vecAvgLpNorm (2 * d : ℕ) D.carrier (fun x => rho x • deltaB p n ω x) ≤
      ENNReal.ofReal (2 * d * p.E.cDrift * p.η * p.S.r n ^ (1 - p.α + 5 * p.K.delta1 p.α)) := by
  set c := D.rootCenter with hc
  set R := D.rootRadius with hRdef
  set r := p.S.r n with hrdef
  set δ := p.K.delta1 p.α with hδ
  have hδ0 : 0 ≤ δ := by
    rw [hδ, DimensionalConstants.delta1]
    have := p.K.tau_pos p.S.one_lt_alpha
    unfold nSub
    positivity
  have hDd : ∀ x ∈ D.carrier, dist x c < 1.01 * R := by
    intro x hx
    have h := hsub hx
    have h1 : vecEuclideanNorm (x - c) < 1.01 * R := h
    have h2 := UpdateRecords.dist_le_euclidean x c
    linarith only [h1, h2]
  have hDcube : D.carrier ⊆ cube c r := by
    intro x hx
    rw [UpdateRecords.mem_cube_iff_dist hr]
    have := hDd x hx
    linarith only [this, hRle, hr]
  obtain ⟨x0, hx0D, hx0z⟩ := hmeet
  have hT0 : 0 < p.S.r (n + 1) := hr.trans_le hrT
  have hcubeZ : cube c r ⊆ cube (latticePoint z) (59.5 * p.S.r (n + 1)) := by
    intro y hy
    rw [UpdateRecords.mem_cube_iff_dist hr] at hy
    rw [UpdateRecords.mem_cube_iff_dist (by linarith only [hT0])]
    rw [UpdateRecords.mem_cube_iff_dist (by linarith only [hT0])] at hx0z
    have h1 := hDd x0 hx0D
    have h2 := dist_triangle y c (latticePoint z)
    have h3 := dist_triangle c x0 (latticePoint z)
    rw [dist_comm c x0] at h3
    linarith only [hy, h1, h2, h3, hx0z, hRle, hrT, hr]
  -- the cover bound
  have hcov := hole_eLpNorm_deltaB_le hd hω hinc hr hcubeZ hDcube
  -- the volume bound
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have ha : 0 < 2 * R / Real.sqrt d := by positivity
  have hfin : volume D.carrier ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hDcube)
    rw [DriftLimit.volume_cube]
    exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  have havg := avgLpNorm_le_of_cube_le hd ha (volume_ge_of_ball hd hR hball) hfin
    (fun x => vecEuclideanNorm (rho x • deltaB p n ω x))
  -- the density
  have hmeasρ : AEStronglyMeasurable (fun x => vecEuclideanNorm (rho x • deltaB p n ω x))
      (volume.restrict D.carrier) := by
    have h := (hrho.abs.aestronglyMeasurable (μ := volume)).mul
      (deltaB_norm_aestronglyMeasurable (n := n) hω)
    refine (h.congr (Filter.Eventually.of_forall fun x => ?_)).restrict
    simp only [Pi.mul_apply, vecEuclideanNorm_smul]
  have hρnorm : eLpNorm (fun x => vecEuclideanNorm (rho x • deltaB p n ω x)) (2 * d : ℕ)
      (volume.restrict D.carrier) ≤ ENNReal.ofReal (r ^ δ) *
        eLpNorm (fun x => vecEuclideanNorm (deltaB p n ω x)) (2 * d : ℕ)
          (volume.restrict D.carrier) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeasρ ?_ _
    filter_upwards [ae_restrict_mem hDm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (vecEuclideanNorm_nonneg _), vecEuclideanNorm_smul]
    exact mul_le_mul_of_nonneg_right (hρ x hx) (vecEuclideanNorm_nonneg _)
  have hA : 0 ≤ p.E.cDrift * p.η * r ^ (-p.α + 2 * δ) :=
    mul_nonneg (mul_nonneg p.E.cDrift_pos.le hη) (Real.rpow_nonneg hr.le _)
  have hP1 : 0 ≤ r ^ δ := Real.rpow_nonneg hr.le _
  have hP2 : 0 ≤ r ^ (2 * δ) := Real.rpow_nonneg hr.le _
  have hsa : 0 ≤ (Real.sqrt (2 * R / Real.sqrt d))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hpre : 0 ≤ 2 * r ^ (2 * δ) * R := by positivity
  calc ENNReal.ofReal (2 * r ^ (2 * δ) * R) *
        vecAvgLpNorm (2 * d : ℕ) D.carrier (fun x => rho x • deltaB p n ω x)
      ≤ ENNReal.ofReal (2 * r ^ (2 * δ) * R) *
          (ENNReal.ofReal (Real.sqrt (2 * R / Real.sqrt d))⁻¹ *
            (ENNReal.ofReal (r ^ δ) * (ENNReal.ofReal (Real.sqrt 2) *
              (ENNReal.ofReal (Real.sqrt r) *
                ENNReal.ofReal (p.E.cDrift * p.η * r ^ (-p.α + 2 * δ)))))) :=
        mul_le_mul' le_rfl (havg.trans (mul_le_mul' le_rfl (hρnorm.trans (mul_le_mul' le_rfl hcov))))
    _ = ENNReal.ofReal (2 * r ^ (2 * δ) * R * ((Real.sqrt (2 * R / Real.sqrt d))⁻¹ *
          (r ^ δ * (Real.sqrt 2 * (Real.sqrt r * (p.E.cDrift * p.η * r ^ (-p.α + 2 * δ))))))) := by
        rw [ENNReal.ofReal_mul hpre, ENNReal.ofReal_mul hsa, ENNReal.ofReal_mul hP1,
          ENNReal.ofReal_mul hs2, ENNReal.ofReal_mul hsr]
    _ ≤ ENNReal.ofReal (2 * d * r * (r ^ (2 * δ) * r ^ δ * (p.E.cDrift * p.η *
          r ^ (-p.α + 2 * δ)))) := by
        apply ENNReal.ofReal_le_ofReal
        have := pass_real (r := r) (R := R) hd hr hR hRle hP1 hP2 hA
        calc _ = 2 * r ^ (2 * δ) * R * (Real.sqrt (2 * R / Real.sqrt d))⁻¹ *
              (r ^ δ * (Real.sqrt 2 * (Real.sqrt r * (p.E.cDrift * p.η * r ^ (-p.α + 2 * δ))))) := by
                ring
          _ ≤ _ := this
    _ = ENNReal.ofReal (2 * d * p.E.cDrift * p.η * r ^ (1 - p.α + 5 * δ)) := by
        congr 1
        have : r ^ (1 - p.α + 5 * δ) = r * (r ^ (2 * δ) * r ^ δ * r ^ (-p.α + 2 * δ)) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
          conv_lhs => rw [show 1 - p.α + 5 * δ = 1 + (2 * δ + δ + (-p.α + 2 * δ)) by ring]
          rw [Real.rpow_add hr, Real.rpow_one]
        rw [this]
        ring

end IsotropicDrift.Construction.UpdateStep7

end
