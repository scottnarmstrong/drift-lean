/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Density
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.DriftLimit.CubeTiling

/-!
# Suprema of the densities on unit cubes

The moment bound (H6) (Section 3) for the suprema of `ρ_n` over unit cubes, in the
forms used in Section 15.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ}

private theorem iSup_pow_le {ι : Sort*} {f : ι → ℝ≥0∞} {n : ℕ} (hn : 0 < n) {B : ℝ≥0∞}
    (h : ∀ i, f i ^ n ≤ B) : (⨆ i, f i) ^ n ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmap := (ENNReal.orderIsoRpow n hn').map_iSup f
  simp only [ENNReal.orderIsoRpow_apply, ENNReal.rpow_natCast] at hmap
  rw [hmap]
  exact iSup_le h

/-- A supremum of a continuous function over an open set is attained along a dense sequence. -/
theorem iSup_open_eq_iSup_denseSeq {U : Set (PDE.Vec d)} (hU : IsOpen U)
    {f : PDE.Vec d → ℝ≥0∞} (hf : Continuous f) [DecidablePred (· ∈ U)] :
    (⨆ x ∈ U, f x) =
      ⨆ k : ℕ, if denseSeq (PDE.Vec d) k ∈ U then f (denseSeq (PDE.Vec d) k) else 0 := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) (iSup_le fun k => ?_)
  · refine le_of_forall_lt fun c hc => ?_
    have hopen : IsOpen (U ∩ {y | c < f y}) :=
      hU.inter (isOpen_lt continuous_const hf)
    obtain ⟨y, hy, k, rfl⟩ : ∃ y ∈ U ∩ {y | c < f y}, y ∈ range (denseSeq (PDE.Vec d)) := by
      obtain ⟨y, hy⟩ := (denseRange_denseSeq (PDE.Vec d)).exists_mem_open hopen
        ⟨x, hx, hc⟩
      exact ⟨_, hy, y, rfl⟩
    refine lt_of_lt_of_le hy.2 (le_iSup_of_le k ?_)
    rw [ite_eq_left hy.1]
  · split
    · next h => exact le_iSup₂ (f := fun x (_ : x ∈ U) => f x) _ h
    · exact zero_le

/-- Measurability of the supremum over an open set of a field continuous in the point. -/
theorem measurable_iSup_open {Ω : Type*} [MeasurableSpace Ω] {U : Set (PDE.Vec d)}
    (hU : IsOpen U) {f : Ω → PDE.Vec d → ℝ≥0∞} (hf : ∀ ω, Continuous (f ω))
    (hm : ∀ x, Measurable fun ω => f ω x) :
    Measurable fun ω => ⨆ x ∈ U, f ω x := by
  classical
  have heq : (fun ω => ⨆ x ∈ U, f ω x) = fun ω => ⨆ k : ℕ,
      if denseSeq (PDE.Vec d) k ∈ U then f ω (denseSeq (PDE.Vec d) k) else 0 :=
    funext fun ω => iSup_open_eq_iSup_denseSeq hU (hf ω)
  rw [heq]
  refine Measurable.iSup fun k => ?_
  by_cases h : denseSeq (PDE.Vec d) k ∈ U
  · simpa only [ite_eq_left h] using hm _
  · simp only [ite_eq_right h]
    exact measurable_const

variable {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- `sup_{w+□₀} ρ_n`. -/
noncomputable def cubeSup (bad : Set Ω) (run : Run d) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (n : ℕ) (w : Fin d → ℤ) (ω : Ω) : ℝ :=
  (⨆ x ∈ cube (latticePoint w) 1, ENNReal.ofReal (regRho bad run a bs n ω x)).toReal

/-- `sup_{w+□₀} (ρ_n ∨ ρ_n⁻¹)`. -/
noncomputable def markSup (bad : Set Ω) (run : Run d) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (n : ℕ) (w : Fin d → ℤ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ x ∈ cube (latticePoint w) 1,
    ENNReal.ofReal (max (regRho bad run a bs n ω x) (regRho bad run a bs n ω x)⁻¹)

theorem measurable_markSup (D : IsCoverData p kit P run a bs bad) (n : ℕ) (w : Fin d → ℤ) :
    Measurable (markSup bad run a bs n w) := by
  refine measurable_iSup_open (Foundations.PoincareForms.isOpen_cube _ _) (fun ω => ?_)
    (fun x => ?_)
  · have hc := continuous_regRho D n ω
    exact ENNReal.continuous_ofReal.comp
      (hc.max (hc.inv₀ fun x => (regRho_pos D n ω x).ne'))
  · have hm := measurable_regRho_point D n x
    exact (hm.max hm.inv).ennreal_ofReal

theorem measurable_cubeSup (D : IsCoverData p kit P run a bs bad) (n : ℕ) (w : Fin d → ℤ) :
    Measurable (cubeSup bad run a bs n w) := by
  refine (measurable_iSup_open (Foundations.PoincareForms.isOpen_cube _ _) (fun ω => ?_)
    (fun x => (measurable_regRho_point D n x).ennreal_ofReal)).ennreal_toReal
  exact ENNReal.continuous_ofReal.comp (continuous_regRho D n ω)

theorem iSup_cube_ne_top (D : IsCoverData p kit P run a bs bad) (n : ℕ) (w : Fin d → ℤ)
    (ω : Ω) :
    (⨆ x ∈ cube (latticePoint w) 1, ENNReal.ofReal (regRho bad run a bs n ω x)) ≠ ∞ := by
  have hball : cube (latticePoint w) (1 : ℝ) = Metric.ball (latticePoint w) (1 / 2) :=
    Foundations.PoincareForms.cube_eq_metric_ball _ zero_lt_one
  obtain ⟨M, hM⟩ := (isCompact_closedBall (latticePoint w) (1 / 2)).bddAbove_image
    (continuous_regRho D n ω).continuousOn
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) (iSup₂_le fun x hx => ?_)
  rw [hball] at hx
  exact ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ (Metric.ball_subset_closedBall hx)))

theorem ofReal_cubeSup (D : IsCoverData p kit P run a bs bad) (n : ℕ) (w : Fin d → ℤ)
    (ω : Ω) : ENNReal.ofReal (cubeSup bad run a bs n w ω) =
      ⨆ x ∈ cube (latticePoint w) 1, ENNReal.ofReal (regRho bad run a bs n ω x) :=
  ENNReal.ofReal_toReal (iSup_cube_ne_top D n w ω)

theorem le_cubeSup (D : IsCoverData p kit P run a bs bad) (n : ℕ) (w : Fin d → ℤ)
    (ω : Ω) {x : PDE.Vec d} (hx : x ∈ cube (latticePoint w) 1) :
    regRho bad run a bs n ω x ≤ cubeSup bad run a bs n w ω := by
  have h : ENNReal.ofReal (regRho bad run a bs n ω x) ≤
      ENNReal.ofReal (cubeSup bad run a bs n w ω) := by
    rw [ofReal_cubeSup D]
    exact le_iSup₂ (f := fun x (_ : x ∈ cube (latticePoint w) 1) =>
      ENNReal.ofReal (regRho bad run a bs n ω x)) x hx
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h

theorem sixteen_le_upsilon (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    16 ≤ K.upsilon α := by
  have h := (K.upsilon_bounds hd hα).2.2.1
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : K.delta α ≤ 1 := (K.delta_bounds hd hα).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))))
  have h' : (K.upsilon α : ℝ) * K.delta α ≤ K.upsilon α :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hδ
  have h16 : (16 : ℝ) ≤ K.upsilon α := by linarith only [h, h', hd']
  exact_mod_cast h16

/-- (H6) for the maximum of `ρ_n` and its inverse (Section 15). -/
theorem lintegral_markSup_le (D : IsCoverData p kit P run a bs bad) (hd : 3 ≤ d) (n : ℕ)
    (w : Fin d → ℤ) :
    (∫⁻ ω, markSup bad run a bs n w ω ^ p.K.upsilon p.α ∂P) ≤
      ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α) := by
  refine le_trans (lintegral_mono_ae ?_) ((D.induction_spec n).h6 w)
  filter_upwards [D.ae_notMem] with ω hω
  simp only [markSup, regRho_of_notMem hω]
  set ρ := (run.state n (realize a bs ω)).fields.rho
  set U := p.K.upsilon p.α
  have hpos (x : PDE.Vec d) : 0 < ρ x := by
    have h := regRho_pos D n ω x
    rwa [regRho_of_notMem hω] at h
  have hU : 0 < U := by
    have h : 16 ≤ U := sixteen_le_upsilon hd p.K p.S.one_lt_alpha
    omega
  refine iSup_pow_le hU fun x => iSup_pow_le hU fun hx => ?_
  rw [← ENNReal.ofReal_pow (le_max_of_le_left (hpos x).le)]
  rcases le_total (ρ x) (ρ x)⁻¹ with h | h
  · rw [max_eq_right h]
    exact le_add_left (le_iSup₂ (f := fun x (_ : x ∈ cube (latticePoint w) 1) =>
      ENNReal.ofReal ((ρ x)⁻¹ ^ U)) x hx)
  · rw [max_eq_left h]
    exact le_add_right (le_iSup₂ (f := fun x (_ : x ∈ cube (latticePoint w) 1) =>
      ENNReal.ofReal (ρ x ^ U)) x hx)

/-- (H6) for the supremum of `ρ_n` over a unit cube. -/
theorem lintegral_cubeSup_le (D : IsCoverData p kit P run a bs bad) (hd : 3 ≤ d) (n : ℕ)
    (w : Fin d → ℤ) :
    (∫⁻ ω, ENNReal.ofReal (cubeSup bad run a bs n w ω) ^ p.K.upsilon p.α ∂P) ≤
      ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α) := by
  refine le_trans (lintegral_mono fun ω => ?_) (lintegral_markSup_le D hd n w)
  refine pow_le_pow_left' ?_ _
  rw [ofReal_cubeSup D]
  exact iSup₂_mono fun x _ => ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- The moments of `sup_{w+□₀} ρ_n^k`, `k ≤ 2`, bounded by `5` (Section 15). -/
theorem memLp_cubeSup_pow [IsProbabilityMeasure P] (D : IsCoverData p kit P run a bs bad)
    (hd : 3 ≤ d) (n : ℕ) (w : Fin d → ℤ) {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) {s : ℕ}
    (hks : k * s ≤ p.K.upsilon p.α) :
    MemLp (fun ω => cubeSup bad run a bs n w ω ^ k) s P ∧
      lpNorm (fun ω => cubeSup bad run a bs n w ω ^ k) s P ≤ 5 := by
  set S := cubeSup bad run a bs n w with hS
  set U := p.K.upsilon p.α with hUdef
  have hU : 16 ≤ U := sixteen_le_upsilon hd p.K p.S.one_lt_alpha
  have hUpos : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hSm : AEStronglyMeasurable S P :=
    (measurable_cubeSup D n w).aestronglyMeasurable
  have hS0 (ω : Ω) : 0 ≤ S ω := ENNReal.toReal_nonneg
  have hU0 : (U : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show U ≠ 0 by omega)
  have hnormU : eLpNorm S U P ≤ ENNReal.ofReal ((4 * 2 ^ U) ^ ((U : ℝ)⁻¹)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hU0 (ENNReal.natCast_ne_top _) hSm]
    rw [ENNReal.toReal_natCast, one_div,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine le_trans (lintegral_mono fun ω => ?_) (lintegral_cubeSup_le D hd n w)
    rw [ENNReal.rpow_natCast, Real.enorm_eq_ofReal (hS0 ω)]
  have hle : ((k * s : ℕ) : ℝ≥0∞) ≤ U := by exact_mod_cast hks
  have hnorm : eLpNorm S (k * s : ℕ) P ≤ ENNReal.ofReal ((4 * 2 ^ U) ^ ((U : ℝ)⁻¹)) :=
    (eLpNorm_le_eLpNorm_of_exponent_le hle).trans hnormU
  have hpow : eLpNorm (fun ω => S ω ^ k) s P = eLpNorm S (k * s : ℕ) P ^ k := by
    have h := eLpNorm_norm_rpow (μ := P) (p := (s : ℝ≥0∞)) S hSm (q := (k : ℝ))
      (by exact_mod_cast hk)
    have heq : (fun ω => ‖S ω‖ ^ (k : ℝ)) = fun ω => S ω ^ k := by
      funext ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hS0 ω), Real.rpow_natCast]
    rw [heq, ENNReal.ofReal_natCast, ENNReal.rpow_natCast] at h
    rw [h, Nat.cast_mul, mul_comm]
  have hfive : ((4 * 2 ^ U : ℝ) ^ ((U : ℝ)⁻¹)) ^ k ≤ 5 := by
    have h4 : ((4 : ℝ) ^ ((U : ℝ)⁻¹)) ≤ 5 / 4 := by
      have h8 : (4 : ℝ) ^ ((8 : ℝ)⁻¹) ≤ 5 / 4 := by
        have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4)
          (show (4 : ℝ) ≤ (5 / 4) ^ (8 : ℕ) by norm_num) (by norm_num : (0 : ℝ) ≤ (8 : ℝ)⁻¹)
        have heq : ((5 / 4 : ℝ) ^ (8 : ℕ)) ^ ((8 : ℝ)⁻¹) = 5 / 4 := by
          have h := Real.pow_rpow_inv_natCast (x := (5 / 4 : ℝ)) (by norm_num)
            (show (8 : ℕ) ≠ 0 by norm_num)
          simpa only [Nat.cast_ofNat] using h
        rwa [heq] at h
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans h8
      exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 8 ≤ U by omega))
    have h2 : (((2 : ℝ) ^ U) ^ ((U : ℝ)⁻¹)) = 2 :=
      Real.pow_rpow_inv_natCast (by norm_num) (by omega)
    have hbase : ((4 * 2 ^ U : ℝ) ^ ((U : ℝ)⁻¹)) =
        (4 : ℝ) ^ ((U : ℝ)⁻¹) * 2 := by
      rw [Real.mul_rpow (by norm_num) (by positivity), h2]
    have h41 : 1 ≤ (4 : ℝ) ^ ((U : ℝ)⁻¹) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [pow_one, hbase]
      linarith only [h4]
    · -- the square uses the sharper bound on the sixteenth root
      have h16 : (4 : ℝ) ^ ((U : ℝ)⁻¹) ≤ 11 / 10 := by
        have h : (4 : ℝ) ^ ((16 : ℝ)⁻¹) ≤ 11 / 10 := by
          have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4)
            (show (4 : ℝ) ≤ (11 / 10) ^ (16 : ℕ) by norm_num)
            (by norm_num : (0 : ℝ) ≤ (16 : ℝ)⁻¹)
          have heq : ((11 / 10 : ℝ) ^ (16 : ℕ)) ^ ((16 : ℝ)⁻¹) = 11 / 10 := by
            have h := Real.pow_rpow_inv_natCast (x := (11 / 10 : ℝ)) (by norm_num)
              (show (16 : ℕ) ≠ 0 by norm_num)
            simpa only [Nat.cast_ofNat] using h
          rwa [heq] at h
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans h
        exact inv_anti₀ (by norm_num) (by exact_mod_cast hU)
      rw [hbase]
      have hsq := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right h16 (by norm_num : (0 : ℝ) ≤ 2)) 2
      exact hsq.trans (by norm_num)
  have hbound : eLpNorm (fun ω => S ω ^ k) s P ≤ ENNReal.ofReal 5 := by
    rw [hpow]
    refine (pow_le_pow_left' hnorm k).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal hfive
  refine ⟨hbound.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [← toReal_eLpNorm]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hbound

theorem integrableOn_regRho_pow (D : IsCoverData p kit P run a bs bad) (n k : ℕ) (ω : Ω)
    (x : PDE.Vec d) (R : ℝ) :
    IntegrableOn (fun y => regRho bad run a bs n ω y ^ k) (cube x R) := by
  have hsub : cube x R ⊆ Metric.closedBall x (|R| / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
    intro i
    have h := hy i (mem_univ _)
    rw [Real.dist_eq]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [h.1, le_abs_self R]
    · linarith only [h.2, le_abs_self R]
  exact (((continuous_regRho D n ω).pow k).continuousOn.integrableOn_compact
    (isCompact_closedBall x _)).mono_set hsub

theorem cellInt_nonneg (D : IsCoverData p kit P run a bs bad) (n k : ℕ) (w : Fin d → ℤ)
    (ω : Ω) : 0 ≤ cellInt bad run a bs n k w ω :=
  integral_nonneg fun x => pow_nonneg (regRho_pos D n ω x).le k

theorem cellInt_le (D : IsCoverData p kit P run a bs bad) (n k : ℕ) (w : Fin d → ℤ)
    (ω : Ω) : cellInt bad run a bs n k w ω ≤ cubeSup bad run a bs n w ω ^ k := by
  have hvol : volume (cube (latticePoint w) (1 : ℝ)) = 1 := by
    rw [DriftLimit.volume_cube, ENNReal.ofReal_one, one_pow]
  have h := setIntegral_mono_on (integrableOn_regRho_pow D n k ω (latticePoint w) 1)
    (integrableOn_const (C := cubeSup bad run a bs n w ω ^ k) (by rw [hvol]; simp))
    (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    (fun x hx => pow_le_pow_left₀ (regRho_pos D n ω x).le (le_cubeSup D n w ω hx) k)
  rwa [setIntegral_const, Measure.real, hvol, ENNReal.toReal_one, one_smul] at h

/-- The unit-cell integrals of `ρ_n^k`, `k ≤ 2`, are integrable and their means are at most
`5` (Section 15). -/
theorem integrable_cellInt [IsProbabilityMeasure P] (D : IsCoverData p kit P run a bs bad)
    (hd : 3 ≤ d) (n : ℕ) (w : Fin d → ℤ) {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    Integrable (cellInt bad run a bs n k w) P ∧
      (∫ ω, cellInt bad run a bs n k w ω ∂P) ≤ 5 := by
  have hU : 16 ≤ p.K.upsilon p.α := sixteen_le_upsilon hd p.K p.S.one_lt_alpha
  obtain ⟨hm, hn⟩ := memLp_cubeSup_pow D hd n w hk hk2 (show k * 1 ≤ _ by omega)
  have hSi : Integrable (fun ω => cubeSup bad run a bs n w ω ^ k) P :=
    memLp_one_iff_integrable.mp (by simpa only [Nat.cast_one] using hm)
  have hi : Integrable (cellInt bad run a bs n k w) P := by
    refine hSi.mono' (measurable_cellInt D n k w).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cellInt_nonneg D n k w ω)]
    exact cellInt_le D n k w ω
  refine ⟨hi, (integral_mono hi hSi (cellInt_le D n k w)).trans ?_⟩
  have h1 : (∫ ω, cubeSup bad run a bs n w ω ^ k ∂P) =
      lpNorm (fun ω => cubeSup bad run a bs n w ω ^ k) 1 P := by
    rw [lpNorm_one_eq_integral_norm hSi.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact (Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _)).symm
  rw [h1]
  simpa only [Nat.cast_one] using hn

end IsotropicDrift.Cover

end
