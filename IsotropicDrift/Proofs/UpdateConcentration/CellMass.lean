/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.KitBumps
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.UpdateConcentration.CellGeometry
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.UpdateConcentration.TiledHoeffding
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The mass bound for the cell masses (`e.upd.mass`, Section 11)

For the cells `W` whose cell test holds and whose centers lie in a cube of side `ℓ`,
`Σ_W Σ_j ∫ |(M_W)_j| ≤ C (ℓ + s)^d d_ν / s`, with `C` depending only on `d`, the partition
profile and the constant of the energy bound `e.upd.energy`, which is a hypothesis here.
-/

public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace IsotropicDrift.UpdateConcentration

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The unnormalized `L²` norm on a set against the normalized `L^{2d}` norm. -/
private theorem eLpNorm_two_le_avg (hd : 0 < d) {B : Set (PDE.Vec d)} (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ⊤) (h : PDE.Vec d → ℝ) :
    eLpNorm h 2 (volume.restrict B) ≤
      volume B ^ (1 / 2 : ℝ) * avgLpNorm (2 * d : ℕ) B h := by
  let μ : Measure (PDE.Vec d) := (volume B)⁻¹ • volume.restrict B
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hB0 hBt
  have hμ : volume.restrict B = volume B • μ := by
    simp only [μ, smul_smul, ENNReal.mul_inv_cancel hB0 hBt, one_smul]
  have h2 : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hmono := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := h) h2
  rw [hμ, eLpNorm_smul_measure_of_ne_zero hB0, smul_eq_mul,
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
  exact mul_le_mul le_rfl hmono zero_le zero_le

/-- Cauchy–Schwarz for nonnegative `L²` functions, with one factor given by its norm. -/
private theorem integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g h : α → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (hg0 : ∀ x, 0 ≤ g x)
    (hh0 : ∀ x, 0 ≤ h x) {E : ℝ} (hE : 0 ≤ E)
    (hgE : eLpNorm g 2 μ ≤ ENNReal.ofReal E) :
    ∫ x, g x * h x ∂μ ≤ E * Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ hg0) (ae_of_all _ hh0) (h2.symm ▸ hg) (h2.symm ▸ hh)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hH
  refine hH.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hn := hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have he : (∫ x, ‖g x‖ ^ (2 : ℝ≥0∞).toReal ∂μ) = ∫ x, g x ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [he, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at hn
  rw [hn] at hgE
  exact (ENNReal.ofReal_le_ofReal_iff hE).mp hgE

/-- The mass of one cell component: `∫ |π_W ∇u · f| ≤ M E ‖f‖_{L²(3/2 W)}` when `f` vanishes
off `V` and `‖1_V ∇u‖_{L²(3/2 W)} ≤ E`. -/
private theorem cell_integral_le {H M E : ℝ} (hH : 0 < H) (hM : 0 ≤ M) (hE : 0 ≤ E)
    {π : PDE.Vec d → ℝ} (hπM : ∀ x, |π x| ≤ M) (hπ : tsupport π ⊆ cube 0 1.4)
    (xc : PDE.Vec d) {V : Set (PDE.Vec d)} {Du f : PDE.Vec d → PDE.Vec d}
    (hfV : ∀ᵐ x, x ∉ V → f x = 0)
    (hh : MemLp (fun x => PDE.vecEuclideanNorm (f x)) 2 (volume.restrict (cube xc (1.5 * H))))
    (henergy : eLpNorm (fun x => PDE.vecEuclideanNorm (vecIndicator V Du x)) 2
      (volume.restrict (cube xc (1.5 * H))) ≤ ENNReal.ofReal E) :
    ∫ x, |π (H⁻¹ • (x - xc)) * PDE.vecDot (Du x) (f x)| ≤
      M * E * Real.sqrt
        (∫ x in cube xc (1.5 * H), PDE.vecEuclideanNorm (f x) ^ 2) := by
  let Q := cube xc (1.5 * H)
  have hQ : MeasurableSet Q := (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  let g := fun x => PDE.vecEuclideanNorm (vecIndicator V Du x)
  let h := fun x => PDE.vecEuclideanNorm (f x)
  have hg : MemLp g 2 (volume.restrict Q) := henergy.trans_lt ENNReal.ofReal_lt_top
  have hg0 (x) : 0 ≤ g x := Real.sqrt_nonneg _
  have hh0 (x) : 0 ≤ h x := Real.sqrt_nonneg _
  have hmaj : Integrable (Q.indicator fun x => M * (g x * h x)) volume := by
    rw [integrable_indicator_iff hQ]
    exact (hg.integrable_mul hh).const_mul M
  have hle : ∀ᵐ x, |π (H⁻¹ • (x - xc)) * PDE.vecDot (Du x) (f x)| ≤
      Q.indicator (fun x => M * (g x * h x)) x := by
    filter_upwards [hfV] with x hx
    have h0 : 0 ≤ Q.indicator (fun x => M * (g x * h x)) x :=
      Set.indicator_nonneg (fun y _ => mul_nonneg hM (mul_nonneg (hg0 y) (hh0 y))) x
    by_cases hπx : π (H⁻¹ • (x - xc)) = 0
    · rwa [hπx, zero_mul, abs_zero]
    have hxQ : x ∈ Q := by
      intro i _
      have hmem := hπ (subset_tsupport π hπx) i (Set.mem_univ i)
      simp only [Pi.zero_apply, zero_sub, zero_add, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Set.mem_Ioo] at hmem
      have h₁ : -(1.4 / 2) * H < x i - xc i := by
        have h := hmem.1
        rw [inv_mul_eq_div, lt_div_iff₀ hH] at h
        exact h
      have h₂ : x i - xc i < 1.4 / 2 * H := by
        have h := hmem.2
        rw [inv_mul_eq_div, div_lt_iff₀ hH] at h
        exact h
      exact ⟨by linarith only [h₁, hH], by linarith only [h₂, hH]⟩
    rw [Set.indicator_of_mem hxQ, abs_mul]
    refine mul_le_mul (hπM _) ?_ (abs_nonneg _) hM
    by_cases hxV : x ∈ V
    · have he : g x = PDE.vecEuclideanNorm (Du x) := by
        simp only [g, vecIndicator, hxV, ite_true]
      rw [he]
      exact PDE.abs_vecDot_le_vecEuclideanNorm_mul _ _
    · rw [hx hxV]
      simp only [PDE.vecDot, Pi.zero_apply, mul_zero, sum_const_zero, abs_zero]
      exact mul_nonneg (hg0 x) (hh0 x)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hmaj hle).trans ?_
  rw [integral_indicator hQ, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (integral_mul_le_sqrt hg hh hg0 hh0 hE henergy) hM

/-- The mass of the cells whose centers are close to one center: Cauchy–Schwarz over the
cells, bounded overlap of the enlarged cells, and the count of the cells (Section 11). -/
private theorem group_mass_le {H s M CE Dt : ℝ} (hd : 0 < d) (hH : 0 < H)
    (hs : 2 * Real.sqrt d * H ≤ s) (hM : 0 ≤ M) (hCE : 0 ≤ CE) (hDt : 0 ≤ Dt)
    (x₀ : PDE.Vec d) (G : Finset (Fin d → ℤ)) (k₀ : Fin d → ℤ)
    (hclose : ∀ k ∈ G, ∀ i,
      |(x₀ + H • latticePoint k) i - (x₀ + H • latticePoint k₀) i| ≤
        s / (2 * Real.sqrt d))
    {h : PDE.Vec d → ℝ}
    (hh : IntegrableOn (fun x => h x ^ 2) (eBall (x₀ + H • latticePoint k₀) (3 * s)))
    (hnorm : ∫ x in eBall (x₀ + H • latticePoint k₀) (3 * s), h x ^ 2 ≤
      (6 * s) ^ d * (Dt / s) ^ 2)
    (F : (Fin d → ℤ) → Fin d → ℝ)
    (hF : ∀ k ∈ G, ∀ j, F k j ≤ M * (CE * Real.sqrt (H ^ d)) *
      Real.sqrt (∫ x in cube (x₀ + H • latticePoint k) (1.5 * H), h x ^ 2)) :
    ∑ k ∈ G, ∑ j, F k j ≤ d * M * CE * Real.sqrt 24 ^ d * s ^ d * Dt / s := by
  have hsd : 1 ≤ Real.sqrt d :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs
  let e (k : Fin d → ℤ) := ∫ x in cube (x₀ + H • latticePoint k) (1.5 * H), h x ^ 2
  have he0 (k) : 0 ≤ e k := integral_nonneg fun _ => sq_nonneg _
  have hcard : (G.card : ℝ) ≤ (2 * s / H) ^ d := by
    refine (card_lattice_close_le hH (by positivity) x₀ G k₀ hclose).trans
      (pow_le_pow_left₀ (by positivity) ?_ d)
    have hHs : 2 * H ≤ s := le_trans (by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right two_pos.le hsd) hH.le) hs
    have h₁ : s / (2 * Real.sqrt d) / H ≤ s / 2 / H :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hspos.le two_pos
        (le_mul_of_one_le_right two_pos.le hsd)) hH.le
    have h₂ : 1 ≤ s / H := (one_le_div hH).mpr (by linarith only [hHs, hH])
    have h₃ : 2 * (s / 2 / H) = s / H := by ring
    have h₄ : 2 * s / H = 2 * (s / H) := by ring
    linarith only [h₁, h₂, h₃, h₄]
  have hsum : ∑ k ∈ G, e k ≤ 2 ^ d * ((6 * s) ^ d * (Dt / s) ^ 2) := by
    refine (sum_setIntegral_cube_le hH x₀ G
      (B := eBall (x₀ + H • latticePoint k₀) (3 * s))
      (fun k hk => cube_subset_eBall_three hd hH hs (hclose k hk)) hh
      (fun _ => sq_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left hnorm (by positivity)
  have hCS : ∑ k ∈ G, Real.sqrt (e k) ≤
      Real.sqrt ((2 * s / H) ^ d) *
        Real.sqrt (2 ^ d * ((6 * s) ^ d * (Dt / s) ^ 2)) := by
    have h := Real.sum_sqrt_mul_sqrt_le G (f := fun _ => 1) (g := e)
      (fun _ => zero_le_one) he0
    simp only [Real.sqrt_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hcard) (Real.sqrt_le_sqrt hsum)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hprod : Real.sqrt (H ^ d) * (Real.sqrt ((2 * s / H) ^ d) *
      Real.sqrt (2 ^ d * ((6 * s) ^ d * (Dt / s) ^ 2))) =
      Real.sqrt 24 ^ d * s ^ d * (Dt / s) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have h₁ : H ^ d * ((2 * s / H) ^ d * (2 ^ d * ((6 * s) ^ d * (Dt / s) ^ 2))) =
        (Real.sqrt 24 ^ d * s ^ d * (Dt / s)) ^ 2 := by
      have h24 : (Real.sqrt 24 ^ d) ^ 2 = (24 : ℝ) ^ d := by
        rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by norm_num)]
      have h : H * (2 * s / H) * 2 * (6 * s) = 24 * (s * s) := by
        field_simp
        ring
      calc H ^ d * ((2 * s / H) ^ d * (2 ^ d * ((6 * s) ^ d * (Dt / s) ^ 2)))
          = (H * (2 * s / H) * 2 * (6 * s)) ^ d * (Dt / s) ^ 2 := by
            simp only [mul_pow]
            ring
        _ = (Real.sqrt 24 ^ d * s ^ d * (Dt / s)) ^ 2 := by
            rw [h, mul_pow (Real.sqrt 24 ^ d * s ^ d), mul_pow (Real.sqrt 24 ^ d), h24,
              mul_pow, mul_pow, pow_two (s ^ d)]
    rw [h₁, Real.sqrt_sq (by positivity)]
  have hk : ∀ k ∈ G, ∑ j, F k j ≤
      d * (M * (CE * Real.sqrt (H ^ d)) * Real.sqrt (e k)) := by
    intro k hk
    refine (sum_le_sum fun j _ => hF k hk j).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (sum_le_sum hk).trans ?_
  rw [← mul_sum, ← mul_sum]
  calc (d : ℝ) * (M * (CE * Real.sqrt (H ^ d)) * ∑ k ∈ G, Real.sqrt (e k))
      ≤ d * (M * (CE * Real.sqrt (H ^ d)) *
          (Real.sqrt ((2 * s / H) ^ d) *
            Real.sqrt (2 ^ d * ((6 * s) ^ d * (Dt / s) ^ 2)))) := by
        gcongr
    _ = d * M * CE * (Real.sqrt (H ^ d) * (Real.sqrt ((2 * s / H) ^ d) *
          Real.sqrt (2 ^ d * ((6 * s) ^ d * (Dt / s) ^ 2)))) := by ring
    _ = _ := by
        rw [hprod]
        ring

/-- The cell test bounds the unnormalized `L²` norm of `f` on the ball of radius `3s`. -/
private theorem memLp_of_cellTest {s Dt : ℝ} (hd : 0 < d) (hs : 0 < s) (hDt : 0 ≤ Dt)
    (xc : PDE.Vec d) {f : PDE.Vec d → PDE.Vec d}
    (htest : ENNReal.ofReal s * vecAvgLpNorm (2 * d : ℕ) (eBall xc (3 * s)) f ≤
      ENNReal.ofReal Dt) :
    MemLp (fun x => PDE.vecEuclideanNorm (f x)) 2 (volume.restrict (eBall xc (3 * s))) ∧
      ∫ x in eBall xc (3 * s), PDE.vecEuclideanNorm (f x) ^ 2 ≤
        (6 * s) ^ d * (Dt / s) ^ 2 := by
  let B := eBall xc (3 * s)
  let h := fun x => PDE.vecEuclideanNorm (f x)
  have hBt : volume B ≠ ⊤ :=
    ((volume_eBall_le xc (by positivity)).trans_lt ENNReal.ofReal_lt_top).ne
  have hB0 : volume B ≠ 0 := by
    have hopen : IsOpen B := by
      refine isOpen_lt ?_ continuous_const
      exact PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
    refine (hopen.measure_pos volume ⟨xc, ?_⟩).ne'
    change PDE.vecEuclideanNorm (xc - xc) < 3 * s
    rw [sub_self]
    simp only [PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, mul_zero,
      sum_const_zero, Real.sqrt_zero]
    positivity
  have havg : avgLpNorm (2 * d : ℕ) B h ≤ ENNReal.ofReal (Dt / s) := by
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hs).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact htest
  have hA : 0 ≤ (6 * s) ^ d := by positivity
  have hvol : volume B ≤ ENNReal.ofReal ((6 * s) ^ d) := by
    have h := volume_eBall_le xc (R := 3 * s) (by positivity)
    rwa [show 2 * (3 * s) = 6 * s by ring] at h
  have hroot : volume B ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt ((6 * s) ^ d)) := by
    refine (ENNReal.rpow_le_rpow hvol (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hA (by norm_num), ← Real.sqrt_eq_rpow]
  have h2 : eLpNorm h 2 (volume.restrict B) ≤
      ENNReal.ofReal (Real.sqrt ((6 * s) ^ d) * (Dt / s)) := by
    refine (eLpNorm_two_le_avg hd hB0 hBt h).trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul hroot havg zero_le zero_le
  have hmem : MemLp h 2 (volume.restrict B) := h2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  have hn := hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have he : (∫ x in B, ‖h x‖ ^ (2 : ℝ≥0∞).toReal) = ∫ x in B, h x ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [he, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at hn
  rw [hn, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h0 : 0 ≤ ∫ x in B, h x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rwa [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt hA] at hsq

/-- The partition profile is bounded. -/
private theorem exists_bound_of_partitionSpec {π : PDE.Vec d → ℝ} (hπ : PartitionSpec π) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |π x| ≤ M := by
  have hcs : HasCompactSupport π := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport π) ?_
    refine Bornology.IsBounded.subset ?_ hπ.2.2.1
    rw [Foundations.PoincareForms.cube_eq_metric_ball _ (by norm_num)]
    exact Metric.isBounded_ball
  obtain ⟨M, hM⟩ := hπ.1.continuous.bounded_above_of_compact_support hcs
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun x => hM x⟩

/-- The cell densities `π_W ∇u_{W,j} · f` of a measurable `f` passing the cell test are
integrable, so the integrals in `cell_mass_sum_integral` are the integrals of the paper. -/
theorem integrable_cell_density (hd : 0 < d) {π : PDE.Vec d → ℝ} (hπ : PartitionSpec π)
    (p : ConstructionParams d) (kit : Kit d) (hkit : kit.partition = π) (n ν : ℕ)
    (st : State d) (ω : Realization d) {f : PDE.Vec d → PDE.Vec d}
    (hf : AEStronglyMeasurable f volume)
    (hscale : 2 * Real.sqrt d * p.rShifted (n + 1) ≤ substepScale p n ν)
    (xc : PDE.Vec d)
    (htest : ENNReal.ofReal (substepScale p n ν) *
        vecAvgLpNorm (2 * d : ℕ) (eBall xc (3 * substepScale p n ν)) f ≤
      ENNReal.ofReal (7 ^ d * substepD p n ν))
    (j : Fin d) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d)
    (hsol : IsCellSolution p kit n st ω xc j u Du) :
    Integrable (fun x => kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xc)) *
      PDE.vecDot (Du x) (f x)) := by
  obtain ⟨M, _, hπM⟩ := exists_bound_of_partitionSpec hπ
  subst hkit
  let H := p.rShifted (n + 1)
  let s := substepScale p n ν
  have hH : 0 < H := rShifted_pos p _
  have hs : 0 < s := substepScale_pos p n ν
  let Q := cube xc (1.5 * H)
  have hQ : MeasurableSet Q := (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  have hsub : Q ⊆ eBall xc (3 * s) :=
    cube_subset_eBall_three hd hH hscale fun i => by
      rw [sub_self, abs_zero]
      exact div_nonneg hs.le (mul_nonneg two_pos.le (Real.sqrt_nonneg _))
  have hsub₂ : Q ⊆ cube xc (2 * H) := by
    intro y hy i hi
    have h := hy i hi
    exact ⟨by linarith only [h.1, hH], by linarith only [h.2, hH]⟩
  have hnorm := (memLp_of_cellTest hd hs
    (mul_nonneg (by positivity) (substepD_pos p n ν).le) xc htest).1.mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hfi (i : Fin d) : MemLp (fun x => f x i) 2 (volume.restrict Q) := by
    refine MemLp.of_le hnorm
      ((continuous_apply i).comp_aestronglyMeasurable hf.restrict)
      (ae_of_all _ fun x => ?_)
    have h : |f x i| ≤ PDE.vecEuclideanNorm (f x) := by
      unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs, pow_two]
      exact single_le_sum (f := fun j => f x j * f x j)
        (fun j _ => mul_self_nonneg _) (mem_univ i)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact h.trans (le_abs_self _)
  obtain ⟨DG, _, _, _, _, hDu, _⟩ := hsol
  have hdot : Integrable (fun x => PDE.vecDot (Du x) (f x)) (volume.restrict Q) :=
    integrable_finsetSum _ fun i _ =>
      ((hDu i).mono_measure (Measure.restrict_mono hsub₂ le_rfl)).integrable_mul (hfi i)
  have hinner : Continuous fun x : PDE.Vec d => H⁻¹ • (x - xc) := by fun_prop
  have hcont : Continuous fun x => kit.partition (H⁻¹ • (x - xc)) :=
    hπ.1.continuous.comp hinner
  have hon : IntegrableOn
      (fun x => kit.partition (H⁻¹ • (x - xc)) * PDE.vecDot (Du x) (f x)) Q :=
    Integrable.bdd_mul hdot hcont.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hπM _))
  refine hon.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  by_contra h
  refine hx fun i _ => ?_
  have hπx : kit.partition (H⁻¹ • (x - xc)) ≠ 0 := left_ne_zero_of_mul h
  have hmem := hπ.2.2.1 (subset_tsupport _ hπx) i (Set.mem_univ i)
  simp only [Pi.zero_apply, zero_sub, zero_add, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Set.mem_Ioo] at hmem
  have h₁ : -(1.4 / 2) * H < x i - xc i := by
    have h := hmem.1
    rw [inv_mul_eq_div, lt_div_iff₀ hH] at h
    exact h
  have h₂ : x i - xc i < 1.4 / 2 * H := by
    have h := hmem.2
    rw [inv_mul_eq_div, div_lt_iff₀ hH] at h
    exact h
  exact ⟨by linarith only [h₁, hH], by linarith only [h₂, hH]⟩

/-- **The mass bound `e.upd.mass`** (Section 11) for the densities: the cells in `cells` pass
the norm part of the cell test and have centers in the closed cube of side `ℓ` about `c`;
`u k j`, `Du k j` solve the cell problems and satisfy the energy bound `e.upd.energy`. -/
theorem cell_mass_sum_integral (hd : 0 < d) {π : PDE.Vec d → ℝ} (hπ : PartitionSpec π)
    {CE : ℝ} (hCE : 0 ≤ CE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (kit : Kit d), kit.partition = π →
      ∀ (n ν : ℕ) (st : State d) (ω : Realization d) (f : PDE.Vec d → PDE.Vec d),
        (∀ᵐ x, x ∉ Vext p st.labels → f x = 0) →
        2 * Real.sqrt d * p.rShifted (n + 1) ≤ substepScale p n ν →
      ∀ (z : Fin d → ℤ) (cells : Finset (Fin d → ℤ)) (c : PDE.Vec d) (ℓ : ℝ), 0 ≤ ℓ →
        (∀ k ∈ cells, ∀ i, |cellCenter p n z k i - c i| ≤ ℓ / 2) →
        (∀ k ∈ cells, ENNReal.ofReal (substepScale p n ν) *
          vecAvgLpNorm (2 * d : ℕ)
            (eBall (cellCenter p n z k) (3 * substepScale p n ν)) f ≤
          ENNReal.ofReal (7 ^ d * substepD p n ν)) →
      ∀ (u : (Fin d → ℤ) → Fin d → PDE.Vec d → ℝ)
        (Du : (Fin d → ℤ) → Fin d → PDE.Vec d → PDE.Vec d),
        (∀ k ∈ cells, ∀ j,
          IsCellSolution p kit n st ω (cellCenter p n z k) j (u k j) (Du k j)) →
        (∀ k ∈ cells, ∀ j,
          eLpNorm (fun x => PDE.vecEuclideanNorm
              (vecIndicator (Vext p st.labels) (Du k j) x)) 2
            (volume.restrict (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) ≤
          ENNReal.ofReal (CE * Real.sqrt (p.rShifted (n + 1) ^ d))) →
        ∑ k ∈ cells, ∑ j, ∫ x,
            |kit.partition ((p.rShifted (n + 1))⁻¹ • (x - cellCenter p n z k)) *
              PDE.vecDot (Du k j x) (f x)| ≤
          C * (ℓ + substepScale p n ν) ^ d * substepD p n ν / substepScale p n ν := by
  classical
  obtain ⟨M, hM, hπM⟩ := exists_bound_of_partitionSpec hπ
  refine ⟨(2 * Real.sqrt d) ^ d * (d * M * CE * Real.sqrt 24 ^ d * 7 ^ d), by positivity, ?_⟩
  intro p kit hkit n ν st ω f hfV hscale z cells c ℓ hℓ hc htest u Du hsol henergy
  let s := substepScale p n ν
  let H := p.rShifted (n + 1)
  let x := fun k => cellCenter p n z k
  let δ := s / (2 * Real.sqrt d)
  have hsd : 1 ≤ Real.sqrt d :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  have hs : 0 < s := substepScale_pos p n ν
  have hH : 0 < H := rShifted_pos p _
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hD : 0 ≤ 7 ^ d * substepD p n ν :=
    mul_nonneg (by positivity) (substepD_pos p n ν).le
  let tile := fun k => tileIndex (0 : PDE.Vec d) δ (x k)
  let F := fun (k : Fin d → ℤ) (j : Fin d) => ∫ y,
    |kit.partition (H⁻¹ • (y - x k)) * PDE.vecDot (Du k j y) (f y)|
  have hgroup : ∀ Q ∈ cells.image tile,
      ∑ k ∈ cells.filter (fun k => tile k = Q), ∑ j, F k j ≤
        d * M * CE * Real.sqrt 24 ^ d * s ^ d * (7 ^ d * substepD p n ν) / s := by
    intro Q hQ
    obtain ⟨k₀, hk₀, hQ₀⟩ := mem_image.mp hQ
    obtain ⟨hmem, hint⟩ := memLp_of_cellTest hd hs hD (x k₀) (htest k₀ hk₀)
    have hclose : ∀ k ∈ cells.filter (fun k => tile k = Q), ∀ i,
        |x k i - x k₀ i| ≤ δ := by
      intro k hk i
      have h₁ := abs_sub_tileCenter_le hδ 0 (x k) i
      have h₂ := abs_sub_tileCenter_le hδ 0 (x k₀) i
      have e₁ : tileIndex 0 δ (x k) = Q := (mem_filter.mp hk).2
      have e₂ : tileIndex 0 δ (x k₀) = Q := hQ₀
      rw [e₁] at h₁
      rw [e₂, abs_sub_comm] at h₂
      exact (abs_sub_le _ (tileCenter 0 δ Q i) _).trans
        ((add_le_add h₁ h₂).trans_eq (add_halves δ))
    refine group_mass_le hd hH hscale hM hCE hD (latticePoint z) _ k₀ hclose
      hmem.integrable_sq hint F (fun k hk j => ?_)
    have hkc := (mem_filter.mp hk).1
    have hsub : cube (x k) (1.5 * H) ⊆ eBall (x k₀) (3 * s) :=
      cube_subset_eBall_three hd hH hscale (hclose k hk)
    have hbound : ∀ y, |kit.partition y| ≤ M := fun y => hkit ▸ hπM y
    exact cell_integral_le hH hM (mul_nonneg hCE (Real.sqrt_nonneg _)) hbound
      (hkit ▸ hπ.2.2.1) (x k) hfV
      (hmem.mono_measure (Measure.restrict_mono hsub le_rfl)) (henergy k hkc j)
  have hcount : ((cells.image tile).card : ℝ) ≤
      (2 * Real.sqrt d) ^ d * ((ℓ + s) / s) ^ d := by
    refine (card_image_tileIndex_le (R := ℓ / 2) hδ (by positivity) 0 c cells x hc).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h₁ : 2 * (ℓ / 2) / δ = 2 * Real.sqrt d * (ℓ / s) := by
      dsimp only [δ]
      field_simp
    have h₂ : 2 * Real.sqrt d * ((ℓ + s) / s) =
        2 * Real.sqrt d * (ℓ / s) + 2 * Real.sqrt d := by
      rw [add_div, div_self hs.ne', mul_add, mul_one]
    linarith only [h₁, h₂, hsd]
  change ∑ k ∈ cells, ∑ j, F k j ≤ _
  rw [← sum_fiberwise_of_maps_to (g := tile) (t := cells.image tile)
    (fun k hk => mem_image_of_mem _ hk)]
  refine (sum_le_sum hgroup).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hX : 0 ≤ d * M * CE * Real.sqrt 24 ^ d * s ^ d * (7 ^ d * substepD p n ν) / s :=
    div_nonneg (mul_nonneg (by positivity) hD) hs.le
  refine (mul_le_mul_of_nonneg_right hcount hX).trans_eq ?_
  change _ = _ * (ℓ + s) ^ d * substepD p n ν / s
  rw [div_pow]
  have hsd0 : s ^ d ≠ 0 := pow_ne_zero _ hs.ne'
  field_simp

end IsotropicDrift.UpdateConcentration

end
