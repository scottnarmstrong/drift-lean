/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2b.LocalBounds
import IsotropicDrift.Proofs.UpdateStage2.Engine
import IsotropicDrift.Proofs.UpdateStage2.FrozenField
import IsotropicDrift.Proofs.UpdateCompetitor.Remainder
import IsotropicDrift.Proofs.UpdateCompetitor.Bounds

/-!
# The bounds of `k_i` (Section 11)

`|k_i| ≤ C (H/S) S^{1-d}` on the components missing `Σ_H`, and `|k_i| = |Ṽ| ≤ C S^{1-d}` on the
components meeting `Σ_H`; with the volumes this bounds `‖k‖_{L²}` over the two regions.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ} {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d}
  {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {dlam : Label d → Vec d → Vec d}
  {V : Vec d → Vec d} {π : Vec d → ℝ} {u : (Fin d → ℤ) → Vec d → ℝ}
  {Du : (Fin d → ℤ) → Vec d → Vec d} {A : Vec d → Mat d} {Z : Set (Vec d)}

/-- A pointwise bound `|F| ≤ k` on `E` gives `‖F‖_{L²(E)} ≤ (|W| k²)^{1/2}` for `E ⊆ W`. -/
private theorem s2b_vecLpNorm_le_const {E W : Set (Vec d)} {F : Vec d → Vec d} (hE : E ⊆ W)
    (hW : volume W ≠ ⊤) (hF : AEMeasurable F (volume.restrict E)) {k : ℝ}
    (h : ∀ᵐ y ∂volume.restrict E, vecEuclideanNorm (F y) ≤ k) :
    vecLpNorm 2 E F ≤ ENNReal.ofReal (Real.sqrt ((volume W).toReal * k ^ 2)) := by
  have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top hW (measure_mono hE)
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfin
  have h2 := vecLpNorm_two_le_sqrt_integral (A := E) (f := F) (h := fun _ => k ^ 2)
    ((measurable_vecEuclideanNorm.comp_aemeasurable hF).aestronglyMeasurable)
    (integrable_const _) (Eventually.of_forall fun _ => sq_nonneg _) (by
      filter_upwards [h] with y hy
      have hsq : vecNormSq (F y) = vecEuclideanNorm (F y) ^ 2 := by
        rw [vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
      rw [hsq]
      exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hy 2)
  refine h2.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hW (measure_mono hE)) (sq_nonneg _)

/-- **`‖k‖` on the components missing `Σ_H`.** -/
theorem s2b_K_whole (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    {Cπ Bv b : ℝ} (hπ : PartitionSpec π) (hCπ : ∀ x, |π x| ≤ Cπ) (hBv : 0 ≤ Bv) (hb : 0 ≤ b)
    (hV1 : ContDiff ℝ 1 V) (hVd : ∀ y j k, |fderiv ℝ V y (basisVec j) k| ≤ Bv)
    (hrad : ∀ i ∈ oldRoots p st, i.radius ≤ b)
    (hKm : AEMeasurable (fun y => s2Ki p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
        (substepScale p n (ν + 1)) V
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y)
      (volume.restrict (s2bWholeSet p st n
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm Z))) :
    vecLpNorm 2 (s2bWholeSet p st n (eBall (latticePoint z0)
        (6 * substepScale p n (ν + 1))) Pm Z)
      (fun y => s2Ki p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
        (substepScale p n (ν + 1)) V
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y) ≤
    ENNReal.ofReal (Real.sqrt
      ((volume (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))).toReal *
        (17 * (2 ^ d * Cπ * (d * Bv * (Real.sqrt d * (1.5 * p.rShifted (n + 1))))) +
          16 * (d * Bv * (1.6 * b))) ^ 2)) := by
  classical
  have hH : 0 < p.rShifted (n + 1) := D.field.side_pos
  have hd : 0 < d := by
    have := D.dim
    omega
  have hCπ0 : 0 ≤ Cπ := (abs_nonneg _).trans (hCπ 0)
  set U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) with hU
  have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
  set M1 := 2 ^ d * Cπ * (d * Bv * (Real.sqrt d * (1.5 * p.rShifted (n + 1)))) with hM1
  have hm0 : 0 ≤ d * Bv * (Real.sqrt d * (1.5 * p.rShifted (n + 1))) := by
    have := Real.sqrt_nonneg (d : ℝ)
    positivity
  have hM10 : 0 ≤ M1 := mul_nonneg (mul_nonneg (by positivity) hCπ0) hm0
  have hbv : 0 ≤ d * Bv * (1.6 * b) := by positivity
  obtain ⟨I, hI⟩ := D.field.exists_roots
  have hEU : s2bWholeSet p st n U Pm Z ⊆ U := fun y hy => (s2b_mem_wholeSet hy).2.1
  refine s2b_vecLpNorm_le_const hEU hUb.measure_lt_top.ne hKm
    (k := 17 * M1 + 16 * (d * Bv * (1.6 * b))) ?_
  have hEm : MeasurableSet (s2bWholeSet p st n U Pm Z) :=
    (isOpen_biUnion fun _ hC => (s2b_isOpen_window _ _).inter
      (s2b_isOpen_of_mem hC.1)).measurableSet.diff D.obstacle_meas
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hEU (D.field.ae_bound hI),
    ae_restrict_mem hEm] with y hbd hyE
  obtain ⟨-, hyU, -, hx, hxU, hxc, hyc, hw⟩ := s2b_mem_wholeSet hyE
  set x := s2bRoot U (comp st y) with hxdef
  have hyx : y ∈ comp st x := hxc ▸ hyc
  have hxx : x ∈ comp st x := s2b_mem_comp_self hx
  have hwh := D.whole x hx ⟨x, hxU, hxx⟩ hw
  have hdisj : Disjoint (U ∩ comp st x) (cmpSigmaH U Pm (p.rShifted (n + 1))) := hw
  have hxSig : x ∉ cmpSigmaH U Pm (p.rShifted (n + 1)) :=
    disjoint_left.mp hdisj ⟨hxU, hxx⟩
  have hfin := finite_cmpCells p n ν z z0 Pm
  have hK : s2Ki p st π n ν z z0 Pm U dlam (substepScale p n (ν + 1)) V x y =
      cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y -
        classicalGradient (s2Aff p st (s2A p π n ν z z0 Pm V x)) y := by
    rw [s2Ki, ite_eq_left hw, s2K]
  -- `|V(y) - a_i| ≤ M1`
  have hM : vecEuclideanNorm (V y - s2A p π n ν z z0 Pm V x) ≤ M1 := by
    have h1 := finsum_cmpCells_eq_one hd hπ p n ν z z0 Pm hxU hxSig
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h1
    have e : V y - s2A p π n ν z z0 Pm V x = ∑ k ∈ hfin.toFinset,
        cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x •
          (V y - cmpSlope (p.rShifted (n + 1)) V (cellCenter p n z k)) := by
      unfold s2A
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
    rw [e]
    refine cmp_norm_weighted_sum_le _ _ _ hm0
      (sum_abs_cmpCellWeight_le hπ hH hCπ (latticePoint z) x _) fun k hk hne => ?_
    have hk' := hfin.mem_toFinset.mp hk
    have hsub := (hwh.2 k ⟨x, hxx, hne⟩).1
    have hyQ : y ∈ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) := hsub hyx
    have hQU : cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ⊆ U := fun w hw' =>
      cube_cmpCells_subset p n ν z z0 Pm hk' (cmp_mem_cube.mpr fun i =>
        (cmp_mem_cube.mp hw' i).trans_le (by linarith only [hH]))
    have hVl := cmp_testField_lip hV1 hBv hVd
    rw [vecEuclideanNorm_sub_comm]
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ w ∈ U, vecEuclideanNorm (V w) ≤ B := by
      refine ⟨vecEuclideanNorm (V y) + d * Bv * (2 * Real.sqrt d * (6 *
        substepScale p n (ν + 1))), fun w hw' => ?_⟩
      have h := vecEuclideanNorm_add_le (V w - V y) (V y)
      rw [sub_add_cancel] at h
      refine h.trans ?_
      rw [add_comm]
      refine add_le_add le_rfl ((hVl w y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      have h2 := vecEuclideanNorm_add_le (w - latticePoint z0) (latticePoint z0 - y)
      rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm (latticePoint z0) y] at h2
      have hw2 : vecEuclideanNorm (w - latticePoint z0) < 6 * substepScale p n (ν + 1) := hw'
      have hy2 : vecEuclideanNorm (y - latticePoint z0) < 6 * substepScale p n (ν + 1) := hyU
      have hs : 1 ≤ Real.sqrt d := by
        rw [Real.one_le_sqrt]
        exact_mod_cast hd
      have hS := D.field.scale_pos
      have h3 : 12 * substepScale p n (ν + 1) ≤
          2 * Real.sqrt d * (6 * substepScale p n (ν + 1)) := by
        have := mul_le_mul_of_nonneg_right hs
          (show 0 ≤ 12 * substepScale p n (ν + 1) by positivity)
        linarith only [this]
      linarith only [h2, hw2, hy2, h3]
    refine cmp_slope_near D.field.cont.continuousOn hB hH hQU (a := V y) fun w hw' => ?_
    refine (hVl w y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (cmp_norm_sub_le_of_mem_cube hyQ hw' (by linarith only [hH])).trans_eq ?_
    ring
  rw [hK]
  have h := hbd (s2A p π n ν z z0 Pm V x) M1 (M1 + d * Bv * (1.6 * b))
    (add_nonneg hM10 hbv) hM fun i hi hy => ?_
  · refine h.trans (le_of_eq ?_)
    ring
  have h1 := vecEuclideanNorm_add_le (s2A p π n ν z z0 Pm V x - V y) (V y - V i.center)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm (s2A p π n ν z z0 Pm V x) (V y)] at h1
  refine h1.trans (add_le_add hM ?_)
  refine (cmp_testField_lip hV1 hBv hVd _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (hy.le.trans (mul_le_mul_of_nonneg_left (hrad i ((hI i).mp hi).1)
    (show (0 : ℝ) ≤ 1.60 by norm_num))).trans_eq ?_
  norm_num

/-- **`‖k‖ = ‖Ṽ‖` on the components meeting `Σ_H`.** -/
theorem s2b_K_strip (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    {Mv : ℝ} (hMv : 0 ≤ Mv) (hV : ∀ y, vecEuclideanNorm (V y) ≤ Mv)
    (hKm : AEMeasurable (fun y => s2Ki p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
        (substepScale p n (ν + 1)) V
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y)
      (volume.restrict (s2bStripSet p st n
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm Z)))
    (hstrip : ∀ C ∈ s2bComps st (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      ¬Disjoint (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∩ C)
        (cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1))) →
      C ⊆ cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1))) :
    vecLpNorm 2 (s2bStripSet p st n (eBall (latticePoint z0)
        (6 * substepScale p n (ν + 1))) Pm Z)
      (fun y => s2Ki p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
        (substepScale p n (ν + 1)) V
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y) ≤
    ENNReal.ofReal (Real.sqrt
      ((volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1)) ∩
            eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))).toReal *
        (17 * Mv) ^ 2)) := by
  set U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) with hU
  have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
  obtain ⟨I, hI⟩ := D.field.exists_roots
  have hEU : s2bStripSet p st n U Pm Z ⊆ U := fun y hy => (s2b_mem_stripSet hy).2.1
  have hEW : s2bStripSet p st n U Pm Z ⊆ cmpSigmaHPlus U Pm (p.rShifted (n + 1)) ∩ U := by
    intro y hy
    obtain ⟨-, hyU, -, hC, hnd, hyc, -⟩ := s2b_mem_stripSet hy
    exact ⟨hstrip _ hC hnd hyc, hyU⟩
  refine s2b_vecLpNorm_le_const hEW
    (ne_top_of_le_ne_top hUb.measure_lt_top.ne (measure_mono inter_subset_right)) hKm
    (k := 17 * Mv) ?_
  have hEm : MeasurableSet (s2bStripSet p st n U Pm Z) :=
    (isOpen_biUnion fun _ hC => (s2b_isOpen_window _ _).inter
      (s2b_isOpen_of_mem hC.1)).measurableSet.diff D.obstacle_meas
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hEU (D.field.ae_bound hI),
    ae_restrict_mem hEm] with y hbd hyE
  obtain ⟨-, -, -, -, -, -, hw⟩ := s2b_mem_stripSet hyE
  have hK : s2Ki p st π n ν z z0 Pm U dlam (substepScale p n (ν + 1)) V
        (s2bRoot U (comp st y)) y =
      cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y -
        classicalGradient (s2Aff p st (0 : Vec d)) y := by
    rw [s2Ki, ite_eq_right hw, s2b_cgrad_aff_zero, sub_zero]
  rw [hK]
  have h := hbd 0 Mv Mv hMv (by rw [sub_zero]; exact hV y) fun i _ _ => by
    rw [zero_sub, vecEuclideanNorm_neg]
    exact hV _
  refine h.trans (le_of_eq ?_)
  ring

end IsotropicDrift.UpdateStage2b

end
