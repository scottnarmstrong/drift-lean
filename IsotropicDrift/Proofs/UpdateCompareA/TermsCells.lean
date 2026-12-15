/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareA.Terms
import IsotropicDrift.Proofs.UpdateCompareA.Budget
import IsotropicDrift.Proofs.UpdateCompetitor.Indices
import IsotropicDrift.Proofs.UpdateStage2b.Data
import IsotropicDrift.Proofs.UpdateStage3.TBound
import IsotropicDrift.Proofs.UpdateStage3.Tools
import IsotropicDrift.Proofs.UpdateStage3.BpBound
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.UpdateStage3.Overlap
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The field `Σ_W t_W ∇π_W` in `L²` (Section 11)

For the data `CmpAData`: on each cell `t_W = (u_W - p_W·y) + B_{p_W}` is controlled by the first
part of `e.upd.H` and by `|B_p| ≤ 3 b_* |p|`, and `|∇π_W| ≤ C/H`; the field is bounded by a
constant times `r^{-0.2τ} S^{1-d/2}`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2b
  IsotropicDrift.UpdateStage3

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

variable {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d}
  {ω : Realization d} {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {σ CF Cπ : ℝ}
  {dlam : Label d → Vec d → Vec d} {V F : Vec d → Vec d} {u : (Fin d → ℤ) → Vec d → ℝ}
  {Du q : (Fin d → ℤ) → Vec d → Vec d}

namespace CmpAData

variable (D : CmpAData p κ kit st ω n ν z z0 Pm σ CF Cπ dlam V F u Du q)
include D

/-- `a_W = u_W - p_W·y` and `B_{p_W}` on `W'`. -/
private theorem t_cell {k : Fin d → ℤ} (hk : k ∈ cmpCells p n ν z z0 Pm) :
    IntegrableOn (fun y => cmpT p st (u k)
        (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y ^ 2)
      (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1))) ∧
    (∫ y in cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)),
        cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y ^ 2) ≤
      2 * (volume.real (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1))) *
        ((p.S.r n ^ (-(0.22 * p.K.tau p.α)) * p.rShifted (n + 1) *
            vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))) ^ 2 +
          (3 * (15 / 2 * p.S.r n ^ (1 - 2 * p.K.tau p.α)) *
            vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))) ^ 2)) ∧
    MemLp (cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))) 2
      (volume.restrict (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))) := by
  set H := p.rShifted (n + 1) with hHdef
  set pp := cmpSlope H F (cellCenter p n z k) with hpp
  set W := cube (cellCenter p n z k) (7 / 4 * H) with hW
  have hH : 0 < H := D.side_pos
  have hr0 : 0 ≤ p.S.r n := zero_le_one.trans D.geom.one_le_r
  have hR : 0 < 7 / 4 * H := by positivity
  have hWo : IsOpen W := Foundations.PoincareForms.isOpen_cube _ _
  have hWm : MeasurableSet W := hWo.measurableSet
  have hQ := Foundations.PoincareForms.isOpenBoundedConvexDomain_cube (cellCenter p n z k)
    (7 / 4 * H)
  have hfin : IsFiniteMeasure (volume.restrict W) := hQ.isFiniteMeasure_volumeOn
  have hWfin : volume W ≠ ⊤ := (Foundations.PoincareForms.volume_cube_lt_top _ hR).ne
  have hW0 : volume W ≠ 0 := (Foundations.PoincareForms.volume_cube_pos _ hR).ne'
  have hWU : W ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) :=
    D.cube_subset hk (by linarith only [hH])
  set b : Vec d → ℝ := cmpBp p st pp with hb
  have hb3 : ∀ y, |b y| ≤ 3 * (15 / 2 * p.S.r n ^ (1 - 2 * p.K.tau p.α)) *
      vecEuclideanNorm pp := fun y =>
    stage3_Bp_le D.geom.roots (mul_nonneg (by norm_num) (Real.rpow_nonneg hr0 _))
      D.geom.root_radius pp y
  have hcont : ContinuousOn b W := by
    have haff := s2b_aff_bLip D.geom.roots (s2b_isBounded_window (latticePoint z0)
      (6 * substepScale p n (ν + 1))) hWU pp
    obtain ⟨K, hK, hlip⟩ := haff.lip
    have hc : ContinuousOn (UpdateStage2.s2Aff p st pp) W := by
      refine (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun x hx y hy => ?_).continuousOn
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK]
      exact hlip x hx y hy
    have hdot : Continuous fun y : Vec d => vecDot pp y := by
      unfold vecDot
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    have e : b = fun y => vecDot pp y - UpdateStage2.s2Aff p st pp y := by
      funext y
      simp only [UpdateStage2.s2Aff, hb]
      ring
    rw [e]
    exact hdot.continuousOn.sub hc
  have hbm : AEStronglyMeasurable b (volume.restrict W) := hcont.aestronglyMeasurable hWm
  have hdotm : MemLp (fun y => vecDot pp y) 2 (volume.restrict W) := by
    have h : ∀ i ∈ Finset.univ, MemLp (fun y : Vec d => pp i * y i) 2 (volume.restrict W) := by
      intro i _
      refine MemLp.const_mul ?_ (pp i)
      refine MemLp.of_bound (continuous_apply i).aestronglyMeasurable
        (|cellCenter p n z k i| + 7 / 4 * H) ?_
      filter_upwards [ae_restrict_mem hWm] with y hy
      have h := cmp_mem_cube.mp hy i
      rw [Real.norm_eq_abs]
      have h2 := abs_sub_abs_le_abs_sub (y i) (cellCenter p n z k i)
      linarith only [h, h2, hR]
    exact memLp_finsetSum _ h
  have huW : MemLp (u k) 2 (volume.restrict W) :=
    (D.cells k hk).1.mono_measure (Measure.restrict_mono_set _
      (stage3_cube_mono (by linarith only [hH])))
  set a : Vec d → ℝ := fun y => u k y - vecDot pp y with ha
  have haW : MemLp a 2 (volume.restrict W) := huW.sub hdotm
  have hα : 0 ≤ p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H * vecEuclideanNorm pp :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0 _) hH.le) (vecEuclideanNorm_nonneg _)
  have havg := D.affine k hk
  have e : cmpT p st (u k) pp = fun y => a y + b y := rfl
  have h := stage3_t_cell (a := a) (b := b) hWm hWfin hW0 hα haW haW.aestronglyMeasurable hbm
    (fun y _ => hb3 y) havg
  rw [e]
  refine ⟨h.1, h.2, ?_⟩
  have hb2 : MemLp b 2 (volume.restrict W) :=
    MemLp.of_bound hbm _ (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb3 y)
  exact haW.add hb2

/-- `∇π_W` vanishes off `W'` and `|∇π_W| ≤ d C_π / H`. -/
private theorem grad_weight (k : Fin d → ℤ) :
    (∀ y, y ∉ cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)) →
      classicalGradient (cmpCellWeight kit.partition (p.rShifted (n + 1))
        (cellCenter p n z k)) y = 0) ∧
    (∀ y, vecEuclideanNorm (classicalGradient (cmpCellWeight kit.partition (p.rShifted (n + 1))
        (cellCenter p n z k)) y) ≤ d * Cπ / p.rShifted (n + 1)) ∧
    Continuous (classicalGradient (cmpCellWeight kit.partition (p.rShifted (n + 1))
      (cellCenter p n z k))) := by
  set H := p.rShifted (n + 1) with hHdef
  have hH : 0 < H := D.side_pos
  set w := cmpCellWeight kit.partition H (cellCenter p n z k) with hw
  have hsm : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_cmpCellWeight D.partition _ _
  have hcomp : ∀ y i, |classicalGradient w y i| ≤ Cπ / H := by
    intro y i
    change |fderiv ℝ w y (basisVec i)| ≤ _
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ w y).le_opNorm _).trans ?_
    have h1 : ‖(basisVec i : Vec d)‖ ≤ 1 :=
      (norm_le_vecEuclideanNorm _).trans_eq (vecEuclideanNorm_basisVec i)
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (D.weight H hH _ y).1
  refine ⟨fun y hy => ?_, fun y => ?_, ?_⟩
  · have hnot : y ∉ tsupport w := by
      intro h
      have h' := tsupport_cmpCellWeight_subset D.partition hH (cellCenter p n z k) h
      exact hy (cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp h' i).trans_le
        (by linarith only [hH]))
    have h0 : fderiv ℝ w y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hnot (tsupport_fderiv_subset ℝ h)
    funext i
    change fderiv ℝ w y (basisVec i) = 0
    rw [h0]
    rfl
  · refine (vecEuclideanNorm_le_sum_abs _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hcomp y i).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  · refine continuous_pi fun i => ?_
    exact ((hsm.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem T_memLp (U : Set (Vec d)) :
    VecMemLp 2 U (cmpAT p st kit.partition n ν z z0 Pm F u) := by
  intro i
  have h : ∀ k ∈ cmpAS p n ν z z0 Pm, MemLp (fun y =>
      (cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y •
        classicalGradient (cmpCellWeight kit.partition (p.rShifted (n + 1))
          (cellCenter p n z k)) y) i) 2 (volume.restrict U) := by
    intro k hk
    have hk' := mem_cmpAS.mp hk
    set H := p.rShifted (n + 1) with hHdef
    set W := cube (cellCenter p n z k) (7 / 4 * H) with hW
    have hWm : MeasurableSet W := (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    obtain ⟨hg0, hgb, hgc⟩ := D.grad_weight k
    have hgrad : MemLp (fun y => classicalGradient (cmpCellWeight kit.partition H
        (cellCenter p n z k)) y i) ⊤ (volume.restrict W) :=
      memLp_top_of_bound ((continuous_apply i).comp hgc).aestronglyMeasurable (d * Cπ / H)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs]
          exact (abs_apply_le_vecEuclideanNorm _ i).trans (hgb y))
    have h1 := hgrad.mul (D.t_cell hk').2.2 (r := 2)
    have h2 := (memLp_indicator_iff_restrict hWm).mpr h1
    refine (h2.mono_measure Measure.restrict_le_self).ae_eq (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy]
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    · have h0 : classicalGradient (cmpCellWeight kit.partition H (cellCenter p n z k)) y = 0 :=
        hg0 y hy
      rw [indicator_of_notMem hy]
      simp only [h0, smul_zero, Pi.zero_apply]
  refine (memLp_finsetSum _ h).ae_eq (ae_of_all _ fun y => ?_)
  simp only [cmpAT, Finset.sum_apply]

/-- **The bound of `Σ_W t_W ∇π_W`** (Section 11). -/
theorem T_bound {S0 : Set (Vec d)}
    (hS0 : S0 ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :
    Real.sqrt (∫ x in S0, vecNormSq (cmpAT p st kit.partition n ν z z0 Pm F u x)) ≤
      cmpAC2 d Cπ CF * p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
        substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2) := by
  set S := substepScale p n (ν + 1) with hSdef
  set H := p.rShifted (n + 1) with hHdef
  set t := p.S.r n ^ (-(0.2 * p.K.tau p.α)) with ht
  have hS : 0 < S := D.scale_pos
  have hH : 0 < H := D.side_pos
  have hr1 : 1 ≤ p.S.r n := D.geom.one_le_r
  have hr0 : 0 < p.S.r n := zero_lt_one.trans_le hr1
  have hτ := D.geom.tau_pos
  have hCF := D.CF_nonneg
  have hCπ := D.Cπ_nonneg
  have ht0 : 0 ≤ t := Real.rpow_nonneg hr0.le _
  have hN0 : 0 ≤ S ^ (1 - (d : ℝ) / 2) := Real.rpow_nonneg hS.le _
  have hUfin : volume (eBall (latticePoint z0) (6 * S)) ≠ ⊤ :=
    (s2b_isBounded_window _ _).measure_lt_top.ne
  have hmem := D.T_memLp (eBall (latticePoint z0) (6 * S))
  have hint : IntegrableOn (fun y => vecNormSq (cmpAT p st kit.partition n ν z z0 Pm F u y)) S0 :=
    stage3_integrableOn_vecNormSq fun i => (hmem i).mono_measure
      (Measure.restrict_mono_set _ hS0)
  have h := stage3_T_bound (cmpAS p n ν z z0 Pm) (S := S0)
    (U := eBall (latticePoint z0) (6 * S)) (H := H) (C1 := d * Cπ)
    (κ := p.S.r n ^ (-(0.22 * p.K.tau p.α))) (b := 15 / 2 * p.S.r n ^ (1 - 2 * p.K.tau p.α))
    (K1 := CF * S ^ (1 - (d : ℝ))) hH (fun k => cellCenter p n z k)
    (fun k y => cmpT p st (u k) (cmpSlope H F (cellCenter p n z k)) y)
    (fun k y => classicalGradient (cmpCellWeight kit.partition H (cellCenter p n z k)) y)
    (fun k => cmpSlope H F (cellCenter p n z k))
    (fun k _ y hy => (D.grad_weight k).1 y hy) (fun k _ y => (D.grad_weight k).2.1 y)
    (fun k _ => (Foundations.PoincareForms.isOpen_cube _ _).measurableSet)
    (fun k hk => D.cube_subset (mem_cmpAS.mp hk) (by linarith only [hH])) hUfin
    (fun k hk => (D.t_cell (mem_cmpAS.mp hk)).1)
    (fun k hk => (D.t_cell (mem_cmpAS.mp hk)).2.1)
    (fun k hk => D.slope_le (mem_cmpAS.mp hk)) (m := 2 ^ d)
    (fun y => stage3_card_cubes_le hH (latticePoint z) y _) hint
  have hκ : p.S.r n ^ (-(0.22 * p.K.tau p.α)) ≤ t :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
  have hβ : 15 / 2 * p.S.r n ^ (1 - 2 * p.K.tau p.α) / H ≤ 15 / 2 * t := by
    rw [div_le_iff₀ hH]
    have h1 : p.S.r n ^ (1 - 2 * p.K.tau p.α) =
        p.S.r n ^ (-p.K.tau p.α) * p.S.r n ^ (1 - p.K.tau p.α) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    have h2 : p.S.r n ^ (-p.K.tau p.α) ≤ t :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
    have h3 := mul_le_mul h2 D.geom.side_large (Real.rpow_nonneg hr0.le _) ht0
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  have harith := cmpA_T_arith (d := d) (S := S) (a := S ^ (1 - (d : ℝ)))
    (N := S ^ (1 - (d : ℝ) / 2)) (t := t) (CF := CF) (C1 := d * Cπ) (Θ := cmpATheta d)
    (κ := p.S.r n ^ (-(0.22 * p.K.tau p.α)))
    (β := 15 / 2 * p.S.r n ^ (1 - 2 * p.K.tau p.α) / H)
    (V := volume.real (eBall (latticePoint z0) (6 * S))) hS (cmpATheta_nonneg d)
    (cmpA_N_sq hS d).symm (Real.rpow_nonneg hr0.le _) hκ
    (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hr0.le _)) hH.le) hβ
    (cmpA_volume_window _ hS)
  refine (Real.sqrt_le_sqrt (h.trans harith)).trans (le_of_eq ?_)
  rw [Real.sqrt_sq]
  · rfl
  · positivity

end CmpAData

end IsotropicDrift.UpdateCompareA
