/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareA.Data
public import IsotropicDrift.Proofs.UpdateStage3.FluxSum
import IsotropicDrift.Proofs.UpdateCompareA.Budget
import IsotropicDrift.Proofs.UpdateCompetitor.Indices
import IsotropicDrift.Proofs.UpdateCompetitor.Bounds
import IsotropicDrift.Proofs.UpdateStage3.Tools
import IsotropicDrift.Proofs.UpdateStage3.Decomp
import IsotropicDrift.Proofs.UpdateStage2b.Data
import IsotropicDrift.Proofs.UpdateStage3.RfBound
import IsotropicDrift.Proofs.UpdateStage3.TwoRegion
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The error terms of `e.upd.compare` in `L²` (Section 11)

The constants `c₁, …, c₄` of the error budget, the fields `F - Σ_W π_W p_W` (`cmpARf`) and
`Σ_W t_W ∇π_W` (`cmpAT`), and for the data `CmpAData` the bounds of `F - Σ_W π_W p_W` and of the
remainder `ℛ₀` of `e.upd.expand` by a constant times `r^{-0.2τ} S^{1-d/2}`. The other two
bounds are in `TermsCells.lean` and `Flux.lean`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2b
  IsotropicDrift.UpdateStage3

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

/-- `Θ = |B_6|`, so that `|B_{6S}(z₀)| = Θ S^d`. -/
@[expose] noncomputable def cmpATheta (d : ℕ) : ℝ := volume.real (eBall (0 : Vec d) 6)

/-- The constant of `F - Σ_W π_W p_W`. -/
@[expose] noncomputable def cmpAC1 (d : ℕ) (Cπ CF Cv : ℝ) : ℝ :=
  CF * Real.sqrt ((2 ^ d * Cπ) ^ 2 * (1.5 * Real.sqrt d) * cmpATheta d +
    (1 + 2 ^ d * Cπ) ^ 2 * Cv)

/-- The constant of `Σ_W t_W ∇π_W`. -/
@[expose] noncomputable def cmpAC2 (d : ℕ) (Cπ CF : ℝ) : ℝ :=
  Real.sqrt 1016 * 2 ^ d * (d * Cπ) * CF * Real.sqrt (cmpATheta d)

/-- The constant of the remainder `ℛ₀`. -/
@[expose] noncomputable def cmpAC3 (d : ℕ) (CF Cv Cx : ℝ) : ℝ :=
  Cx * CF * Real.sqrt (cmpATheta d + Cv)

/-- The constant of the flux. -/
@[expose] noncomputable def cmpAC4 (d : ℕ) (Cπ CF : ℝ) : ℝ :=
  max (stage3FluxConst d Cπ Cπ) 0 * 2 ^ d * CF * Real.sqrt (cmpATheta d)

theorem cmpATheta_nonneg (d : ℕ) : 0 ≤ cmpATheta d := ENNReal.toReal_nonneg

/-- `|B_{6S}(z)| = Θ S^d`. -/
theorem cmpA_volume_window (z : Vec d) {S : ℝ} (hS : 0 < S) :
    volume.real (eBall z (6 * S)) = cmpATheta d * S ^ d := by
  have h := volume_eBall_scale (0 : Vec d) z (by norm_num : (0 : ℝ) < 6)
    (by positivity : 0 < 6 * S)
  rw [mul_div_cancel_left₀ S (by norm_num : (6 : ℝ) ≠ 0)] at h
  unfold cmpATheta Measure.real
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hS.le _), mul_comm]

variable {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d}
  {ω : Realization d} {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {σ CF Cπ : ℝ}
  {dlam : Label d → Vec d → Vec d} {V F : Vec d → Vec d} {u : (Fin d → ℤ) → Vec d → ℝ}
  {Du q : (Fin d → ℤ) → Vec d → Vec d}

/-- The set `𝒮'` as a finite set. -/
noncomputable def cmpAS (p : ConstructionParams d) (n ν : ℕ) (z z0 : Fin d → ℤ)
    (Pm : Set (Vec d)) : Finset (Fin d → ℤ) :=
  (finite_cmpCells p n ν z z0 Pm).toFinset

theorem mem_cmpAS {k : Fin d → ℤ} :
    k ∈ cmpAS p n ν z z0 Pm ↔ k ∈ cmpCells p n ν z z0 Pm :=
  (finite_cmpCells p n ν z z0 Pm).mem_toFinset

/-- `F - Σ_{W∈𝒮'} π_W p_W`. -/
@[expose] noncomputable def cmpARf (p : ConstructionParams d) (π : Vec d → ℝ) (n ν : ℕ)
    (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (F : Vec d → Vec d) (y : Vec d) : Vec d :=
  F y - ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
    cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
      cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)

/-- `Σ_{W∈𝒮'} t_W ∇π_W`. -/
@[expose] noncomputable def cmpAT (p : ConstructionParams d) (st : State d) (π : Vec d → ℝ)
    (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (F : Vec d → Vec d)
    (u : (Fin d → ℤ) → Vec d → ℝ) (y : Vec d) : Vec d :=
  ∑ k ∈ cmpAS p n ν z z0 Pm,
    cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y •
      classicalGradient (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y

namespace CmpAData

variable (D : CmpAData p κ kit st ω n ν z z0 Pm σ CF Cπ dlam V F u Du q)
include D

/-- The cubes `W' = x_W + (7/4) H □₀` of the cells of `𝒮'` lie in `U`. -/
theorem cube_subset {k : Fin d → ℤ} (hk : k ∈ cmpCells p n ν z z0 Pm) {R : ℝ}
    (hR : R ≤ 2 * p.rShifted (n + 1)) :
    cube (cellCenter p n z k) R ⊆
      eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) :=
  (stage3_cube_mono hR).trans (stage3_cell_cube_subset hk D.side_pos)

theorem slope_le {k : Fin d → ℤ} (hk : k ∈ cmpCells p n ν z z0 Pm) :
    vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤
      CF * substepScale p n (ν + 1) ^ (1 - (d : ℝ)) :=
  stage3_slope_le hk D.side_pos (UpdateCompetitor.cmp_continuousOn_of_sqrt D.F_holder) D.F_bound

/-- `Σ_W π_W p_W ∈ L²(U)`. -/
theorem slopeSum_memLp (U : Set (Vec d)) : VecMemLp 2 U
    (fun y => ∑ k ∈ cmpAS p n ν z z0 Pm,
      cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) y •
        cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) := by
  intro i
  have h : ∀ k ∈ cmpAS p n ν z z0 Pm, MemLp (fun y =>
      (cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) y •
        cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) i) 2 (volume.restrict U) := by
    intro k _
    have hQ := Foundations.PoincareForms.isOpenBoundedConvexDomain_cube (cellCenter p n z k)
      (2 * p.rShifted (n + 1))
    have hfin : IsFiniteMeasure
        (volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))) :=
      hQ.isFiniteMeasure_volumeOn
    exact D.weight_memLp (G := fun _ => cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))
      (fun j => memLp_const _) U i
  refine (memLp_finsetSum _ h).ae_eq (ae_of_all _ fun y => ?_)
  simp only [Finset.sum_apply]

theorem rf_memLp : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (cmpARf p kit.partition n ν z z0 Pm F) := by
  intro i
  refine ((D.F_memLp i).sub (D.slopeSum_memLp _ i)).ae_eq (ae_of_all _ fun y => ?_)
  have e := stage3_slopeSum_eq p kit.partition n ν z z0 Pm F (cmpAS p n ν z z0 Pm)
    (fun k => mem_cmpAS) y
  simp only [Pi.sub_apply, cmpARf, e]

/-- **The bound of `F - Σ_W π_W p_W`** (Section 11). -/
theorem rf_bound {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hvol : volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
        (p.rShifted (n + 1)) ∩ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) ≤
      ENNReal.ofReal (Cv * (p.S.capN (n + 8) : ℝ) * p.rShifted (n + 1) *
        substepScale p n (ν + 1) ^ (d - 1)))
    {S0 : Set (Vec d)} (hS0 : S0 ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (hS0m : MeasurableSet S0) :
    Real.sqrt (∫ x in S0, vecNormSq (cmpARf p kit.partition n ν z z0 Pm F x)) ≤
      cmpAC1 d Cπ CF Cv * p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
        substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2) := by
  set S := substepScale p n (ν + 1) with hSdef
  set H := p.rShifted (n + 1) with hHdef
  set t := p.S.r n ^ (-(0.2 * p.K.tau p.α)) with ht
  have hS : 0 < S := D.scale_pos
  have hH : 0 < H := D.side_pos
  have hd1 : 1 ≤ d := by have := D.dim; omega
  have hr0 : 0 ≤ p.S.r n := zero_le_one.trans D.geom.one_le_r
  have hCF := D.CF_nonneg
  have ha0 : 0 ≤ S ^ (1 - (d : ℝ)) := Real.rpow_nonneg hS.le _
  have hh0 : 0 ≤ S ^ (1 / 2 - (d : ℝ)) := Real.rpow_nonneg hS.le _
  have ht0 : 0 ≤ t := Real.rpow_nonneg hr0 _
  have hN0 : 0 ≤ S ^ (1 - (d : ℝ) / 2) := Real.rpow_nonneg hS.le _
  have hUfin : volume (eBall (latticePoint z0) (6 * S)) ≠ ⊤ :=
    (s2b_isBounded_window _ _).measure_lt_top.ne
  have hW0 : 0 ≤ Cv * (p.S.capN (n + 8) : ℝ) * H * S ^ (d - 1) := by positivity
  have h := stage3_rf_budget (π := kit.partition) (by omega : 0 < d) D.partition D.Cπ_nonneg
    D.profile p n ν z z0 Pm hH (F := F) (K1 := CF * S ^ (1 - (d : ℝ)))
    (K2 := CF * S ^ (1 / 2 - (d : ℝ))) (mul_nonneg hCF ha0) (mul_nonneg hCF hh0)
    D.F_bound D.F_holder hS0 hS0m hUfin
    (fun i => (D.rf_memLp i).mono_measure (Measure.restrict_mono_set _ hS0))
    (V := cmpATheta d * S ^ d) (le_of_eq (cmpA_volume_window _ hS)) hW0 hvol
  have htsq : t ^ 2 = p.S.r n ^ (-(0.4 * p.K.tau p.α)) := cmpA_t_sq hr0
  have harith := cmpA_rf_arith (d := d) (S := S) (H := H) (a := S ^ (1 - (d : ℝ)))
    (h := S ^ (1 / 2 - (d : ℝ))) (N := S ^ (1 - (d : ℝ) / 2)) (t := t) (CF := CF) (Cπ := Cπ)
    (Cv := Cv) (Θ := cmpATheta d) (κ := (p.S.capN (n + 8) : ℝ)) hS hH.le hCv
    (cmpATheta_nonneg d) (cmpA_N_sq hS d).symm (cmpA_half_sq hS d) hd1
    (htsq ▸ D.geom.side_ratio) (htsq ▸ D.geom.count_ratio)
  refine (Real.sqrt_le_sqrt (h.trans harith)).trans (le_of_eq ?_)
  rw [Real.sqrt_sq]
  · rfl
  · positivity

/-- **The bound of the remainder `ℛ₀`** (Section 11). -/
theorem R_bound {Cv Cx : ℝ} (hCv : 0 ≤ Cv) (hCx : 0 ≤ Cx)
    (hvol : volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
        (p.rShifted (n + 1)) ∩ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) ≤
      ENNReal.ofReal (Cv * (p.S.capN (n + 8) : ℝ) * p.rShifted (n + 1) *
        substepScale p n (ν + 1) ^ (d - 1)))
    {R : Vec d → Vec d}
    (hR2 : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) R)
    (hR : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      vecEuclideanNorm (R y) ≤ Cx * CF * (1 + n) * substepScale p n (ν + 1) ^ (1 - (d : ℝ)) ∧
      (y ∉ cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1)) →
        vecEuclideanNorm (R y) ≤ Cx * CF * p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
          substepScale p n (ν + 1) ^ (1 - (d : ℝ))))
    {S0 : Set (Vec d)} (hS0 : S0 ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (hS0m : MeasurableSet S0) :
    Real.sqrt (∫ x in S0, vecNormSq (R x)) ≤
      cmpAC3 d CF Cv Cx * (1 + n) * p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
        substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2) := by
  set S := substepScale p n (ν + 1) with hSdef
  set H := p.rShifted (n + 1) with hHdef
  set t := p.S.r n ^ (-(0.2 * p.K.tau p.α)) with ht
  have hS : 0 < S := D.scale_pos
  have hH : 0 < H := D.side_pos
  have hr0 : 0 ≤ p.S.r n := zero_le_one.trans D.geom.one_le_r
  have hd1 : 1 ≤ d := by have := D.dim; omega
  have hCF := D.CF_nonneg
  have ht0 : 0 ≤ t := Real.rpow_nonneg hr0 _
  have hN0 : 0 ≤ S ^ (1 - (d : ℝ) / 2) := Real.rpow_nonneg hS.le _
  have hUfin : volume (eBall (latticePoint z0) (6 * S)) ≠ ⊤ :=
    (s2b_isBounded_window _ _).measure_lt_top.ne
  have hW0 : 0 ≤ Cv * (p.S.capN (n + 8) : ℝ) * H * S ^ (d - 1) := by positivity
  have h := stage3_sq_strip_ae (U := eBall (latticePoint z0) (6 * S)) (S := S0) (P := Pm)
    (G := R) (a1 := Cx * CF * t * S ^ (1 - (d : ℝ)))
    (a2 := Cx * CF * (1 + n) * S ^ (1 - (d : ℝ))) (V := cmpATheta d * S ^ d) hH.le hS0 hS0m
    hUfin (fun i => (hR2 i).mono_measure (Measure.restrict_mono_set _ hS0))
    ((ae_restrict_of_ae_restrict_of_subset hS0 hR).mono fun y hy => hy.2)
    ((ae_restrict_of_ae_restrict_of_subset hS0 hR).mono fun y hy => hy.1)
    (le_of_eq (cmpA_volume_window _ hS)) hW0 hvol
  have htsq : t ^ 2 = p.S.r n ^ (-(0.4 * p.K.tau p.α)) := cmpA_t_sq hr0
  have harith := cmpA_R_arith (d := d) (S := S) (H := H) (a := S ^ (1 - (d : ℝ)))
    (N := S ^ (1 - (d : ℝ) / 2)) (t := t) (M := Cx * CF) (Cv := Cv) (Θ := cmpATheta d)
    (κ := (p.S.capN (n + 8) : ℝ)) (n := (n : ℝ)) (V := cmpATheta d * S ^ d) hS hCv
    (cmpATheta_nonneg d) (cmpA_N_sq hS d).symm hd1 (htsq ▸ D.geom.count_ratio)
    (Nat.cast_nonneg n) rfl
  refine (Real.sqrt_le_sqrt (h.trans harith)).trans (le_of_eq ?_)
  rw [Real.sqrt_sq]
  · rfl
  · positivity

end CmpAData

end IsotropicDrift.UpdateCompareA
