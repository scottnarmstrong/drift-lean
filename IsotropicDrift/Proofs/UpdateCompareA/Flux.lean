/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareA.Terms
import IsotropicDrift.Proofs.UpdateCompareA.Budget
import IsotropicDrift.Proofs.UpdateStage2b.Data
import IsotropicDrift.Proofs.UpdateStage3.CellFlux
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import IsotropicDrift.Proofs.UpdateStage3.Overlap
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The flux part of the cell sum (Section 11)

For the data `CmpAData` and `w ∈ H¹₀(U)` constant on every ball `B_β(3.20)`:
`|Σ_W ∫ π_W (𝐪_W - σ p_W)·∇w| ≤ C r^{-0.2τ} S^{1-d/2} ‖∇w‖_{L²(U)}`, by `stage3_flux_cells`
(the flux part of `e.upd.H` and flattening on the clean cells; `𝐪_W = σ p_W` on the masked ones).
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

/-- **The flux part of the cell sum** (Section 11): for `w ∈ H¹₀(U)` constant on every ball
`B_β(3.20)`. -/
theorem flux_bound (w : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))))
    (hconst : ∀ γ ∈ st.labels, ∃ c : ℝ, ∀ᵐ x ∂volume,
      x ∈ eBall γ.center (3.20 * (cRad d * γ.radius)) → w.toH1Function.toFun x = c) :
    |∑ k ∈ cmpAS p n ν z z0 Pm, ∫ x in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
        cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) x *
          vecDot (q k x - σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))
            (w.toH1Function.grad x)| ≤
      cmpAC4 d Cπ CF * p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
        substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2) *
        Real.sqrt (∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
          vecNormSq (w.toH1Function.grad x)) := by
  let S := substepScale p n (ν + 1)
  set H := p.rShifted (n + 1) with hHdef
  set t := p.S.r n ^ (-(0.2 * p.K.tau p.α)) with ht
  have hS : 0 < S := D.scale_pos
  have hH : 0 < H := D.side_pos
  have hr1 : 1 ≤ p.S.r n := D.geom.one_le_r
  have hr0 : 0 ≤ p.S.r n := zero_le_one.trans hr1
  have hτ := D.geom.tau_pos
  have hCF := D.CF_nonneg
  have hCπ := D.Cπ_nonneg
  have hUfin : volume (eBall (latticePoint z0) (6 * S)) ≠ ⊤ :=
    (s2b_isBounded_window _ _).measure_lt_top.ne
  have hdb : ∀ k ∈ cmpAS p n ν z z0 Pm, ∀ x i,
      |fderiv ℝ (cmpCellWeight kit.partition H (cellCenter p n z k)) x (basisVec i)| ≤
        Cπ / H := by
    intro k _ x i
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ _ x).le_opNorm _).trans ?_
    have h1 : ‖(basisVec i : Vec d)‖ ≤ 1 :=
      (norm_le_vecEuclideanNorm _).trans_eq (vecEuclideanNorm_basisVec i)
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (D.weight H hH _ x).1
  have h := stage3_flux_cells (cmpAS p n ν z z0 Pm) (κ := κ) (p := p) (N := n)
    (H0 := st.labels) (kit := kit) D.adm D.sampling D.flat hH
    (U := eBall (latticePoint z0) (6 * S)) w (fun k => cellCenter p n z k)
    (fun k hk => D.cube_subset (mem_cmpAS.mp hk) (by linarith only [hH]))
    (fun k hk => D.cube_subset (mem_cmpAS.mp hk) le_rfl) hconst
    (fun k => cmpCellWeight kit.partition H (cellCenter p n z k))
    (fun k _ => contDiff_cmpCellWeight D.partition _ _)
    (fun k _ => hasCompactSupport_cmpCellWeight D.partition hH _)
    (fun k _ y hy => by
      have h' := tsupport_cmpCellWeight_subset D.partition hH (cellCenter p n z k) hy
      exact cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp h' i).trans_le (by linarith only [hH]))
    (C1 := Cπ) (C2 := Cπ) hdb (fun k _ x i j => (D.weight H hH _ x).2 i j) q
    (fun k => cmpSlope H F (cellCenter p n z k)) (σ := σ)
    (κ' := p.S.r n ^ (-(0.22 * p.K.tau p.α))) (Real.rpow_nonneg hr0 _) Pm
    (fun k hk hm x => D.flux_masked k (mem_cmpAS.mp hk) hm x)
    (fun k hk => D.flux_memLp (mem_cmpAS.mp hk))
    (fun k hk ψ => D.flux_solenoidal k (mem_cmpAS.mp hk) ψ)
    (fun k hk hm s => D.flux_H k (mem_cmpAS.mp hk) hm s) (m := 2 ^ d)
    (fun y => stage3_card_cubes_le (by positivity : (0 : ℝ) < H) (latticePoint z) y _)
  have hKc : stage3FluxConst d Cπ Cπ ≤ max (stage3FluxConst d Cπ Cπ) 0 := le_max_left _ _
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hKc (Real.rpow_nonneg hr0 _)) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).trans ?_)
  have hm0 : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_mul hm0, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hSg : ∑ k ∈ cmpAS p n ν z z0 Pm,
      vecEuclideanNorm (cmpSlope H F (cellCenter p n z k)) ^ 2 *
        volume.real (cube (cellCenter p n z k) (7 / 4 * H)) ≤
      (CF * S ^ (1 - (d : ℝ))) ^ 2 * (((2 ^ d : ℕ) : ℝ) * (cmpATheta d * S ^ d)) := by
    have h1 : ∀ k ∈ cmpAS p n ν z z0 Pm,
        vecEuclideanNorm (cmpSlope H F (cellCenter p n z k)) ^ 2 *
          volume.real (cube (cellCenter p n z k) (7 / 4 * H)) ≤
        (CF * S ^ (1 - (d : ℝ))) ^ 2 * volume.real (cube (cellCenter p n z k) (7 / 4 * H)) :=
      fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _)
        (D.slope_le (mem_cmpAS.mp hk)) 2) ENNReal.toReal_nonneg
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hov := stage3_overlap_integral (cmpAS p n ν z z0 Pm)
      (U := eBall (latticePoint z0) (6 * S))
      (fun k => cube (cellCenter p n z k) (7 / 4 * H))
      (fun k _ => (Foundations.PoincareForms.isOpen_cube _ _).measurableSet)
      (fun k hk => D.cube_subset (mem_cmpAS.mp hk) (by linarith only [hH]))
      (g := fun _ => (1 : ℝ)) (integrableOn_const hUfin) (fun _ => zero_le_one) (m := 2 ^ d)
      (fun y => stage3_card_cubes_le hH (latticePoint z) y _)
    simp only [setIntegral_const, smul_eq_mul, mul_one] at hov
    rwa [cmpA_volume_window _ hS] at hov
  have hκ : p.S.r n ^ (-(0.22 * p.K.tau p.α)) ≤ t :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
  exact cmpA_flux_arith (d := d) (S := S) (a := S ^ (1 - (d : ℝ)))
    (N := S ^ (1 - (d : ℝ) / 2)) (t := t) (CF := CF)
    (Kc := max (stage3FluxConst d Cπ Cπ) 0)
    (Θ := cmpATheta d) (κ := p.S.r n ^ (-(0.22 * p.K.tau p.α))) (cmpATheta_nonneg d)
    (cmpA_N_sq hS d).symm (Real.rpow_nonneg hS.le _) hCF (le_max_right _ _)
    (Real.rpow_nonneg hr0 _) hκ hSg

/-- The flux bound for every `H¹₀(U)` function with the gradient of such a `w`. -/
theorem flux_bound_of_grad
    (w : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))))
    (hconst : ∀ γ ∈ st.labels, ∃ c : ℝ, ∀ᵐ x ∂volume,
      x ∈ eBall γ.center (3.20 * (cRad d * γ.radius)) → w.toH1Function.toFun x = c)
    (v : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))))
    (hv : ∀ᵐ x ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      v.toH1Function.grad x = w.toH1Function.grad x) :
    |∑ k ∈ cmpAS p n ν z z0 Pm, ∫ x in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
        vecDot (cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) x •
          (q k x - σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)))
          (v.toH1Function.grad x)| ≤
      cmpAC4 d Cπ CF * (p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
        substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2)) *
        Real.sqrt (∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
          vecNormSq (v.toH1Function.grad x)) := by
  have hsum : ∑ k ∈ cmpAS p n ν z z0 Pm,
        ∫ x in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
          vecDot (cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) x •
            (q k x - σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)))
            (v.toH1Function.grad x) =
      ∑ k ∈ cmpAS p n ν z z0 Pm,
        ∫ x in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
          cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) x *
            vecDot (q k x - σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))
              (w.toH1Function.grad x) := by
    refine Finset.sum_congr rfl fun k hk => integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (D.cube_subset (mem_cmpAS.mp hk) le_rfl) hv] with x hx
    rw [hx]
    exact stage3_vecDot_smul_left _ _ _
  have hnorm : ∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
        vecNormSq (v.toH1Function.grad x) =
      ∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
        vecNormSq (w.toH1Function.grad x) :=
    integral_congr_ae (hv.mono fun x hx => by simp only [hx])
  rw [hsum, hnorm, ← mul_assoc]
  exact D.flux_bound w hconst

end CmpAData

end IsotropicDrift.UpdateCompareA
