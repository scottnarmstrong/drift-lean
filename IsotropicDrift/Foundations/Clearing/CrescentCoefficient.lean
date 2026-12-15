/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.CrescentChartSmall
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coefficient of the straightened crescent

Section 4 of an earlier version, proof step `e.annular.8`. The Dirichlet
form in straight coordinates has coefficient `DΦ (DΦ)ᵀ / |det DΦ|`, evaluated at the inverse image. Its Euclidean operator
distance from the identity is uniformly small.
-/

public section

open Set Filter PDE
open scoped Topology

namespace IsotropicDrift.Foundations.Clearing

open Poincare

variable {d : ℕ}

/-- Transpose on the native coordinate carrier, acting through the
Euclidean scalar product. -/
@[expose] noncomputable def euclideanTranspose (L : Vec d →L[ℝ] Vec d) : Vec d →L[ℝ] Vec d :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin d,
    (L (basisVec i) j) • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)

/-- The coordinate formula for the transposed differential. -/
theorem euclideanTranspose_apply (L : Vec d →L[ℝ] Vec d) (x : Vec d) (i : Fin d) :
    euclideanTranspose L x i = vecDot x (L (basisVec i)) := by
  simp only [euclideanTranspose, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, vecDot, mul_comm]

private theorem euclideanTranspose_id :
    euclideanTranspose (ContinuousLinearMap.id ℝ (Vec d)) = ContinuousLinearMap.id ℝ (Vec d) := by
  ext x i
  simp only [euclideanTranspose_apply, ContinuousLinearMap.id_apply, vecDot_basisVec_right]

/-- Transposition is continuous in the operator norm on the finite
dimensional space of native endomorphisms. -/
theorem continuous_euclideanTranspose :
    Continuous (euclideanTranspose (d := d)) := by
  let L : (Vec d →L[ℝ] Vec d) →ₗ[ℝ] (Vec d →L[ℝ] Vec d) :=
    { toFun := euclideanTranspose
      map_add' := by
        intro A B
        ext x i
        simp only [euclideanTranspose_apply, add_apply, vecDot, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a A
        ext x i
        simp only [RingHom.id_apply, euclideanTranspose_apply, smul_apply,
          Pi.smul_apply, smul_eq_mul, vecDot, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring) }
  exact L.continuous_of_finiteDimensional

/-- The pushed-forward energy coefficient evaluated at the physical point. -/
@[expose] noncomputable def pushedEnergyCoefficient (L : Vec d →L[ℝ] Vec d) :
    Vec d →L[ℝ] Vec d :=
  |L.det|⁻¹ • L.comp (euclideanTranspose L)

/-- The physical crescent's pushed-forward energy coefficient on
the straightened shell. -/
@[expose] noncomputable def straightenedCoefficient (T : CoordEquiv d) (β : Vec d)
    (x : Vec d) : Vec d →L[ℝ] Vec d :=
  pushedEnergyCoefficient (fderiv ℝ (crescentChart T β) (crescentChartInv T β x))

private theorem det_id :
    (ContinuousLinearMap.id ℝ (Vec d)).det = 1 :=
  LinearMap.det_id

private theorem pushedEnergyCoefficient_id :
    pushedEnergyCoefficient (ContinuousLinearMap.id ℝ (Vec d)) =
      ContinuousLinearMap.id ℝ (Vec d) := by
  simp only [pushedEnergyCoefficient, det_id, abs_one, inv_one, one_smul, euclideanTranspose_id,
    ContinuousLinearMap.id_comp]

private theorem continuousAt_pushedEnergyCoefficient :
    ContinuousAt (pushedEnergyCoefficient (d := d)) (ContinuousLinearMap.id ℝ (Vec d)) := by
  have hdet : Continuous (fun L : Vec d →L[ℝ] Vec d => L.det) := ContinuousLinearMap.continuous_det
  have h0 : |(ContinuousLinearMap.id ℝ (Vec d)).det| ≠ 0 := by
    rw [det_id, abs_one]
    exact one_ne_zero
  have hprod : Continuous (fun L : Vec d →L[ℝ] Vec d => L.comp (euclideanTranspose L)) :=
    (ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Vec d)).continuous₂.comp
      (continuous_id.prodMk continuous_euclideanTranspose)
  exact ((hdet.abs.continuousAt).inv₀ h0).smul hprod.continuousAt

private theorem exists_coefficient_neighborhood {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > 0, ∀ D : Vec d →L[ℝ] Vec d,
      ‖D - ContinuousLinearMap.id ℝ (Vec d)‖ < a →
        ∀ ξ : Vec d, vecEuclideanNorm (pushedEnergyCoefficient D ξ - ξ) ≤ δ * vecEuclideanNorm ξ := by
  let M : Vec d →L[ℝ] Vec d := ContinuousLinearMap.id ℝ (Vec d)
  let ε := δ / (1 + Real.sqrt (d : ℝ))
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hcont : ContinuousAt (pushedEnergyCoefficient (d := d)) M :=
    continuousAt_pushedEnergyCoefficient
  have hmem : pushedEnergyCoefficient M ∈ Metric.ball M ε := by
    change pushedEnergyCoefficient (ContinuousLinearMap.id ℝ (Vec d)) ∈ _
    rw [pushedEnergyCoefficient_id]
    exact Metric.mem_ball_self hε
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem))
  refine ⟨a, ha, fun D hd ξ => ?_⟩
  have hD : D ∈ Metric.ball M a := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hd
  have hC : pushedEnergyCoefficient D ∈ Metric.ball M ε := hsub hD
  have hn : ‖pushedEnergyCoefficient D - M‖ < ε := by
    rwa [Metric.mem_ball, dist_eq_norm] at hC
  have h1 := vecEuclideanNorm_le_sqrt_natCast_mul_norm (pushedEnergyCoefficient D ξ - ξ)
  have h2 : ‖pushedEnergyCoefficient D ξ - ξ‖ ≤ ε * vecEuclideanNorm ξ :=
    ((pushedEnergyCoefficient D - M).le_opNorm ξ).trans
      (mul_le_mul hn.le (norm_le_vecEuclideanNorm ξ) (norm_nonneg _) hε.le)
  have h3 : Real.sqrt (d : ℝ) * ε ≤ δ := by
    dsimp only [ε]
    rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + Real.sqrt (d : ℝ))]
    nlinarith only [hδ]
  calc
    _ ≤ _ := h1
    _ ≤ Real.sqrt (d : ℝ) * (ε * vecEuclideanNorm ξ) :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = (Real.sqrt (d : ℝ) * ε) * vecEuclideanNorm ξ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (vecEuclideanNorm_nonneg _)

/-- Uniform smallness in the Euclidean operator norm on every straightened
crescent, for the actual transformed coefficient of Section 4 of an earlier version. -/
theorem eventually_straightenedCoefficient_sub_id_bound (q : ℝ) (hq : 1 < q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : (Vec d →L[ℝ] Vec d) × Vec d in
        𝓝 (ContinuousLinearMap.id ℝ (Vec d), 0),
      ∀ (T : CoordEquiv d) (β : Vec d), p = (T.toContinuousLinearMap, β) →
        vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2 →
        ∀ (I : Finset (Fin d)), ∀ x ∈ orthantShell I q, ∀ ξ : Vec d,
          vecEuclideanNorm (straightenedCoefficient T β x ξ - ξ) ≤ δ * vecEuclideanNorm ξ := by
  obtain ⟨a, ha, hbound⟩ := exists_coefficient_neighborhood (d := d) hδ
  filter_upwards [eventually_norm_fderiv_crescentChart_sub_id_lt q hq ha]
    with p hp T β hpar hsmall I x hx ξ
  have ht := roundAnnulus_subset_paddedClosedShell (d := d) hq
  have hB := mapsTo_crescentChartInv hq T β I
    (fun y hy => crescent_enclosure_of_small T β hq hsmall (ht hy)) hx
  have hd := hp T β hpar _ (ht hB.1)
  exact hbound _ hd ξ

end IsotropicDrift.Foundations.Clearing
