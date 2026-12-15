/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareA.Data
import IsotropicDrift.Proofs.UpdateStage2b.Data
import IsotropicDrift.Proofs.UpdateStage2b.Components
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.UpdateStage3.CauchySchwarz
import IsotropicDrift.Proofs.UpdateStage3.NearIdentity
import IsotropicDrift.Proofs.UpdateStage3.RfBound
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The coefficient on the integrand of the energy identity (Section 11)

For the data `CmpAData`: `A = a_n^Z` is near the identity a.e. off any set containing the old
obstacle a.e.; the fields `(A - σ Id) G` and `A G` over `U ∖ H(3.20)`; and the integrability of
the cell masses `π_W ∇u_{W,j}·f`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2b
  IsotropicDrift.UpdateStage3

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

/-- `|G| ≤ |H|` a.e. gives `∫ |G|² ≤ ρ²` when `‖H‖_{L²} ≤ ρ`. -/
private theorem cmpA_sq_le {S : Set (Vec d)} {G H : Vec d → Vec d} (hG : VecMemLp 2 S G)
    (hH : VecMemLp 2 S H)
    (h : ∀ᵐ x ∂volume.restrict S, vecEuclideanNorm (G x) ≤ vecEuclideanNorm (H x)) {ρ : ℝ}
    (hρ : Real.sqrt (∫ x in S, vecNormSq (H x)) ≤ ρ) :
    ∫ x in S, vecNormSq (G x) ≤ ρ ^ 2 := by
  have h1 : ∫ x in S, vecNormSq (G x) ≤ ∫ x in S, vecNormSq (H x) := by
    refine integral_mono_ae (stage3_integrableOn_vecNormSq hG)
      (stage3_integrableOn_vecNormSq hH) (h.mono fun x hx => ?_)
    have e : ∀ w : Vec d, vecNormSq w = vecEuclideanNorm w ^ 2 := fun w => by
      unfold vecEuclideanNorm
      exact (Real.sq_sqrt (vecNormSq_nonneg _)).symm
    change vecNormSq (G x) ≤ vecNormSq (H x)
    rw [e, e]
    exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hx 2
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => vecNormSq_nonneg _)] at h2
  exact h1.trans h2

variable {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d}
  {ω : Realization d} {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {σ CF Cπ : ℝ}
  {dlam : Label d → Vec d → Vec d} {V F : Vec d → Vec d} {u : (Fin d → ℤ) → Vec d → ℝ}
  {Du q : (Fin d → ℤ) → Vec d → Vec d}

namespace CmpAData

variable (D : CmpAData p κ kit st ω n ν z z0 Pm σ CF Cπ dlam V F u Du q)
include D

/-- `A` is near the identity a.e. on `U ∖ E` when `E` contains the old obstacle a.e. -/
theorem near_off {E : Set (Vec d)} (hE : MeasurableSet E)
    (hZE : ∀ᵐ x ∂volume, x ∈ closure (oldObstacle p st.labels) → x ∈ E) :
    ∀ᵐ x ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) \ E),
      (∀ ξ, vecNormSq ξ / 2 ≤ vecDot ξ (matVecMul (trialCoeff σ Pm st ω x) ξ)) ∧
      ∀ ξ, vecEuclideanNorm (matVecMul (trialCoeff σ Pm st ω x) ξ) ≤
        2 * vecEuclideanNorm ξ := by
  have hUm : MeasurableSet (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :=
    (s2b_isOpen_window _ _).measurableSet
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (sdiff_subset (s := eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (t := E))
    D.near, ae_restrict_of_ae hZE, ae_restrict_mem (hUm.diff hE)] with x h1 h2 h3
  exact h1 fun hx => h3.2 (h2 hx)

/-- `(A - σ Id) G` on `U ∖ H(3.20)`: it vanishes on the mask and `|A - σ Id| ≤ 4 c_eff ≤ 1`
off it. -/
theorem sub_sigma_bound {G : Vec d → Vec d}
    (hG : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) G)
    (hAG : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
      (fun x => matVecMul (trialCoeff σ Pm st ω x) (G x))) {ρ : ℝ}
    (hρ : Real.sqrt (∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) \
      fillBalls st.labels 3.20, vecNormSq (G x)) ≤ ρ) :
    ∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) \
        fillBalls st.labels 3.20,
      vecNormSq (matVecMul (trialCoeff σ Pm st ω x) (G x) - σ • G x) ≤ ρ ^ 2 := by
  set U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) with hU
  have hsub : U \ fillBalls st.labels 3.20 ⊆ U := sdiff_subset
  have hsub' : U \ fillBalls st.labels 3.20 ⊆ U \ ballUnion 1.60 st.labels := by
    refine fun x hx => ⟨hx.1, fun h => hx.2 ?_⟩
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp h
    have hr := (D.adm.1.1 β hβ).1
    have hc : 1 ≤ cRad d := by
      unfold cRad
      have h12 : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [h12]
    have hm := mul_le_mul_of_nonneg_right hc hr.le
    have hx' : vecEuclideanNorm (x - β.center) < 1.60 * β.radius := hxβ
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius)
    linarith only [hx', hm, hr]
  refine cmpA_sq_le (G := fun x => matVecMul (trialCoeff σ Pm st ω x) (G x) - σ • G x) (H := G)
    (fun i => (((hAG i).sub ((hG i).const_mul σ))).mono_measure
      (Measure.restrict_mono_set _ hsub))
    (fun i => (hG i).mono_measure (Measure.restrict_mono_set _ hsub)) ?_ hρ
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' D.close] with x hx
  by_cases hxP : x ∈ Pm
  · have e0 : trialCoeff σ Pm st ω x = σ • (1 : Mat d) := by
      simp only [trialCoeff, hxP, ite_true]
    have h0 : matVecMul (trialCoeff σ Pm st ω x) (G x) - σ • G x = 0 := by
      rw [e0]
      change (σ • (1 : Mat d)).mulVec (G x) - σ • G x = 0
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    rw [h0, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact vecEuclideanNorm_nonneg _
  · have e0 : trialCoeff σ Pm st ω x = st.coeff ω x := by
      simp only [trialCoeff, hxP, ite_false]
    rw [e0]
    refine (stage3_norm_sub_sigma_le hx (G x)).trans
      (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) ?_)
    linarith only [D.sigma, D.cEff_le]

/-- `‖A G‖_{L²(U ∖ H(3.20))} ≤ 2 ‖G‖_{L²(U ∖ H(3.20))}`. -/
theorem mul_bound {G : Vec d → Vec d}
    (hG : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) G)
    (hAG : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
      (fun x => matVecMul (trialCoeff σ Pm st ω x) (G x))) {ρ : ℝ}
    (hρ : Real.sqrt (∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) \
      fillBalls st.labels 3.20, vecNormSq (G x)) ≤ ρ) :
    ∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) \
        fillBalls st.labels 3.20,
      vecNormSq (matVecMul (trialCoeff σ Pm st ω x) (G x)) ≤ (2 * ρ) ^ 2 := by
  set U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) with hU
  have hsub : U \ fillBalls st.labels 3.20 ⊆ U := sdiff_subset
  have hKm : MeasurableSet (fillBalls st.labels 3.20) :=
    (s2b_isOpen_fill st.labels 3.20).measurableSet
  have hnear := D.near_off hKm (D.geom.obstacle.1.mono fun x h hx => (h hx).2)
  have h2 : Real.sqrt (∫ x in U \ fillBalls st.labels 3.20, vecNormSq ((2 : ℝ) • G x)) ≤
      2 * ρ := by
    have e : ∫ x in U \ fillBalls st.labels 3.20, vecNormSq ((2 : ℝ) • G x) =
        2 ^ 2 * ∫ x in U \ fillBalls st.labels 3.20, vecNormSq (G x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change vecNormSq ((2 : ℝ) • G x) = 2 ^ 2 * vecNormSq (G x)
      simp only [vecNormSq_eq_sum_sq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hρ (by norm_num)
  refine cmpA_sq_le (H := fun x => (2 : ℝ) • G x)
    (fun i => (hAG i).mono_measure (Measure.restrict_mono_set _ hsub))
    (fun i => ((hG i).mono_measure (Measure.restrict_mono_set _ hsub)).const_mul 2)
    (hnear.mono fun x hx => ?_) h2
  rw [vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact hx.2 _

/-- `π_W ∇u_{W,j}·f` is integrable. -/
theorem mass_integrable {k : Fin d → ℤ} (hk : k ∈ cmpCells p n ν z z0 Pm)
    {G f : Vec d → Vec d}
    (hG : VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) G)
    (hf : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) f) :
    Integrable (fun x =>
      cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) x *
        vecDot (G x) (f x)) := by
  have hH : 0 < p.rShifted (n + 1) := D.side_pos
  have hcube : cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) :=
    stage3_cell_cube_subset hk hH
  have h1 : IntegrableOn (fun x => vecDot (G x) (f x))
      (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) :=
    stage3_integrableOn_vecDot hG fun i =>
      (hf i).mono_measure (Measure.restrict_mono_set _ hcube)
  have h2 : IntegrableOn (fun x =>
      cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) x *
        vecDot (G x) (f x)) (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) :=
    h1.bdd_mul (c := Cπ) (D.weight_continuous _).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact D.weight_abs _ _)
  refine h2.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [D.weight_zero _ (by linarith only [hH]) hx, zero_mul]

end CmpAData

end IsotropicDrift.UpdateCompareA
