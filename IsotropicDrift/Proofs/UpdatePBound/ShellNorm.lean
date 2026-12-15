/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdatePBound.ShellIdentity
public import IsotropicDrift.Proofs.UpdatePBound.ShellEquiv
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.UpdateBounds.VolumeNorm

/-!
# The `L^{2d}(D)` norm of the shell datum off `𝒲_1` (Section 11)

`‖1_{ℝ^d ∖ 𝒲_1}(a_nᵗ ∇v + ξ)‖_{L^{2d}(D)} ≤ B_q + B_j` when, for every lattice point `z` with
`η_z(x_D) > 0`, `‖1_{ℝ^d∖𝒲_1} 𝐪_z‖_{L^{2d}(B_{4S}(z))} ≤ B_q` and `‖𝒥𝐪_z‖_{L^{2d}(B_{2S}(z))} ≤ B_j`.
By `shell_identity` and `shell_sum_eq` the datum is `Σ_z η_z(x_D)(𝐪_z - 𝒥𝐪_z)` on `D`, and
`Σ_z η_z(x_D) = 1`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem aesm_vec_of_vecMemLp {q : ℝ≥0∞} {S : Set (Vec d)} {F : Vec d → Vec d}
    (h : VecMemLp q S F) : AEStronglyMeasurable F (volume.restrict S) :=
  (AEMeasurable.of_eval fun j => (h j).aemeasurable).aestronglyMeasurable

theorem vecEuclideanNorm_vecIndicator (K : Set (Vec d)) (F : Vec d → Vec d) (x : Vec d) :
    vecEuclideanNorm (vecIndicator K F x) = K.indicator (fun y => vecEuclideanNorm (F y)) x := by
  by_cases hx : x ∈ K
  · simp only [vecIndicator, hx, ite_true, indicator_of_mem]
  · rw [indicator_of_notMem hx]
    simp only [vecIndicator, hx, ite_false]
    exact vecEuclideanNorm_eq_zero_iff.mpr rfl

theorem shell_vecNorm_sum_le {ι : Type*} (s : Finset ι) (g : ι → Vec d) :
    vecEuclideanNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, vecEuclideanNorm (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, vecEuclideanNorm_eq_zero_iff.mpr rfl, le_refl]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (vecEuclideanNorm_add_le _ _).trans (add_le_add_right ih _)

theorem shell_vecNorm_sub_le (u v : Vec d) :
    vecEuclideanNorm (u - v) ≤ vecEuclideanNorm u + vecEuclideanNorm v := by
  rw [sub_eq_add_neg]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [show vecEuclideanNorm (-v) = vecEuclideanNorm v from by
    simpa using vecEuclideanNorm_smul (-1) v]

/-- The `L^{2d}(D)` norm of the shell datum off a measurable set `K`. -/
theorem shell_norm {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
    {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ} {D : Hole d}
    (hd : 0 < d) (K : Set (Vec d)) (hK : MeasurableSet K)
    (hG : UpdResGeom p n st) (hD : D ∈ holes p st.labels) (hDP : Disjoint D.carrier Pm)
    (hf : ∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ D.carrier → dat.f ν y = 0)
    (hw : ∀ z : Fin d → ℤ, ∀ᵐ y ∂(volume : Measure (Vec d)),
      ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
        y ∉ clearAplus i.center i.radius → liftZI p kit dat n σ Pm st ω ν z i y = 0)
    (hηsum : ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z D.rootCenter = 1)
    (Bq Bj : ℝ) (hBq0 : 0 ≤ Bq) (hBj0 : 0 ≤ Bj)
    (hqmem : ∀ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z D.rootCenter ≠ 0 →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
        (trialQ p dat n σ Pm st ω ν z))
    (hjmem : ∀ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z D.rootCenter ≠ 0 →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (2 * substepScale p n (ν + 1)))
        (jQ p kit dat n σ Pm st ω ν z))
    (hBq : ∀ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z D.rootCenter ≠ 0 →
      vecLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
        (vecIndicator K (trialQ p dat n σ Pm st ω ν z)) ≤ ENNReal.ofReal Bq)
    (hBj : ∀ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z D.rootCenter ≠ 0 →
      vecLpNorm (2 * d : ℕ) (eBall (latticePoint z) (2 * substepScale p n (ν + 1)))
        (jQ p kit dat n σ Pm st ω ν z) ≤ ENNReal.ofReal Bj) :
    vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator K (fun y =>
      matTVec (st.coeff ω y) (dvLin p dat n σ Pm st ω ν D y) +
        xiLin p kit dat n σ Pm st ω ν D y)) ≤ ENNReal.ofReal (Bq + Bj) := by
  classical
  set S := substepScale p n (ν + 1) with hS
  obtain ⟨hDo, hDc, hRpos, hRle, hDsub, -⟩ := hG.hole D hD
  obtain ⟨hS1, hSr, -⟩ := hG.scale ν
  have hSpos : 0 < S := by linarith only [hS1]
  have hηnn : ∀ z, 0 ≤ etaPart st S z D.rootCenter := fun z => etaPart_nonneg st S z _
  have hsuppfin : (Function.support fun z : Fin d → ℤ => etaPart st S z D.rootCenter).Finite := by
    by_contra hinf
    rw [finsum_of_infinite_support hinf] at hηsum
    exact zero_ne_one hηsum
  set Z := hsuppfin.toFinset with hZ
  have hfin : ∀ z : Fin d → ℤ, (annInHole p st S z D).Finite := fun z =>
    (hG.index_finite S z).subset fun i hi => hi.1
  have hs1 : ∑ z ∈ Z, etaPart st S z D.rootCenter = 1 := by
    rw [← hηsum]
    exact (finsum_eq_sum_of_support_subset _ fun z hz => hsuppfin.mem_toFinset.mpr hz).symm
  have hZne : ∀ z ∈ Z, etaPart st S z D.rootCenter ≠ 0 := fun z hz =>
    hsuppfin.mem_toFinset.mp hz
  -- geometry: `D ⊆ B_{1.1 S}(z)` for `z ∈ Z`
  have hDz : ∀ z ∈ Z, D.carrier ⊆ eBall (latticePoint z) (1.1 * S) := by
    intro z hz y hy
    have hxD : vecEuclideanNorm (D.rootCenter - latticePoint z) < 1.02 * S :=
      hG.eta_support ν z (subset_tsupport _ (hZne z hz))
    have hy1 : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius := hDsub hy
    have h₂ := euclidean_dist_triangle y D.rootCenter (latticePoint z)
    have : D.rootRadius ≤ S / 1000 := hRle.trans hSr
    change vecEuclideanNorm (y - latticePoint z) < 1.1 * S
    linarith only [h₂, hy1, hxD, this, hS1]
  have hD4 : ∀ z ∈ Z, D.carrier ⊆ eBall (latticePoint z) (4 * S) := fun z hz =>
    (hDz z hz).trans fun y (hy : vecEuclideanNorm _ < 1.1 * S) =>
      show vecEuclideanNorm _ < 4 * S by linarith only [hy, hSpos]
  have hD2 : ∀ z ∈ Z, D.carrier ⊆ eBall (latticePoint z) (2 * S) := fun z hz =>
    (hDz z hz).trans fun y (hy : vecEuclideanNorm _ < 1.1 * S) =>
      show vecEuclideanNorm _ < 2 * S by linarith only [hy, hSpos]
  -- the functions
  let a (z : Fin d → ℤ) (y : Vec d) : ℝ := vecEuclideanNorm (vecIndicator K (trialQ p dat n σ Pm st ω ν z) y)
  let b (z : Fin d → ℤ) (y : Vec d) : ℝ := vecEuclideanNorm (jQ p kit dat n σ Pm st ω ν z y)
  have hq1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hDm : MeasurableSet D.carrier := hDo.measurableSet
  have hqm : ∀ z ∈ Z, AEStronglyMeasurable (trialQ p dat n σ Pm st ω ν z) (volume.restrict D.carrier) :=
    fun z hz => (aesm_vec_of_vecMemLp (hqmem z (hZne z hz))).mono_measure
      (Measure.restrict_mono_set _ (hD4 z hz))
  have hjm : ∀ z ∈ Z, AEStronglyMeasurable (jQ p kit dat n σ Pm st ω ν z) (volume.restrict D.carrier) :=
    fun z hz => (aesm_vec_of_vecMemLp (hjmem z (hZne z hz))).mono_measure
      (Measure.restrict_mono_set _ (hD2 z hz))
  have ham : ∀ z ∈ Z, AEStronglyMeasurable (a z) (volume.restrict D.carrier) := by
    intro z hz
    have : a z = K.indicator (fun y => vecEuclideanNorm (trialQ p dat n σ Pm st ω ν z y)) := by
      funext y
      exact vecEuclideanNorm_vecIndicator K _ y
    rw [this]
    exact (continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hqm z hz)).indicator hK
  have hbm : ∀ z ∈ Z, AEStronglyMeasurable (b z) (volume.restrict D.carrier) :=
    fun z hz => continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hjm z hz)
  -- the vector field
  let Gf : Vec d → Vec d := fun y => matTVec (st.coeff ω y) (dvLin p dat n σ Pm st ω ν D y) +
        xiLin p kit dat n σ Pm st ω ν D y
  let Qf : Vec d → Vec d := fun y => ∑ z ∈ Z, etaPart st S z D.rootCenter •
    (trialQ p dat n σ Pm st ω ν z y - jQ p kit dat n σ Pm st ω ν z y)
  have hGQ : ∀ᵐ y ∂volume.restrict D.carrier, Gf y = Qf y := by
    have hwz : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ z : Fin d → ℤ,
        ∀ i ∈ annIndex p st S z, y ∉ clearAplus i.center i.radius →
          liftZI p kit dat n σ Pm st ω ν z i y = 0 := ae_all_iff.mpr hw
    filter_upwards [ae_restrict_of_ae (hf.and hwz), ae_restrict_mem hDm] with y hy hyD
    obtain ⟨hfy, hwy⟩ := hy
    have hyP : y ∉ Pm := fun h => Set.disjoint_left.mp hDP hyD h
    have h1 := shell_identity (kit := kit) (dat := dat) (σ := σ) (ω := ω) hfin hsuppfin y hyP
      (hfy hyD)
    change _ = _ at h1
    refine h1.trans (Finset.sum_congr rfl fun z hz => ?_)
    rw [shell_sum_eq hG hD hfin z y hyD (hDz z hz hyD) (hwy z)]
  have hQm : AEStronglyMeasurable Qf (volume.restrict D.carrier) := by
    refine Finset.aestronglyMeasurable_fun_sum Z fun z hz => ?_
    exact (((hqm z hz).sub (hjm z hz)).const_smul (etaPart st S z D.rootCenter)).congr
      (Filter.Eventually.of_forall fun y => rfl)
  have hGm : AEStronglyMeasurable (fun y => vecEuclideanNorm (vecIndicator K Gf y))
      (volume.restrict D.carrier) := by
    have hh : AEStronglyMeasurable (fun y => vecEuclideanNorm (vecIndicator K Qf y))
        (volume.restrict D.carrier) := by
      have : (fun y => vecEuclideanNorm (vecIndicator K Qf y)) =
          K.indicator (fun y => vecEuclideanNorm (Qf y)) := by
        funext y
        exact vecEuclideanNorm_vecIndicator K _ y
      rw [this]
      exact (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hQm).indicator hK
    refine hh.congr ?_
    filter_upwards [hGQ] with y hy
    simp only [vecIndicator, hy]
  -- pointwise bound
  have hpt : ∀ᵐ y ∂volume.restrict D.carrier, ‖vecEuclideanNorm (vecIndicator K Gf y)‖ ≤
      ∑ z ∈ Z, (etaPart st S z D.rootCenter * a z y + etaPart st S z D.rootCenter * b z y) := by
    filter_upwards [hGQ] with y hy
    have hnn : 0 ≤ ∑ z ∈ Z, (etaPart st S z D.rootCenter * a z y +
        etaPart st S z D.rootCenter * b z y) :=
      Finset.sum_nonneg fun z _ => add_nonneg (mul_nonneg (hηnn z) (vecEuclideanNorm_nonneg _))
        (mul_nonneg (hηnn z) (vecEuclideanNorm_nonneg _))
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    by_cases hyK : y ∈ K
    · have hv : vecIndicator K Gf y = Gf y := by simp only [vecIndicator, hyK, ite_true]
      rw [hv, hy]
      change vecEuclideanNorm (∑ z ∈ Z, etaPart st S z D.rootCenter • _) ≤ _
      refine shell_vecNorm_sum_le Z _ |>.trans ?_
      refine Finset.sum_le_sum fun z _ => ?_
      rw [vecEuclideanNorm_smul, abs_of_nonneg (hηnn z), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hηnn z)
      refine (shell_vecNorm_sub_le _ _).trans ?_
      have : a z y = vecEuclideanNorm (trialQ p dat n σ Pm st ω ν z y) := by
        simp only [a, vecIndicator, hyK, ite_true]
      rw [this]
    · have hv : vecIndicator K Gf y = 0 := by simp only [vecIndicator, hyK, ite_false]
      rw [hv, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
      exact hnn
  have h1 : vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator K Gf) ≤
      eLpNorm (∑ z ∈ Z, (etaPart st S z D.rootCenter • a z + etaPart st S z D.rootCenter • b z))
        (2 * d : ℕ) (volume.restrict D.carrier) := by
    unfold vecLpNorm
    refine eLpNorm_mono_ae_real hGm ?_
    filter_upwards [hpt] with y hy
    refine hy.trans (le_of_eq ?_)
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine h1.trans ((eLpNorm_sum_le hq1).trans ?_)
  have hterm : ∀ z ∈ Z, eLpNorm (etaPart st S z D.rootCenter • a z + etaPart st S z D.rootCenter • b z)
      (2 * d : ℕ) (volume.restrict D.carrier) ≤
      ENNReal.ofReal (etaPart st S z D.rootCenter) * ENNReal.ofReal (Bq + Bj) := by
    intro z hz
    refine (eLpNorm_add_le hq1).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal (hηnn z),
      ← mul_add, ENNReal.ofReal_add hBq0 hBj0]
    refine mul_le_mul_right ?_ _
    refine add_le_add ?_ ?_
    · refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hD4 z hz))).trans (hBq z (hZne z hz))
    · refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hD2 z hz))).trans (hBj z (hZne z hz))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun z _ => hηnn z), hs1,
    ENNReal.ofReal_one, one_mul]
