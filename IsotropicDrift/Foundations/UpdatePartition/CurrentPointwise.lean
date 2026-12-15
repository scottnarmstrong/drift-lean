/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Foundations.UpdatePartition.CurrentConvolution
import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Proofs.Hierarchy.Volume

/-!
# Pointwise bounds from the update convolution estimates

The skew field at Section 11 and the convolution terms of the
residual in the paper use the bounds of the paper.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

private theorem avgLpNorm_coord_le {x : Vec d} {S : ℝ} (hS : 0 < S)
    {J : Vec d → Vec d} (hJ : VecMemLp (2 * d : ℕ) (eBall x S) J) (i : Fin d) :
    avgLpNorm (2 * d : ℕ) (eBall x S) (fun y => J y i) ≤
      vecAvgLpNorm (2 * d : ℕ) (eBall x S) J := by
  have h := (hJ i).smul_measure (c := (volume (eBall x S))⁻¹)
    (ENNReal.inv_ne_top.mpr (volume_eBall_pos x hS))
  exact eLpNorm_mono_real h.aestronglyMeasurable fun y => by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_vecEuclideanNorm (J y) i

private theorem matOpNorm_le_of_entries {A : Mat d} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i j, |A i j| ≤ b) : matOpNorm A ≤ d * b := by
  have hop : MatOpNormLE A ((d : ℝ) * b) := by
    simpa only [matOpNormLE_iff, Fintype.card_fin] using opNormLE_of_abs_apply_le h
  apply csSup_le
  · refine ⟨vecEuclideanNorm (matVecMul A 0), 0, ?_, rfl⟩
    change vecEuclideanNorm (0 : Vec d) ≤ 1
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact zero_le_one
  · rintro _ ⟨v, hv, rfl⟩
    exact (hop v).trans (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hb) hv)

private theorem avgLpNorm_coord_toReal_le {b : ℝ} {x : Vec d} {S : ℝ} (hS : 0 < S)
    {J : Vec d → Vec d} (hJ : VecMemLp (2 * d : ℕ) (eBall x S) J)
    (hb : 0 ≤ b) (h : vecAvgLpNorm (2 * d : ℕ) (eBall x S) J ≤ ENNReal.ofReal b)
    (i : Fin d) : (avgLpNorm (2 * d : ℕ) (eBall x S) (fun y => J y i)).toReal ≤ b :=
  ENNReal.toReal_le_of_le_ofReal hb ((avgLpNorm_coord_le hS hJ i).trans h)

/-- The Hölder step for the skew field and the two convolution terms at
Section 11, with the scale-ball norms of the printed argument. -/
theorem exists_update_pointwise_of_local_bounds (hd : 3 ≤ d) (ref : Kit d)
    (hΦ : MollifierSpec ref.mollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (kit : Kit d), kit.mollifier = ref.mollifier →
      ∀ (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
        (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (x : Vec d)
        (b bdiv : ℝ), 0 ≤ b → 0 ≤ bdiv →
        let S := substepScale p n (ν + 1)
        let B := eBall x S
        let J := jNu p kit dat n σ Pm st ω ν
        VecMemLp (2 * d : ℕ) B J →
        MemLp (dat.divJ ν) (2 * d : ℕ) (volume.restrict B) →
        vecAvgLpNorm (2 * d : ℕ) B J ≤ ENNReal.ofReal b →
        avgLpNorm (2 * d : ℕ) B (dat.divJ ν) ≤ ENNReal.ofReal bdiv →
        matOpNorm (jjNu p kit dat n σ Pm st ω ν x) ≤ C * S * b ∧
        vecEuclideanNorm
          (fun i => ∫ y, mollifierScaled kit.mollifier S (x - y) * J y i) ≤ C * b ∧
        vecEuclideanNorm
          (fun i => ∫ y, dGammaS kit S (x - y) i * dat.divJ ν y) ≤ C * S * bdiv := by
  obtain ⟨A, hA, hconv⟩ := exists_update_convolution_bounds hd ref hΦ
  have hd' : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  refine ⟨2 * d * A, by positivity, fun kit hkit p dat n σ Pm st ω ν x b bdiv hb hdiv => ?_⟩
  dsimp only
  intro hJmem hDmem hJ hD
  let S := substepScale p n (ν + 1)
  let J := jNu p kit dat n σ Pm st ω ν
  have hS : 0 < S := by
    unfold S substepScale ScaleParameters.r
    positivity
  have hγ : gammaS kit S = gammaS ref S := by unfold gammaS; simp only [hkit]
  have hderiv : dGammaS kit S = dGammaS ref S := by unfold dGammaS; rw [hγ]
  have hgrad (i j : Fin d) :
      |∫ y, dGammaS kit S (x - y) i * J y j| ≤ A * S * b := by
    rw [hderiv]
    exact ((hconv hS x _ (hJmem j)).1 i).trans
      (mul_le_mul_of_nonneg_left (avgLpNorm_coord_toReal_le hS hJmem hb hJ j)
        (mul_nonneg hA hS.le))
  have hφ (i : Fin d) : |∫ y, mollifierScaled kit.mollifier S (x - y) * J y i| ≤ A * b := by
    rw [hkit]
    exact (hconv hS x _ (hJmem i)).2.trans
      (mul_le_mul_of_nonneg_left (avgLpNorm_coord_toReal_le hS hJmem hb hJ i) hA)
  have hD' (i : Fin d) : |∫ y, dGammaS kit S (x - y) i * dat.divJ ν y| ≤ A * S * bdiv := by
    rw [hderiv]
    exact ((hconv hS x _ hDmem).1 i).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hdiv hD) (mul_nonneg hA hS.le))
  have hentries (i j : Fin d) : |jjNu p kit dat n σ Pm st ω ν x i j| ≤ 2 * (A * S * b) := by
    change |(∫ y, dGammaS kit S (x - y) j * J y i) -
      (∫ y, dGammaS kit S (x - y) i * J y j)| ≤ _
    exact (abs_sub _ _).trans ((add_le_add (hgrad j i) (hgrad i j)).trans_eq (by ring))
  have hsum {v : Vec d} {m : ℝ} (h : ∀ i, |v i| ≤ m) : vecEuclideanNorm v ≤ d * m := by
    calc
      _ ≤ ∑ i, |v i| := vecEuclideanNorm_le_sum_abs _
      _ ≤ ∑ _i : Fin d, m := Finset.sum_le_sum fun i _ => h i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨(matOpNorm_le_of_entries (by positivity) hentries).trans_eq (by ring), ?_, ?_⟩
  · exact (hsum hφ).trans ((le_add_of_nonneg_right
      (mul_nonneg hd' (mul_nonneg hA hb))).trans_eq (by ring))
  · exact (hsum hD').trans ((le_add_of_nonneg_right
      (mul_nonneg hd' (mul_nonneg (mul_nonneg hA hS.le) hdiv))).trans_eq (by ring))

end IsotropicDrift.Construction

end
