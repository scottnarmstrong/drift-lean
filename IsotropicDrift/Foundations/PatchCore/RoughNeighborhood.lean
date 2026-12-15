/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.PatchCore.Contrast
import IsotropicDrift.Foundations.PatchCore.SkewRepresentative

/-!
# Local contrast for the rough gradient estimate

Freeze the continuous scalar density and the skew representative at
each center, as in Section 11.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE Matrix

variable {d : ℕ}

private theorem patch_opNormLe_entrySum (A : Mat d) (v : Vec d) :
    vecEuclideanNorm (A *ᵥ v) ≤ (∑ i, ∑ j, |A i j|) * vecEuclideanNorm v := by
  refine (vecEuclideanNorm_le_sum_abs _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  calc
    |(A *ᵥ v) i| ≤ ∑ j, |A i j * v j| := by
      change |∑ j, A i j * v j| ≤ _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_vecEuclideanNorm v j) (abs_nonneg _)

private theorem local_patch_contrast (a h₁ h₀ : Mat d) (ρ₁ ρ₀ eps : ℝ)
    (hρ₁ : 0 ≤ ρ₁)
    (ha : OpNormLe (a - 1) eps) (v : Vec d) :
    vecEuclideanNorm ((ρ₁ • a + h₁ - (ρ₀ • 1 + h₀)) *ᵥ v) ≤
      (ρ₁ * eps + |ρ₁ - ρ₀| + ∑ i, ∑ j, |(h₁ - h₀) i j|) * vecEuclideanNorm v := by
  have he : ρ₁ • a + h₁ - (ρ₀ • 1 + h₀) =
      ρ₁ • (a - 1) + (ρ₁ - ρ₀) • (1 : Mat d) + (h₁ - h₀) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  calc
    _ ≤ vecEuclideanNorm (ρ₁ • ((a - 1) *ᵥ v) + (ρ₁ - ρ₀) • v) +
      vecEuclideanNorm ((h₁ - h₀) *ᵥ v) := vecEuclideanNorm_add_le _ _
    _ ≤ vecEuclideanNorm (ρ₁ • ((a - 1) *ᵥ v)) + vecEuclideanNorm ((ρ₁ - ρ₀) • v) +
      vecEuclideanNorm ((h₁ - h₀) *ᵥ v) := add_le_add_left (vecEuclideanNorm_add_le _ _) _
    _ ≤ ρ₁ * (eps * vecEuclideanNorm v) + |ρ₁ - ρ₀| * vecEuclideanNorm v +
      (∑ i, ∑ j, |(h₁ - h₀) i j|) * vecEuclideanNorm v := by
      rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg hρ₁]
      exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left (ha v) hρ₁) _)
        (patch_opNormLe_entrySum _ _)
    _ = _ := by ring

/-- At each point of the equation ball the coefficient in Section 11
has, on a smaller ball, the exact relative contrast required by l.rough(ii).
The threshold is chosen before the local data, and the skew center is constant. -/
theorem patch_transpose_rough_neighborhoods (hd : 3 ≤ d)
    {p : ConstructionParams d} {C : ℝ} {n tr : ℕ} {H : Set (Label d)} {D : Hole d}
    {a : Vec d → Mat d} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
    {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hR : 0 < D.rootRadius) (hp : PatchHyp p C n H tr D a ρ Dρ h Dh)
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hc : Real.sqrt p.K.c0 ≤ δ / 8) :
    let B := eBall D.rootCenter (1.8 * D.rootRadius)
    ∀ x ∈ B, ∃ s : ℝ, 0 < s ∧ euclideanBall x s ⊆ B ∧ ∃ k₀ : Mat d,
      k₀.transpose = -k₀ ∧
      ∀ᵐ y ∂volume.restrict (euclideanBall x s), ∀ v : Vec d,
        vecEuclideanNorm (matVecMul ((gaugedCoeff a ρ h y).transpose - ρ x • (1 + k₀)) v) ≤
          δ * ρ x * vecEuclideanNorm v := by
  let R := 1.8 * D.rootRadius
  let B := eBall D.rootCenter R
  have hRp : 0 < R := mul_pos (by norm_num) hR
  have hEq : B = euclideanBall D.rootCenter R :=
    Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt hRp).symm
  have hBo : IsOpen B := hEq ▸ isOpen_euclideanBall _ _
  have hA := patch_ungauged_transpose_contrast hp
  obtain ⟨_, _, _, hρ, hρpos, hh, hskew, _, _, _, _⟩ := hp
  rw [show eBall D.rootCenter (1.8 * D.rootRadius) = euclideanBall D.rootCenter R from hEq] at hh
  obtain ⟨k, hk, hkc, hks⟩ := patch_skew_continuous_representative hd D.rootCenter hRp hh hskew
  have hkB : k =ᵐ[volume.restrict B] h := hEq ▸ hk
  have hkcB (i j : Fin d) : ContinuousOn (fun y => k y i j) B := hEq ▸ hkc i j
  intro B' x hx
  let eps := δ * ρ x / 4
  have heps : 0 < eps := div_pos (mul_pos hδ (hρpos x)) (by norm_num)
  let m := fun y => ∑ i, ∑ j, |k y i j - k x i j|
  have hm : ContinuousOn m B := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((hkcB i j).sub continuousOn_const).abs
  have hm0 : m x = 0 := by simp only [m, sub_self, abs_zero, Finset.sum_const_zero]
  have hev₁ : ∀ᶠ y in 𝓝 x, |ρ y - ρ x| < eps := by
    have hc' : Continuous (fun y => |ρ y - ρ x|) := (hρ.sub continuous_const).abs
    have ht : ContinuousAt (fun y => |ρ y - ρ x|) x := hc'.continuousAt
    have hbound : ∀ᶠ z in 𝓝 |ρ x - ρ x|, z < eps := by
      simpa only [sub_self, abs_zero] using gt_mem_nhds heps
    exact ht.eventually hbound
  have hev₂ : ∀ᶠ y in 𝓝 x, m y < eps := by
    rw [← nhdsWithin_eq_nhds.mpr (hBo.mem_nhds hx)]
    exact (hm x hx).eventually (hm0 ▸ gt_mem_nhds heps)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ B ∧ |ρ y - ρ x| < eps ∧ m y < eps := by
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ B := hBo.mem_nhds hx
    filter_upwards [hmem, hev₁, hev₂] with y hy h1 h2
    exact ⟨hy, h1, h2⟩
  obtain ⟨s, hs, hcz⟩ := Metric.eventually_nhds_iff.mp hev
  have hsmall : euclideanBall x s ⊆ Metric.ball x s := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt ((mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp hy)
  have hsub : euclideanBall x s ⊆ B := fun y hy => (hcz (hsmall hy)).1
  let k₀ := (ρ x)⁻¹ • k x
  have hk₀ : k₀.transpose = -k₀ := by
    rw [Matrix.transpose_smul, show (k x).transpose = -k x from hks x, smul_neg]
  refine ⟨s, hs, hsub, k₀, hk₀, ?_⟩
  have hle := Measure.restrict_mono_set (volume : Measure (Vec d)) hsub
  filter_upwards [ae_mono hle hA, ae_mono hle hkB,
    ae_restrict_mem (isOpen_euclideanBall x s).measurableSet] with y ha hyk hy v
  obtain ⟨_, hρy, hmy⟩ := hcz (hsmall hy)
  have hrep : (gaugedCoeff a ρ h y).transpose = ρ y • (a y).transpose + k y := by
    rw [gaugedCoeff, Matrix.transpose_sub, Matrix.transpose_smul,
      show (h y).transpose = -h y from hskew y, sub_neg_eq_add, hyk]
  have hcent : ρ x • ((1 : Mat d) + k₀) = ρ x • 1 + k x := by
    simp only [smul_add, k₀, smul_smul, mul_inv_cancel₀ (hρpos x).ne', one_smul]
  have hρupper : ρ y ≤ 2 * ρ x := by
    have hh := (le_abs_self (ρ y - ρ x)).trans hρy.le
    have hδr := mul_le_mul_of_nonneg_right hδhalf (hρpos x).le
    linarith only [hh, hδr, hρpos x, show eps = δ * ρ x / 4 from rfl]
  have hpos : 0 ≤ Real.sqrt p.K.c0 := Real.sqrt_nonneg _
  have ha' : ρ y * Real.sqrt p.K.c0 ≤ eps := by
    calc
      _ ≤ (2 * ρ x) * (δ / 8) := mul_le_mul hρupper hc hpos (by positivity [hρpos x])
      _ = eps := by dsimp [eps]; ring
  rw [hrep, hcent]
  refine (local_patch_contrast _ _ _ _ _ _ (hρpos y).le ha v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (vecEuclideanNorm_nonneg _)
  change ρ y * Real.sqrt p.K.c0 + |ρ y - ρ x| + m y ≤ δ * ρ x
  linarith only [ha', hρy, hmy, heps, show eps = δ * ρ x / 4 from rfl]

end IsotropicDrift.Foundations.PatchCore
