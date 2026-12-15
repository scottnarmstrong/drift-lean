/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.EnergyGap
import IsotropicDrift.Foundations.Deficit.ZeroExtension
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-!
# The realization-wise gluing identity

The paper, Section 10 (`e.glue.id`).
The energy of the glued trial is the volume-weighted sum of the child energies.
Orthogonality to zero-load differences computes its gap to the parent minimum.
-/

public section

open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations

variable {d : ℕ} {W : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}
variable {ι : Type*} [Fintype ι] {Q : ι → Set (PDE.Vec d)}

theorem sum_volume_ratios_tiling (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (hne : W.Nonempty) (hQ : ∀ i, IsOpen (Q i)) (hsub : ∀ i, Q i ⊆ W)
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hfull : volume (W \ ⋃ i, Q i) = 0) :
    ∑ i, volume.real (Q i) / volume.real W = 1 := by
  have hV : 0 < volume.real W :=
    ENNReal.toReal_pos (hW.measure_pos volume hne).ne' hWb.measure_lt_top.ne
  have hIntegral : IntegrableOn (fun _ : PDE.Vec d => (1 : ℝ)) W :=
    integrableOn_const hWb.measure_lt_top.ne
  have hsum := integral_tiling hQ hsub hdisj hfull hIntegral
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at hsum
  rw [← Finset.sum_div, ← hsum, div_self hV.ne']

/-- Pointwise in the coefficient realization, four times the squared field gap is the
quadratic-form difference of the averaged child matrix and the parent matrix. -/
theorem glued_weighted_energy (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (h : EllipticOn W c μ M) (hQ : ∀ i, IsOpen (Q i)) (hsub : ∀ i, Q i ⊆ W)
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hfull : volume (W \ ⋃ i, Q i) = 0)
    {A : Mat2 d} (hA : IsCoarseGrained W c A) (B : ι → Mat2 d) (p q : PDE.Vec d)
    (φ : PDE.H10Function W) {g : PDE.Vec d → PDE.Vec d} (hg : IsSolenoidalZero W g)
    (φi : ∀ i, PDE.H10Function (Q i)) (gi : ι → PDE.Vec d → PDE.Vec d)
    (hgi : ∀ i, IsSolenoidalZero (Q i) (gi i))
    (hmin : (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q)) =
      cgEnergy W c (fun x => p + φ.grad x) (fun x => q + g x))
    (hmini : ∀ i, (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (B i *ᵥ Sum.elim p q)) =
      cgEnergy (Q i) c (fun x => p + (φi i).grad x) (fun x => q + gi i x)) :
    let Y := fun x => ∑ i, (Q i).indicator
      (fun y => weightedAdjointGradient (c y) (p + (φi i).grad y) (q + gi i y)) x
    let Y' := fun x => weightedAdjointGradient (c x) (p + φ.grad x) (q + g x)
    4 * (⨍ x in W, PDE.vecEuclideanNorm (Y x - Y' x) ^ 2) =
      (∑ i, volume.real (Q i) / volume.real W * (Sum.elim p q ⬝ᵥ (B i *ᵥ Sum.elim p q))) -
        Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_glued_h10 hW hQ hsub φi
  let G := fun x => ∑ i, (Q i).indicator (gi i) x
  have hG : IsSolenoidalZero W G := isSolenoidalZero_glued hQ hsub gi hgi
  have hΦi (i : ι) {x : PDE.Vec d} (hx : x ∈ Q i) : Φ.grad x = (φi i).grad x := by
    rw [hΦ]
    exact glued_apply_of_mem hdisj (fun j => (φi j).grad) hx
  have hGi (i : ι) {x : PDE.Vec d} (hx : x ∈ Q i) : G x = gi i x :=
    glued_apply_of_mem hdisj gi hx
  let F := fun x => Sum.elim (p + Φ.grad x) (q + G x)
  let J := fun x => F x ⬝ᵥ (blockMatrix (c x) *ᵥ F x)
  let P := Sum.elim p q
  have hJi : IntegrableOn J W := h.integrable_pairing
    (memLp_admissible hWb p q Φ hG) (memLp_admissible hWb p q Φ hG)
  have hchild (i : ι) :
      (∫ x in Q i, J x) = volume.real (Q i) * (P ⬝ᵥ (B i *ᵥ P)) := by
    have heq : (∫ x in Q i, J x) = ∫ x in Q i,
        Sum.elim (p + (φi i).grad x) (q + gi i x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + (φi i).grad x) (q + gi i x)) := by
      refine setIntegral_congr_fun (hQ i).measurableSet fun x hx => ?_
      simp only [J, F, hΦi i hx, hGi i hx]
    have he := hmini i
    rw [cgEnergy_eq_setAverage_blockMatrix] at he
    have hm := measure_smul_setAverage (μ := volume) (s := Q i)
      (fun x => (1 / 2 : ℝ) * (Sum.elim (p + (φi i).grad x) (q + gi i x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p + (φi i).grad x) (q + gi i x))))
      (hWb.subset (hsub i)).measure_lt_top.ne
    rw [← he, integral_const_mul, ← heq, smul_eq_mul] at hm
    change volume.real (Q i) * (1 / 2 * (P ⬝ᵥ (B i *ᵥ P))) = _ at hm
    linarith only [hm]
  have htrial : cgEnergy W c (fun x => p + Φ.grad x) (fun x => q + G x) =
      (1 / 2 : ℝ) * ∑ i, volume.real (Q i) / volume.real W * (P ⬝ᵥ (B i *ᵥ P)) := by
    rw [cgEnergy_eq_setAverage_blockMatrix, setAverage_eq, integral_const_mul, smul_eq_mul]
    change (volume.real W)⁻¹ * (1 / 2 * ∫ x in W, J x) = _
    rw [integral_tiling hQ hsub hdisj hfull hJi]
    simp only [hchild, div_eq_mul_inv]
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hgap := admissible_weighted_energy_gap hW hWb h hA p q φ Φ hg hG hmin
  rw [htrial] at hgap
  dsimp only
  have hcover : ∀ᵐ x ∂volume.restrict W, x ∈ ⋃ i, Q i := by
    refine ae_iff.mpr ?_
    have hm : MeasurableSet {x | ¬ x ∈ ⋃ i, Q i} :=
      (MeasurableSet.iUnion fun i => (hQ i).measurableSet).compl
    rw [Measure.restrict_apply hm]
    rw [Set.inter_comm]
    exact hfull
  have hsame : (⨍ x in W, PDE.vecEuclideanNorm
        (weightedAdjointGradient (c x) (p + Φ.grad x) (q + G x) -
          weightedAdjointGradient (c x) (p + φ.grad x) (q + g x)) ^ 2) =
      ⨍ x in W, PDE.vecEuclideanNorm
        ((∑ i, (Q i).indicator
          (fun y => weightedAdjointGradient (c y) (p + (φi i).grad y) (q + gi i y)) x) -
          weightedAdjointGradient (c x) (p + φ.grad x) (q + g x)) ^ 2 := by
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hcover] with x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [hΦi i hi, hGi i hi, glued_apply_of_mem hdisj _ hi]
  rw [hsame] at hgap
  linarith only [hgap]

end IsotropicDrift.Foundations

end
