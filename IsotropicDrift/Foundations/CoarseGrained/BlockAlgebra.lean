/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Pointwise algebra of the block matrix

For a coefficient matrix `c` with symmetric part `s ≥ μ` and entries bounded by `M`, the
block matrix of Definition `d.cg` is symmetric, satisfies
`X · A_c X = X₁ · s X₁ + w · s w` with `w = s⁻¹ (X₂ - k X₁)`, is bounded above and below by
multiples of `|X|²` depending only on `d`, `μ`, `M`, and depends measurably on `c`.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

theorem isSymm_symmPart (c : PDE.Mat d) : (PDE.symmPart c).IsSymm :=
  PDE.matTranspose_symmPart c

theorem isSymm_blockMatrix (c : PDE.Mat d) : (blockMatrix c).IsSymm := by
  have hsi : ((PDE.symmPart c)⁻¹).IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_nonsing_inv, (isSymm_symmPart c).eq]
  refine Matrix.IsSymm.fromBlocks ?_ ?_ hsi
  · refine (isSymm_symmPart c).add ?_
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, hsi.eq, Matrix.mul_assoc]
  · rw [transpose_neg, transpose_mul, transpose_transpose, hsi.eq]

theorem isUnit_det_symmPart {c : PDE.Mat d} {μ : ℝ} (hμ : 0 < μ)
    (hell : ∀ ξ : PDE.Vec d,
      μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart c) ξ)) :
    IsUnit (PDE.symmPart c).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨v, hv, hsv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h := hell v
  have hz : PDE.matVecMul (PDE.symmPart c) v = 0 := hsv
  rw [hz] at h
  have h' : μ * PDE.vecNormSq v ≤ 0 := by simpa [PDE.vecDot] using h
  have h0v : PDE.vecNormSq v = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h' hμ) (PDE.vecNormSq_nonneg v)
  exact hv (PDE.vecNormSq_eq_zero h0v)

/-- The completed-square form of the block quadratic form. -/
theorem dotProduct_blockMatrix_mulVec (c : PDE.Mat d) (a b : PDE.Vec d) :
    Sum.elim a b ⬝ᵥ (blockMatrix c *ᵥ Sum.elim a b) =
      a ⬝ᵥ (PDE.symmPart c *ᵥ a) +
        ((PDE.symmPart c)⁻¹ *ᵥ (b - PDE.skewPart c *ᵥ a)) ⬝ᵥ
          (b - PDE.skewPart c *ᵥ a) := by
  set s := PDE.symmPart c with hsdef
  set k := PDE.skewPart c with hkdef
  set w := s⁻¹ *ᵥ (b - k *ᵥ a) with hw
  have htr : ∀ v : PDE.Vec d, a ⬝ᵥ (kᵀ *ᵥ v) = (k *ᵥ a) ⬝ᵥ v := by
    intro v
    rw [dotProduct_mulVec, vecMul_transpose]
  have h1 : (s + kᵀ * s⁻¹ * k) *ᵥ a + (-(kᵀ * s⁻¹)) *ᵥ b = s *ᵥ a - kᵀ *ᵥ w := by
    rw [hw, mulVec_sub, mulVec_sub, add_mulVec, neg_mulVec]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
    abel
  have h2 : (-(s⁻¹ * k)) *ᵥ a + s⁻¹ *ᵥ b = w := by
    rw [hw, mulVec_sub, neg_mulVec, mulVec_mulVec]
    abel
  unfold blockMatrix
  rw [← hsdef, ← hkdef, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, h1, h2, dotProduct_sub, htr, dotProduct_comm w,
    sub_dotProduct]
  ring

private theorem vecNormSq_mulVec_le {A : PDE.Mat d} {M : ℝ} (hA : ∀ i j, |A i j| ≤ M)
    (v : PDE.Vec d) :
    PDE.vecNormSq (A *ᵥ v) ≤ (d : ℝ) ^ 2 * M ^ 2 * PDE.vecNormSq v := by
  have hv := PDE.vecNormSq_nonneg v
  have hrow : ∀ i, (A *ᵥ v) i ^ 2 ≤ (d : ℝ) * M ^ 2 * PDE.vecNormSq v := by
    intro i
    have hcs := PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq (A i) v
    have hr : PDE.vecNormSq (A i) ≤ (d : ℝ) * M ^ 2 := by
      rw [PDE.vecNormSq_eq_sum_sq]
      have : ∀ j ∈ Finset.univ, A i j ^ 2 ≤ M ^ 2 := by
        intro j _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
      refine (Finset.sum_le_sum this).trans ?_
      simp
    exact hcs.trans (mul_le_mul_of_nonneg_right hr hv)
  rw [PDE.vecNormSq_eq_sum_sq]
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem abs_symmPart_le {c : PDE.Mat d} {M : ℝ} (hc : ∀ i j, |c i j| ≤ M)
    (i j : Fin d) : |PDE.symmPart c i j| ≤ M := by
  have h1 := abs_le.1 (hc i j)
  have h2 := abs_le.1 (hc j i)
  unfold PDE.symmPart
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem abs_skewPart_le {c : PDE.Mat d} {M : ℝ} (hc : ∀ i j, |c i j| ≤ M)
    (i j : Fin d) : |PDE.skewPart c i j| ≤ M := by
  have h1 := abs_le.1 (hc i j)
  have h2 := abs_le.1 (hc j i)
  unfold PDE.skewPart
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An operator-norm bound on `c` bounds each entry of `c`. -/
theorem abs_apply_le_of_norm_matVecMul_le {c : PDE.Mat d} {M : ℝ}
    (hM : ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul c ξ) ≤ M * PDE.vecEuclideanNorm ξ)
    (i j : Fin d) : |c i j| ≤ M := by
  have h := hM (Pi.single j 1)
  have hcol : PDE.matVecMul c (Pi.single j 1) = fun i => c i j := by
    funext k
    exact congrFun (mulVec_single_one c j) k
  have hone : PDE.vecEuclideanNorm (Pi.single j 1 : PDE.Vec d) = 1 := by
    have : PDE.vecNormSq (Pi.single j 1 : PDE.Vec d) = 1 := by
      change (Pi.single j 1 : PDE.Vec d) ⬝ᵥ Pi.single j 1 = 1
      simp
    rw [PDE.vecEuclideanNorm, this, Real.sqrt_one]
  rw [hcol, hone, mul_one] at h
  refine le_trans ?_ h
  rw [PDE.vecEuclideanNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (PDE.sq_apply_le_vecNormSq (fun i => c i j) i)

private theorem sum_elim_sq (a b : PDE.Vec d) :
    ∑ α, Sum.elim a b α ^ 2 = PDE.vecNormSq a + PDE.vecNormSq b := by
  simp [Fintype.sum_sum_type, PDE.vecNormSq_eq_sum_sq]

/-- Coercivity of the block quadratic form. -/
theorem blockMatrix_coercive {c : PDE.Mat d} {μ M : ℝ} (hμ : 0 < μ)
    (hc : ∀ i j, |c i j| ≤ M)
    (hell : ∀ ξ : PDE.Vec d,
      μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart c) ξ))
    (X : Fin d ⊕ Fin d → ℝ) :
    μ / (1 + 2 * (d : ℝ) ^ 2 * M ^ 2) * ∑ α, X α ^ 2 ≤ X ⬝ᵥ (blockMatrix c *ᵥ X) := by
  have hs := isUnit_det_symmPart hμ hell
  obtain ⟨a, b, rfl⟩ : ∃ a b : PDE.Vec d, X = Sum.elim a b :=
    ⟨X ∘ Sum.inl, X ∘ Sum.inr, (Sum.elim_comp_inl_inr X).symm⟩
  rw [dotProduct_blockMatrix_mulVec, sum_elim_sq]
  set s := PDE.symmPart c with hsdef
  set k := PDE.skewPart c with hkdef
  set w := s⁻¹ *ᵥ (b - k *ᵥ a) with hw
  have hsw : s *ᵥ w = b - k *ᵥ a := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]
  have ha : μ * PDE.vecNormSq a ≤ a ⬝ᵥ (s *ᵥ a) := hell a
  have hww : μ * PDE.vecNormSq w ≤ w ⬝ᵥ (b - k *ᵥ a) := by
    rw [← hsw]; exact hell w
  have hb : b = s *ᵥ w + k *ᵥ a := by rw [hsw]; abel
  have hbn : PDE.vecNormSq b ≤
      2 * ((d : ℝ) ^ 2 * M ^ 2 * PDE.vecNormSq w +
        (d : ℝ) ^ 2 * M ^ 2 * PDE.vecNormSq a) := by
    calc PDE.vecNormSq b = PDE.vecNormSq (s *ᵥ w + k *ᵥ a) := by rw [← hb]
      _ ≤ 2 * (PDE.vecNormSq (s *ᵥ w) + PDE.vecNormSq (k *ᵥ a)) := PDE.vecNormSq_add_le _ _
      _ ≤ _ := by
        have e1 := vecNormSq_mulVec_le (abs_symmPart_le hc) w
        have e2 := vecNormSq_mulVec_le (abs_skewPart_le hc) a
        rw [← hsdef] at e1
        rw [← hkdef] at e2
        linarith only [e1, e2]
  set K : ℝ := (d : ℝ) ^ 2 * M ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hden : (0 : ℝ) < 1 + 2 * (d : ℝ) ^ 2 * M ^ 2 := by positivity
  have hden' : 1 + 2 * (d : ℝ) ^ 2 * M ^ 2 = 1 + 2 * K := by rw [hK]; ring
  rw [hden'] at hden ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hna := PDE.vecNormSq_nonneg a
  have hnw := PDE.vecNormSq_nonneg w
  have hsum : PDE.vecNormSq a + PDE.vecNormSq b ≤
      (1 + 2 * K) * (PDE.vecNormSq a + PDE.vecNormSq w) := by
    have : 0 ≤ 2 * K * PDE.vecNormSq w := by positivity
    nlinarith only [hbn, this, hnw]
  calc μ * (PDE.vecNormSq a + PDE.vecNormSq b)
      ≤ μ * ((1 + 2 * K) * (PDE.vecNormSq a + PDE.vecNormSq w)) :=
        mul_le_mul_of_nonneg_left hsum hμ.le
    _ = (μ * PDE.vecNormSq a + μ * PDE.vecNormSq w) * (1 + 2 * K) := by ring
    _ ≤ (a ⬝ᵥ (s *ᵥ a) + w ⬝ᵥ (b - k *ᵥ a)) * (1 + 2 * K) :=
        mul_le_mul_of_nonneg_right (add_le_add ha hww) hden.le

/-- Upper bound of the block quadratic form. -/
theorem blockMatrix_quadratic_le {c : PDE.Mat d} {μ M : ℝ} (hμ : 0 < μ)
    (hc : ∀ i j, |c i j| ≤ M)
    (hell : ∀ ξ : PDE.Vec d,
      μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart c) ξ))
    (X : Fin d ⊕ Fin d → ℝ) :
    X ⬝ᵥ (blockMatrix c *ᵥ X) ≤
      (1 + (d : ℝ) ^ 2 * M ^ 2) * (1 + 2 / μ) * ∑ α, X α ^ 2 := by
  have hs := isUnit_det_symmPart hμ hell
  obtain ⟨a, b, rfl⟩ : ∃ a b : PDE.Vec d, X = Sum.elim a b :=
    ⟨X ∘ Sum.inl, X ∘ Sum.inr, (Sum.elim_comp_inl_inr X).symm⟩
  rw [dotProduct_blockMatrix_mulVec, sum_elim_sq]
  set s := PDE.symmPart c with hsdef
  set k := PDE.skewPart c with hkdef
  set r := b - k *ᵥ a with hr
  set w := s⁻¹ *ᵥ r with hw
  have hsw : s *ᵥ w = r := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]
  set K : ℝ := (d : ℝ) ^ 2 * M ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hna := PDE.vecNormSq_nonneg a
  have hnb := PDE.vecNormSq_nonneg b
  have h1 : a ⬝ᵥ (s *ᵥ a) ≤ (1 + K) * PDE.vecNormSq a := by
    have hy : |a ⬝ᵥ (s *ᵥ a)| ≤ PDE.vecNormSq a / 2 + PDE.vecNormSq (s *ᵥ a) / 2 :=
      PDE.abs_vecDot_le_add_halves_vecNormSq a (s *ᵥ a)
    have e := vecNormSq_mulVec_le (abs_symmPart_le hc) a
    rw [← hsdef, ← hK] at e
    have : 0 ≤ K * PDE.vecNormSq a := mul_nonneg hK0 hna
    linarith only [le_abs_self (a ⬝ᵥ (s *ᵥ a)), hy, e, this, hna]
  have h2 : w ⬝ᵥ r ≤ PDE.vecNormSq r / μ := by
    have hlow : μ * PDE.vecNormSq w ≤ w ⬝ᵥ r := by
      rw [← hsw]; exact hell w
    have hcs : (w ⬝ᵥ r) ^ 2 ≤ PDE.vecNormSq w * PDE.vecNormSq r :=
      PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq w r
    have hnr := PDE.vecNormSq_nonneg r
    have h0 : 0 ≤ w ⬝ᵥ r := le_trans (mul_nonneg hμ.le (PDE.vecNormSq_nonneg w)) hlow
    rw [le_div_iff₀ hμ]
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact hnr
    refine le_of_mul_le_mul_left ?_ h0
    calc (w ⬝ᵥ r) * ((w ⬝ᵥ r) * μ) = μ * (w ⬝ᵥ r) ^ 2 := by ring
      _ ≤ μ * (PDE.vecNormSq w * PDE.vecNormSq r) := mul_le_mul_of_nonneg_left hcs hμ.le
      _ = μ * PDE.vecNormSq w * PDE.vecNormSq r := by ring
      _ ≤ (w ⬝ᵥ r) * PDE.vecNormSq r := mul_le_mul_of_nonneg_right hlow hnr
  have h3 : PDE.vecNormSq r ≤ 2 * ((1 + K) * (PDE.vecNormSq a + PDE.vecNormSq b)) := by
    have e := vecNormSq_mulVec_le (abs_skewPart_le hc) a
    rw [← hkdef, ← hK] at e
    have e' : PDE.vecNormSq r ≤ 2 * (PDE.vecNormSq b + PDE.vecNormSq (k *ᵥ a)) :=
      PDE.vecNormSq_sub_le _ _
    have : 0 ≤ K * PDE.vecNormSq b := mul_nonneg hK0 hnb
    linarith only [e, e', this, hna]
  have h4 : w ⬝ᵥ r ≤ (1 + K) * (2 / μ) * (PDE.vecNormSq a + PDE.vecNormSq b) := by
    refine h2.trans ((div_le_div_of_nonneg_right h3 hμ.le).trans (le_of_eq ?_))
    ring
  have h5 : 0 ≤ (1 + K) * PDE.vecNormSq b := mul_nonneg (by linarith only [hK0]) hnb
  linarith only [h1, h4, h5]

/-- Entries of the block matrix are bounded in terms of `d`, `μ` and `M` only. -/
theorem abs_blockMatrix_apply_le {c : PDE.Mat d} {μ M : ℝ} (hμ : 0 < μ)
    (hc : ∀ i j, |c i j| ≤ M)
    (hell : ∀ ξ : PDE.Vec d,
      μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart c) ξ))
    (α β : Fin d ⊕ Fin d) :
    |blockMatrix c α β| ≤ (1 + (d : ℝ) ^ 2 * M ^ 2) * (1 + 2 / μ) := by
  set L : ℝ := (1 + (d : ℝ) ^ 2 * M ^ 2) * (1 + 2 / μ) with hL
  set B := blockMatrix c with hB
  have hsym : B β α = B α β := (isSymm_blockMatrix c).apply α β
  have hsq : ∀ X : Fin d ⊕ Fin d → ℝ, 0 ≤ X ⬝ᵥ (B *ᵥ X) := by
    intro X
    refine le_trans ?_ (blockMatrix_coercive hμ hc hell X)
    have : (0 : ℝ) < 1 + 2 * (d : ℝ) ^ 2 * M ^ 2 := by positivity
    exact mul_nonneg (div_nonneg hμ.le this.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hdiag : ∀ γ, B γ γ ≤ L := by
    intro γ
    have h := blockMatrix_quadratic_le hμ hc hell (Pi.single γ 1)
    have h1 : ∑ α, (Pi.single γ 1 : Fin d ⊕ Fin d → ℝ) α ^ 2 = 1 := by
      simp [Pi.single_apply]
    rw [← hB, ← hL, h1, mul_one] at h
    simpa using h
  have expand : ∀ t : ℝ,
      (Pi.single α 1 + t • Pi.single β 1) ⬝ᵥ (B *ᵥ (Pi.single α 1 + t • Pi.single β 1)) =
        B α α + t * B α β + t * B β α + t * t * B β β := by
    intro t
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, mulVec_single_one, single_one_dotProduct, col_apply, smul_eq_mul]
    ring
  have hp := hsq (Pi.single α 1 + (1 : ℝ) • Pi.single β 1)
  have hm := hsq (Pi.single α 1 + (-1 : ℝ) • Pi.single β 1)
  rw [expand, hsym] at hp hm
  have ha := hdiag α
  have hb := hdiag β
  exact abs_le.2 ⟨by linarith only [hp, ha, hb], by linarith only [hm, ha, hb]⟩

/-- The block matrix of a measurable coefficient field is measurable. -/
theorem aestronglyMeasurable_blockMatrix {ν : Measure (PDE.Vec d)}
    {c : PDE.Vec d → PDE.Mat d} (hc : AEStronglyMeasurable c ν) (α β : Fin d ⊕ Fin d) :
    AEStronglyMeasurable (fun x => blockMatrix (c x) α β) ν := by
  have hsymm : Continuous (fun m : PDE.Mat d => PDE.symmPart m) :=
    continuous_matrix fun i j => by
      unfold PDE.symmPart
      exact ((continuous_id.matrix_elem i j).add (continuous_id.matrix_elem j i)).div_const 2
  have hskew : Continuous (fun m : PDE.Mat d => PDE.skewPart m) :=
    continuous_matrix fun i j => by
      unfold PDE.skewPart
      exact ((continuous_id.matrix_elem i j).sub (continuous_id.matrix_elem j i)).div_const 2
  have hs := hsymm.comp_aestronglyMeasurable hc
  have hk := hskew.comp_aestronglyMeasurable hc
  have hdet : AEStronglyMeasurable (fun x => ((PDE.symmPart (c x)).det)⁻¹) ν :=
    ((continuous_id.matrix_det.comp_aestronglyMeasurable hs).aemeasurable.inv)
      |>.aestronglyMeasurable
  have hadj : AEStronglyMeasurable (fun x => (PDE.symmPart (c x)).adjugate) ν :=
    continuous_id.matrix_adjugate.comp_aestronglyMeasurable hs
  have hinv : AEStronglyMeasurable (fun x => (PDE.symmPart (c x))⁻¹) ν := by
    refine (hdet.smul hadj).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply', inv_def, Ring.inverse_eq_inv']
  let F : PDE.Mat d × PDE.Mat d × PDE.Mat d → ℝ := fun m =>
    Matrix.fromBlocks (m.1 + m.2.1ᵀ * m.2.2 * m.2.1) (-(m.2.1ᵀ * m.2.2))
      (-(m.2.2 * m.2.1)) m.2.2 α β
  have hF : Continuous F := by
    have h1 : Continuous (fun m : PDE.Mat d × PDE.Mat d × PDE.Mat d => m.1) := continuous_fst
    have h2 : Continuous (fun m : PDE.Mat d × PDE.Mat d × PDE.Mat d => m.2.1) :=
      continuous_fst.comp continuous_snd
    have h3 : Continuous (fun m : PDE.Mat d × PDE.Mat d × PDE.Mat d => m.2.2) :=
      continuous_snd.comp continuous_snd
    exact (Continuous.matrix_fromBlocks
      (h1.add ((h2.matrix_transpose.matrix_mul h3).matrix_mul h2))
      (h2.matrix_transpose.matrix_mul h3).neg (h3.matrix_mul h2).neg h3).matrix_elem α β
  exact hF.comp_aestronglyMeasurable (hs.prodMk (hk.prodMk hinv))

end IsotropicDrift.Foundations
