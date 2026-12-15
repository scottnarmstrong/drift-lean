/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.PDE.WeakDivergenceForm
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The Caccioppoli estimate off the exceptional set

Testing `∇·(aᵗ∇u + u F) = 0` with `ξ² (u - k)`, where `∇ξ` and `F` vanish on the exceptional
set `S` and `a` is close to the identity off `S` (Section 13).
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The pointwise algebra of the cutoff test off the exceptional set. -/
private theorem installProfile_pointwise_off {a : Mat d} (ha : OpNormLe (a - 1) (1 / 4))
    (g h w : Vec d) {t v : ℝ} (ht : 0 ≤ t) :
    t ^ 2 * vecNormSq g / 4 - 33 * (v ^ 2 * vecNormSq h) - 3 * (t ^ 2 * vecNormSq w) ≤
      vecDot (matVecMul a.transpose g + w)
        (t • (t • g + v • h) + (t * v) • h) := by
  -- the three sizes
  set G := vecEuclideanNorm g with hG
  set H := vecEuclideanNorm h with hH
  set W := vecEuclideanNorm w with hW
  have hG0 : 0 ≤ G := vecEuclideanNorm_nonneg _
  have hH0 : 0 ≤ H := vecEuclideanNorm_nonneg _
  have hW0 : 0 ≤ W := vecEuclideanNorm_nonneg _
  have hGsq : vecNormSq g = G ^ 2 := (vecEuclideanNorm_sq g).symm
  have hHsq : vecNormSq h = H ^ 2 := (vecEuclideanNorm_sq h).symm
  have hWsq : vecNormSq w = W ^ 2 := (vecEuclideanNorm_sq w).symm
  have hat : OpNormLe (a.transpose - 1) (1 / 4) := by
    have h' := OpNormLe.transpose (by norm_num : (0 : ℝ) ≤ 1 / 4) ha
    rwa [Matrix.transpose_sub, Matrix.transpose_one] at h'
  have hsub : matVecMul a.transpose g - g = matVecMul (a.transpose - 1) g := by
    have h1 : matVecMul (1 : Mat d) g = g := Matrix.one_mulVec g
    have h2 : matVecMul (a.transpose - 1) g = matVecMul a.transpose g - matVecMul 1 g :=
      Matrix.sub_mulVec _ _ _
    rw [h2, h1]
  have herr : vecEuclideanNorm (matVecMul a.transpose g - g) ≤ 1 / 4 * G := by
    rw [hsub]
    exact hat g
  have hag : vecEuclideanNorm (matVecMul a.transpose g) ≤ 2 * G := by
    have h' := vecEuclideanNorm_add_le (matVecMul a.transpose g - g) g
    rw [sub_add_cancel] at h'
    linarith only [h', herr, hG0, hG]
  have hco : G ^ 2 / 2 ≤ vecDot g (matVecMul a.transpose g) := by
    have h' := (abs_vecDot_le_vecEuclideanNorm_mul g (matVecMul a.transpose g - g))
    have h'' := (neg_abs_le (vecDot g (matVecMul a.transpose g - g)))
    have hmul : G * vecEuclideanNorm (matVecMul a.transpose g - g) ≤ G * (1 / 4 * G) :=
      mul_le_mul_of_nonneg_left herr hG0
    have e : vecDot g (matVecMul a.transpose g) =
        vecNormSq g + vecDot g (matVecMul a.transpose g - g) := by
      unfold vecNormSq
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e, hGsq]
    nlinarith only [h', h'', hmul, sq_nonneg G]
  -- the cross terms
  have c₁ : -(2 * G * H) ≤ vecDot (matVecMul a.transpose g) h := by
    have h' := abs_vecDot_le_vecEuclideanNorm_mul (matVecMul a.transpose g) h
    exact (neg_le_neg (h'.trans (mul_le_mul_of_nonneg_right hag hH0))).trans (neg_abs_le _)
  have c₂ : -(W * G) ≤ vecDot w g :=
    (neg_le_neg (abs_vecDot_le_vecEuclideanNorm_mul w g)).trans (neg_abs_le _)
  have c₃ : -(W * H) ≤ vecDot w h :=
    (neg_le_neg (abs_vecDot_le_vecEuclideanNorm_mul w h)).trans (neg_abs_le _)
  have hexp : vecDot (matVecMul a.transpose g + w) (t • (t • g + v • h) + (t * v) • h) =
      t ^ 2 * vecDot g (matVecMul a.transpose g) +
        2 * (t * v) * vecDot (matVecMul a.transpose g) h +
        t ^ 2 * vecDot w g + 2 * (t * v) * vecDot w h := by
    simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hv : |t * v| = t * |v| := by rw [abs_mul, abs_of_nonneg ht]
  have hcross (x B : ℝ) (hB : 0 ≤ B) (hx : -B ≤ x) (hx' : x ≤ B) :
      -(2 * (t * |v|) * B) ≤ 2 * (t * v) * x := by
    have h1 : |x| ≤ B := abs_le.mpr ⟨hx, hx'⟩
    have h2 : |2 * (t * v) * x| ≤ 2 * (t * |v|) * B := by
      rw [abs_mul, abs_mul, hv, abs_two]
      exact mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (mul_nonneg ht (abs_nonneg _)))
    exact (neg_le_neg h2).trans (neg_abs_le _)
  have c₁' : vecDot (matVecMul a.transpose g) h ≤ 2 * G * H :=
    (le_abs_self _).trans ((abs_vecDot_le_vecEuclideanNorm_mul _ h).trans
      (mul_le_mul_of_nonneg_right hag hH0))
  have c₃' : vecDot w h ≤ W * H :=
    (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul w h)
  have d₁ := hcross _ (2 * G * H) (by positivity) c₁ c₁'
  have d₃ := hcross _ (W * H) (by positivity) c₃ c₃'
  have d₀ := mul_le_mul_of_nonneg_left hco (sq_nonneg t)
  have d₂ := mul_le_mul_of_nonneg_left c₂ (sq_nonneg t)
  rw [hexp, hGsq, hHsq, hWsq, ← sq_abs v]
  have hV : 0 ≤ |v| := abs_nonneg _
  have s₁ := sq_nonneg (t * G - 16 * (|v| * H))
  have s₂ := sq_nonneg (t * G - 4 * (t * W))
  have s₃ := sq_nonneg (|v| * H - t * W)
  nlinarith only [d₀, d₁, d₂, d₃, s₁, s₂, s₃]

/-- **The energy inequality off the exceptional set** (Section 13). The equation
`∇·(aᵗ∇u + u F) = 0` is tested with `ξ² (u - k)`. On `S` one only uses that `∇ξ` and `F`
vanish and that the quadratic form of `a` is nonnegative; off `S` the matrix `a` is within
`1/4` of the identity. -/
theorem installProfile_energy_off {U : Set (Vec d)} (hU : IsOpen U) (hUfin : volume U ≠ ⊤)
    {a : Vec d → Mat d} {F : Vec d → Vec d} (u : H1Function U)
    (hJ : MemVectorL2On U (fun x => matVecMul (a x).transpose (u.grad x) + u x • F x))
    (huF : MemVectorL2On U (fun x => u x • F x))
    (heq : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (a x).transpose (u.grad x) + u x • F x) (φ.grad x) = 0)
    {ξ : Vec d → ℝ} {L : ℝ} (hξ : EucLip L ξ) (hL : 0 ≤ L)
    (hξr : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U)
    (hξg : ∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ L)
    {S : Set (Vec d)} (hS : MeasurableSet S)
    (hS0 : ∀ᵐ x ∂volume.restrict U, x ∈ S →
      classicalGradient ξ x = 0 ∧ F x = 0 ∧
        0 ≤ vecDot (u.grad x) (matVecMul (a x) (u.grad x)))
    (hSc : ∀ᵐ x ∂volume.restrict U, x ∉ S → OpNormLe (a x - 1) (1 / 4))
    {k M : ℝ} (hM : ∀ x ∈ U, |u x - k| ≤ M)
    {E : Set (Vec d)} (hE : MeasurableSet E) (hEU : E ⊆ U) (hE1 : ∀ x ∈ E, ξ x = 1) :
    ∫ x in E, vecNormSq (Sᶜ.indicator u.grad x) ≤
      132 * (M ^ 2 * L ^ 2 * (volume U).toReal) + 12 * ∫ x in U, vecNormSq (u x • F x) := by
  have : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUfin
  let v : H1Function U := u - H1Function.const k
  have hvf (x : Vec d) : v x = u x - k := rfl
  have hvg (x : Vec d) : v.grad x = u.grad x := by
    change u.grad x - 0 = u.grad x
    exact sub_zero _
  have hb (x : Vec d) : |ξ x| ≤ 1 := (abs_of_nonneg (hξr x).1).trans_le (hξr x).2
  let w : H1Function U := mulLip hU v hξ hL hb
  let φ : H10Function U := mulLipH10 hU w hξ hL hb hξc hξU
  have hφg (x : Vec d) : φ.grad x =
      ξ x • (ξ x • u.grad x + (u x - k) • classicalGradient ξ x) +
        (ξ x * (u x - k)) • classicalGradient ξ x := by
    change ξ x • (ξ x • v.grad x + v x • classicalGradient ξ x) +
      (ξ x * v x) • classicalGradient ξ x = _
    rw [hvg, hvf]
  let J : Vec d → Vec d := fun x => matVecMul (a x).transpose (u.grad x) + u x • F x
  have hint : IntegrableOn (fun x => vecDot (J x) (φ.grad x)) U :=
    integrableOn_vecDot_of_memVectorL2On hJ φ.gradMemL2
  -- the two integrable majorants
  have hgI : IntegrableOn (fun x => vecNormSq (Sᶜ.indicator u.grad x)) U := by
    refine integrableOn_vecNormSq_of_memVectorL2On fun i => ?_
    have e : (fun x => Sᶜ.indicator u.grad x i) = Sᶜ.indicator (fun x => u.grad x i) := by
      funext x
      by_cases hx : x ∈ Sᶜ <;> simp [hx]
    rw [e]
    exact (u.gradMemL2 i).indicator hS.compl
  have hξm : AEStronglyMeasurable ξ (volume.restrict U) :=
    (hξ.continuous hL).aestronglyMeasurable
  have hξ2I : IntegrableOn (fun x => ξ x ^ 2 * vecNormSq (Sᶜ.indicator u.grad x)) U := by
    refine hgI.mono' ((hξm.pow 2).mul hgI.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _))]
    refine mul_le_of_le_one_left (vecNormSq_nonneg _) ?_
    exact pow_le_one₀ (hξr x).1 (hξr x).2
  have huFI : IntegrableOn (fun x => vecNormSq (u x • F x)) U :=
    integrableOn_vecNormSq_of_memVectorL2On huF
  let G : Vec d → ℝ := fun x => ξ x ^ 2 * vecNormSq (Sᶜ.indicator u.grad x) / 4 -
    33 * (M ^ 2 * L ^ 2) - 3 * vecNormSq (u x • F x)
  have hGI : IntegrableOn G U :=
    ((hξ2I.div_const 4).sub (integrableOn_const hUfin)).sub (huFI.const_mul 3)
  have hpt : ∀ᵐ x ∂volume.restrict U, G x ≤ vecDot (J x) (φ.grad x) := by
    filter_upwards [hS0, hSc, ae_restrict_mem hU.measurableSet] with x h0 hc hxU
    have hF0 : 0 ≤ vecNormSq (u x • F x) := vecNormSq_nonneg _
    have hML : 0 ≤ M ^ 2 * L ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    by_cases hx : x ∈ S
    · obtain ⟨hg0, hf0, hpos⟩ := h0 hx
      have hind : Sᶜ.indicator u.grad x = 0 := indicator_of_notMem (Set.notMem_compl_iff.mpr hx) _
      have hz : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
      have hrhs : vecDot (J x) (φ.grad x) =
          ξ x ^ 2 * vecDot (u.grad x) (matVecMul (a x).transpose (u.grad x)) := by
        rw [hφg, hg0]
        simp only [J, hf0, smul_zero, add_zero, vecDot, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hT : vecDot (u.grad x) (matVecMul (a x).transpose (u.grad x)) =
          vecDot (u.grad x) (matVecMul (a x) (u.grad x)) := by
        have h' : matVecMul (a x).transpose (u.grad x) = Matrix.vecMul (u.grad x) (a x) :=
          Matrix.mulVec_transpose _ _
        rw [h']
        change dotProduct (u.grad x) (Matrix.vecMul (u.grad x) (a x)) =
          dotProduct (u.grad x) (Matrix.mulVec (a x) (u.grad x))
        rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
      rw [hrhs, hT]
      simp only [G, hind, hz, mul_zero, zero_div]
      have := mul_nonneg (sq_nonneg (ξ x)) hpos
      linarith only [this, hF0, hML]
    · have hind : Sᶜ.indicator u.grad x = u.grad x := indicator_of_mem (show x ∈ Sᶜ from hx) _
      have h := installProfile_pointwise_off (hc hx) (u.grad x) (classicalGradient ξ x)
        (u x • F x) (v := u x - k) (hξr x).1
      rw [← hφg] at h
      refine le_trans ?_ h
      simp only [G, hind]
      have h1 : (u x - k) ^ 2 * vecNormSq (classicalGradient ξ x) ≤ M ^ 2 * L ^ 2 := by
        have hv : (u x - k) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM x hxU) 2
        have hg : vecNormSq (classicalGradient ξ x) ≤ L ^ 2 := by
          rw [← vecEuclideanNorm_sq]
          exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hξg x) 2
        exact mul_le_mul hv hg (vecNormSq_nonneg _) (sq_nonneg _)
      have h2 : ξ x ^ 2 * vecNormSq (u x • F x) ≤ vecNormSq (u x • F x) :=
        mul_le_of_le_one_left hF0 (pow_le_one₀ (hξr x).1 (hξr x).2)
      linarith only [h1, h2]
  have hle := integral_mono_ae hGI hint hpt
  rw [heq φ] at hle
  have hsplit : ∫ x in U, G x =
      (∫ x in U, ξ x ^ 2 * vecNormSq (Sᶜ.indicator u.grad x)) / 4 -
        33 * (M ^ 2 * L ^ 2) * (volume U).toReal -
        3 * ∫ x in U, vecNormSq (u x • F x) := by
    have hc : IntegrableOn (fun _ : Vec d => 33 * (M ^ 2 * L ^ 2)) U := integrableOn_const hUfin
    have i1 : IntegrableOn
        (fun x => ξ x ^ 2 * vecNormSq (Sᶜ.indicator u.grad x) / 4 - 33 * (M ^ 2 * L ^ 2)) U :=
      (hξ2I.div_const 4).sub hc
    have i2 : IntegrableOn (fun x => 3 * vecNormSq (u x • F x)) U := huFI.const_mul 3
    simp only [G]
    rw [integral_sub i1 i2, integral_sub (hξ2I.div_const 4) hc, integral_div,
      setIntegral_const, integral_const_mul, smul_eq_mul, measureReal_def]
    ring
  rw [hsplit] at hle
  have hEle : ∫ x in E, vecNormSq (Sᶜ.indicator u.grad x) ≤
      ∫ x in U, ξ x ^ 2 * vecNormSq (Sᶜ.indicator u.grad x) := by
    have e : ∫ x in E, vecNormSq (Sᶜ.indicator u.grad x) =
        ∫ x in E, ξ x ^ 2 * vecNormSq (Sᶜ.indicator u.grad x) := by
      refine setIntegral_congr_fun hE fun x hx => ?_
      simp only [hE1 x hx, one_pow, one_mul]
    rw [e]
    exact setIntegral_mono_set hξ2I
      (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _))
      hEU.eventuallyLE
  linarith only [hle, hEle]

end IsotropicDrift.Construction

end
