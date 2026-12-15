/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Ambient.MatrixPerturbation
public import Mathlib.Topology.Instances.Matrix
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.Scaling.Affine
import PDEFoundation.Measure.BallVolume

/-! # Normalization of an equation with rough coefficients

The reduction at the start of the proof of Lemma `l.rough`(ii) (Section 6): since
`∇ · k₀ ∇u = 0`, one may replace `c` by `κ⁻¹ (c - κ k₀)` and divide the data by `κ`. The
equation is then rescaled from `B_r(x)` to the ball of radius `1/2`.
-/

public section

namespace IsotropicDrift.Foundations.RoughGradient

open MeasureTheory PDE
open IsotropicDrift.Foundations.Scaling
open scoped ENNReal

variable {d : ℕ}

/-- Subtracting the constant skew part and dividing by `κ`. -/
private theorem normalized_equation (hd : 3 ≤ d) {x : Vec d} {r κ δ : ℝ} (hr : 0 < r)
    (hκ : 0 < κ) {k₀ : Mat d} (hk : k₀.transpose = -k₀) {c : Vec d → Mat d}
    (hc : AEStronglyMeasurable c (volumeOn (euclideanBall x r)))
    (hclose : ∀ᵐ y ∂volumeOn (euclideanBall x r), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (c y - κ • (1 + k₀)) ξ) ≤ δ * κ * vecEuclideanNorm ξ)
    {e F : Vec d → Vec d}
    (he : ∀ i, MemLp (fun y => e y i) (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall x r)))
    (hF : ∀ i, MemLp (fun y => F y i) (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall x r)))
    {f : Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal d) (volumeOn (euclideanBall x r)))
    (u : H1Function (euclideanBall x r))
    (heq : ∀ φ : WeakTestFunction (euclideanBall x r),
      (∫ y in euclideanBall x r, vecDot (matVecMul (c y) (u.grad y)) (φ.grad y)) +
          (∫ y in euclideanBall x r, vecDot (e y) (u.grad y) * φ y) =
        -(∫ y in euclideanBall x r, vecDot (F y) (φ.grad y)) +
          ∫ y in euclideanBall x r, f y * φ y) :
    IsWeakDivergenceFormSolutionOn (fun y => κ⁻¹ • (c y - κ • k₀)) (euclideanBall x r) u
      (fun y => κ⁻¹ * (f y - vecDot (e y) (u.grad y))) (fun y => κ⁻¹ • F y) := by
  revert u
  set B := euclideanBall x r with hB
  intro u heq
  have : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_volumeOn_euclideanBall _ hr.le
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith only [h3])
  have h1d : (1 : ℝ≥0∞) ≤ ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [h3])
  -- integrability
  set a₀ : Vec d → Mat d := fun y => κ⁻¹ • (c y - κ • k₀) with ha₀
  have hav (i : Fin d) : MemLp (fun y => matVecMul (a₀ y) (u.grad y) i) 2 (volumeOn B) :=
    memLp_matVecMul_of_isMatrixPerturbationLE_one
      (aestronglyMeasurable_inv_smul_entry hc k₀ κ)
      (hclose.mono fun _ hy => isMatrixPerturbationLE_inv_smul hκ hy) u.gradMemL2 i
  have hkv (i : Fin d) : MemLp (fun y => matVecMul k₀ (u.grad y) i) 2 (volumeOn B) := by
    simp only [matVecMul_apply]
    exact memLp_finsetSum Finset.univ fun j _ => (u.gradMemL2 j).const_mul (k₀ i j)
  have hF2 (i : Fin d) : MemLp (fun y => F y i) 2 (volumeOn B) := (hF i).mono_exponent h2d
  have hev : Integrable (fun y => vecDot (e y) (u.grad y)) (volumeOn B) :=
    integrableOn_vecDot_of_memVectorL2On (fun i => (he i).mono_exponent h2d) u.gradMemL2
  have hf1 : Integrable f (volumeOn B) := memLp_one_iff_integrable.1 (hf.mono_exponent h1d)
  have hbdd (φ : WeakTestFunction B) {g : Vec d → ℝ} (hg : Integrable g (volumeOn B)) :
      Integrable (fun y => g y * φ y) (volumeOn B) :=
    memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hg).mul (φ.memLp_toFun ∞))
  intro φ
  have hflux : IntegrableOn (fun y => vecDot (matVecMul (a₀ y) (u.grad y)) (φ.grad y)) B :=
    integrableOn_vecDot_of_memVectorL2On hav (fun i => φ.memLp_partialDeriv i 2)
  have hkflux : IntegrableOn (fun y => vecDot (matVecMul k₀ (u.grad y)) (φ.grad y)) B :=
    integrableOn_vecDot_of_memVectorL2On hkv (fun i => φ.memLp_partialDeriv i 2)
  have hsrc : IntegrableOn (fun y => κ⁻¹ * (f y - vecDot (e y) (u.grad y)) * φ y) B :=
    hbdd φ ((hf1.sub hev).const_mul κ⁻¹)
  have hforce : IntegrableOn (fun y => vecDot (κ⁻¹ • F y) (φ.grad y)) B :=
    integrableOn_vecDot_of_memVectorL2On (fun i => (hF2 i).const_mul κ⁻¹)
      (fun i => φ.memLp_partialDeriv i 2)
  refine ⟨⟨hflux, hsrc, hforce⟩, ?_⟩
  have hc_eq : ∫ y in B, vecDot (matVecMul (c y) (u.grad y)) (φ.grad y) =
      κ * ∫ y in B, vecDot (matVecMul (a₀ y) (u.grad y)) (φ.grad y) := by
    have hpt (y : Vec d) : vecDot (matVecMul (c y) (u.grad y)) (φ.grad y) =
        κ * (vecDot (matVecMul (a₀ y) (u.grad y)) (φ.grad y) +
          vecDot (matVecMul k₀ (u.grad y)) (φ.grad y)) := by
      have hcy : c y = κ • (a₀ y + k₀) := by
        simp only [ha₀, smul_add, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul,
          sub_add_cancel]
      change (c y).mulVec (u.grad y) ⬝ᵥ φ.grad y =
        κ * ((a₀ y).mulVec (u.grad y) ⬝ᵥ φ.grad y + k₀.mulVec (u.grad y) ⬝ᵥ φ.grad y)
      rw [hcy, Matrix.smul_mulVec, Matrix.add_mulVec, smul_dotProduct, add_dotProduct,
        smul_eq_mul]
    simp_rw [hpt]
    rw [integral_const_mul, integral_add hflux hkflux,
      integral_vecDot_matVecMul_skew_eq_zero hk u φ, add_zero]
  have hsrc_eq : ∫ y in B, κ⁻¹ * (f y - vecDot (e y) (u.grad y)) * φ y =
      κ⁻¹ * ((∫ y in B, f y * φ y) - ∫ y in B, vecDot (e y) (u.grad y) * φ y) := by
    rw [← integral_sub (hbdd φ hf1) (hbdd φ hev), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change κ⁻¹ * (f y - vecDot (e y) (u.grad y)) * φ y =
      κ⁻¹ * (f y * φ y - vecDot (e y) (u.grad y) * φ y)
    ring
  have hforce_eq : ∫ y in B, vecDot (κ⁻¹ • F y) (φ.grad y) =
      κ⁻¹ * ∫ y in B, vecDot (F y) (φ.grad y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact smul_dotProduct κ⁻¹ (F y) (φ.grad y)
  have h := heq φ
  rw [hc_eq] at h
  rw [hsrc_eq, hforce_eq]
  have hκA : ∫ y in B, vecDot (matVecMul (a₀ y) (u.grad y)) (φ.grad y) =
      κ⁻¹ * (κ * ∫ y in B, vecDot (matVecMul (a₀ y) (u.grad y)) (φ.grad y)) :=
    (inv_mul_cancel_left₀ hκ.ne' _).symm
  rw [hκA, eq_sub_of_add_eq h]
  ring

/-- The equation `-∇ · c∇u + e · ∇u = ∇ · F + f` on `B_r(x)`, with `c` within `δ κ` of
`κ (1 + k₀)`, becomes after division by `κ` and the change of variables
`y ↦ x + 2 r y` an equation on the ball of radius `1/2` with coefficients within `δ` of the
identity everywhere, data in the same spaces, and solution gradient `∇u (x + 2 r y)`. -/
theorem exists_rescaled_equation (hd : 3 ≤ d) {x : Vec d} {r κ δ : ℝ} (hr : 0 < r)
    (hκ : 0 < κ) (hδ0 : 0 ≤ δ) {k₀ : Mat d} (hk : k₀.transpose = -k₀) {c : Vec d → Mat d}
    (hc : AEStronglyMeasurable c (volumeOn (euclideanBall x r)))
    (hclose : ∀ᵐ y ∂volumeOn (euclideanBall x r), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (c y - κ • (1 + k₀)) ξ) ≤ δ * κ * vecEuclideanNorm ξ)
    {e F : Vec d → Vec d}
    (he : ∀ i, MemLp (fun y => e y i) (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall x r)))
    (hF : ∀ i, MemLp (fun y => F y i) (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall x r)))
    {f : Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal d) (volumeOn (euclideanBall x r)))
    (u : H1Function (euclideanBall x r))
    (heq : ∀ φ : WeakTestFunction (euclideanBall x r),
      (∫ y in euclideanBall x r, vecDot (matVecMul (c y) (u.grad y)) (φ.grad y)) +
          (∫ y in euclideanBall x r, vecDot (e y) (u.grad y) * φ y) =
        -(∫ y in euclideanBall x r, vecDot (F y) (φ.grad y)) +
          ∫ y in euclideanBall x r, f y * φ y) :
    ∃ (a : Vec d → Mat d) (e' F' : Vec d → Vec d) (f' : Vec d → ℝ)
      (v : H1Function (euclideanBall (0 : Vec d) (1 / 2))),
      (∀ i j, AEStronglyMeasurable (fun y => a y i j) volume) ∧
      (∀ᵐ y ∂volume, IsMatrixPerturbationLE δ (a y) 1) ∧
      (∀ i, MemLp (fun y => e' y i) (ENNReal.ofReal (2 * d))
        (volumeOn (euclideanBall (0 : Vec d) (1 / 2)))) ∧
      (∀ i, MemLp (fun y => F' y i) (ENNReal.ofReal (2 * d))
        (volumeOn (euclideanBall (0 : Vec d) (1 / 2)))) ∧
      MemLp f' (ENNReal.ofReal d) (volumeOn (euclideanBall (0 : Vec d) (1 / 2))) ∧
      (∀ φ : WeakTestFunction (euclideanBall (0 : Vec d) (1 / 2)),
        ∫ y in euclideanBall (0 : Vec d) (1 / 2),
            vecDot (matVecMul (a y) (v.grad y)) (φ.grad y) =
          -(∫ y in euclideanBall (0 : Vec d) (1 / 2), vecDot (F' y) (φ.grad y)) +
            ∫ y in euclideanBall (0 : Vec d) (1 / 2),
              (f' y - vecDot (e' y) (v.grad y)) * φ y) ∧
      v.grad = fun y => u.grad ((2 * r) • y + x) := by
  revert u
  set B := euclideanBall x r with hB
  intro u heq
  -- rescaling to the ball of radius `1/2`
  set ρ : ℝ := (2 * r)⁻¹ with hρdef
  have hρ : 0 < ρ := inv_pos.mpr (by positivity)
  set z : Vec d := -(ρ • x) with hz
  set T : Vec d → Vec d := fun y => ρ⁻¹ • (y - z) with hT
  set S := euclideanBall (0 : Vec d) (1 / 2) with hS
  have hdom : affineDomain z ρ B = S := by
    rw [hB, affineDomain_ball z x hρ hr]
    have h1 : ρ • x + z = 0 := by rw [hz, add_neg_cancel]
    have h2 : ρ * r = 1 / 2 := by
      rw [hρdef]
      field_simp
    rw [h1, h2]
  have hmp : MeasurePreserving T (volumeOn S) (ENNReal.ofReal (ρ ^ d) • volumeOn B) := by
    rw [← hdom]
    exact measurePreserving_affineInv z hρ B
  have hpull {g : Vec d → ℝ} {p : ℝ≥0∞} (hg : MemLp g p (volumeOn B)) :
      MemLp (fun y => g (T y)) p (volumeOn S) :=
    (hg.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp
  have hSm : MeasurableSet S := measurableSet_euclideanBall _ _
  classical
  set a₀ : Vec d → Mat d := fun y => κ⁻¹ • (c y - κ • k₀) with ha₀
  have ha₀close : ∀ᵐ y ∂volumeOn B, IsMatrixPerturbationLE δ (a₀ y) 1 :=
    hclose.mono fun _ hy => isMatrixPerturbationLE_inv_smul hκ hy
  set a : Vec d → Mat d := S.piecewise (fun y => a₀ (T y)) (fun _ => 1) with ha
  have ham (i j : Fin d) : AEStronglyMeasurable (fun y => a y i j) volume := by
    have hid : (fun y => a y i j) =
        S.piecewise (fun y => a₀ (T y) i j) (fun _ => (1 : Mat d) i j) := by
      funext y
      by_cases hy : y ∈ S <;> simp [ha, hy]
    rw [hid]
    refine AEStronglyMeasurable.piecewise hSm ?_ aestronglyMeasurable_const
    exact ((aestronglyMeasurable_inv_smul_entry hc k₀ κ i j).smul_measure
      _).comp_measurePreserving hmp
  have haclose : ∀ᵐ y ∂volume, IsMatrixPerturbationLE δ (a y) 1 := by
    have hS' : ∀ᵐ y ∂volumeOn S, IsMatrixPerturbationLE δ (a₀ (T y)) 1 :=
      hmp.quasiMeasurePreserving.ae (Measure.ae_smul_measure ha₀close _)
    filter_upwards [(ae_restrict_iff' hSm).1 hS'] with y hy
    by_cases hyS : y ∈ S
    · rw [ha, Set.piecewise_eq_of_mem _ _ _ hyS]
      exact hy hyS
    · rw [ha, Set.piecewise_eq_of_notMem _ _ _ hyS]
      intro ξ
      have h0 : matVecMul ((1 : Mat d) - 1) ξ = 0 := by
        rw [sub_self]
        exact Matrix.zero_mulVec ξ
      rw [h0]
      simpa [vecEuclideanNorm, vecNormSq, vecDot] using
        mul_nonneg hδ0 (vecEuclideanNorm_nonneg ξ)
  set v : H1Function S := castH1 hdom (affineH1 u z hρ) with hv
  have hvgrad : v.grad = fun y => u.grad (T y) := by
    rw [hv, castH1_grad]
    rfl
  have hscaled : IsWeakDivergenceFormSolutionOn (fun y => a₀ (T y)) S v
      (fun y => ρ⁻¹ * (κ⁻¹ * (f (T y) - vecDot (e (T y)) (u.grad (T y)))))
      (fun y => κ⁻¹ • F (T y)) := by
    have h := affine_weakSolution
      (normalized_equation hd hr hκ hk hc hclose he hF hf u heq) z hρ
    have key : ∀ (U : Set (Vec d)) (hU : affineDomain z ρ B = U),
        IsWeakDivergenceFormSolutionOn (fun y => a₀ (T y)) U (castH1 hU (affineH1 u z hρ))
          (fun y => ρ⁻¹ * (κ⁻¹ * (f (T y) - vecDot (e (T y)) (u.grad (T y)))))
          (fun y => κ⁻¹ • F (T y)) := by
      rintro U rfl
      exact h
    exact key S hdom
  refine ⟨a, fun y => (ρ⁻¹ * κ⁻¹) • e (T y), fun y => κ⁻¹ • F (T y),
    fun y => ρ⁻¹ * κ⁻¹ * f (T y), v, ham, haclose,
    fun i => (hpull (he i)).const_mul (ρ⁻¹ * κ⁻¹), fun i => (hpull (hF i)).const_mul κ⁻¹,
    (hpull hf).const_mul (ρ⁻¹ * κ⁻¹), fun φ => ?_, ?_⟩
  · have h := (hscaled φ).2
    have hflux : ∫ y in S, vecDot (matVecMul (a y) (v.grad y)) (φ.grad y) =
        ∫ y in S, vecDot (matVecMul (a₀ (T y)) (v.grad y)) (φ.grad y) := by
      refine setIntegral_congr_fun hSm fun y hy => ?_
      simp only [ha, Set.piecewise_eq_of_mem _ _ _ hy]
    have hsrc : ∫ y in S, (ρ⁻¹ * κ⁻¹ * f (T y) -
          vecDot ((ρ⁻¹ * κ⁻¹) • e (T y)) (v.grad y)) * φ y =
        ∫ y in S, ρ⁻¹ * (κ⁻¹ * (f (T y) - vecDot (e (T y)) (u.grad (T y)))) * φ y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have hdot : vecDot ((ρ⁻¹ * κ⁻¹) • e (T y)) (v.grad y) =
          ρ⁻¹ * κ⁻¹ * vecDot (e (T y)) (u.grad (T y)) := by
        rw [hvgrad]
        exact smul_dotProduct (ρ⁻¹ * κ⁻¹) (e (T y)) (u.grad (T y))
      simp only [hdot]
      ring
    rw [hflux, hsrc, h]
    ring
  · rw [hvgrad]
    funext y
    have hTy : T y = (2 * r) • y + x := by
      simp only [hT, hz, hρdef, inv_inv, sub_neg_eq_add, smul_add,
        smul_inv_smul₀ (show (2 * r) ≠ 0 by positivity)]
    rw [hTy]

end IsotropicDrift.Foundations.RoughGradient
