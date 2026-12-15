/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Proofs.CloseHarmonic.Gradient
import IsotropicDrift.Proofs.InstallProfile.Energy
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Proofs.InstallProfile.Tools
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import IsotropicDrift.Foundations.ConstitutiveCore.InnerNormalization
import IsotropicDrift.Foundations.PatchCore.GradientLocal
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.GradientCore.CoefficientSampling
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# The two local current bounds on one ball

The estimates behind `e.rep.local` (Section 13) on a single ball
`B_{4ℓ}(z)`: the energy estimate off the removed set, and the gradient theorem for the
increasing pair, stated for an abstract coefficient, force and cutoff.
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem installProfile_vecNorm_aemeasurable {U : Set (Vec d)} {F : Vec d → Vec d}
    {p : ℝ≥0∞} (hF : VecMemLp p U F) :
    MemLp (fun x => vecEuclideanNorm (F x)) p (volume.restrict U) :=
  GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn U p F from hF)

private theorem installProfile_indicator_memLp {U S : Set (Vec d)} (hS : MeasurableSet S)
    {F : Vec d → Vec d} {p : ℝ≥0∞} (hF : VecMemLp p U F) : VecMemLp p U (vecIndicator S F) := by
  intro i
  have e : (fun x => vecIndicator S F x i) = S.indicator (fun x => F x i) := by
    funext x
    by_cases hx : x ∈ S <;> simp [vecIndicator, hx]
  rw [e]
  exact (hF i).indicator hS

/-- The pointwise bound of the current off a set containing the removed set. -/
private theorem installProfile_current_bound {a : Mat d} (ha : OpNormLe (a - 1) (1 / 4))
    (g w : Vec d) :
    vecEuclideanNorm (matVecMul a.transpose g + w) ≤
      2 * vecEuclideanNorm g + vecEuclideanNorm w := by
  have hat : OpNormLe (a.transpose - 1) (1 / 4) := by
    have h := OpNormLe.transpose (by norm_num : (0 : ℝ) ≤ 1 / 4) ha
    rwa [Matrix.transpose_sub, Matrix.transpose_one] at h
  have h1 : matVecMul (1 : Mat d) g = g := Matrix.one_mulVec g
  have h2 : matVecMul (a.transpose - 1) g = matVecMul a.transpose g - matVecMul 1 g :=
    Matrix.sub_mulVec _ _ _
  have herr := hat g
  rw [h2, h1] at herr
  have h3 := vecEuclideanNorm_add_le (matVecMul a.transpose g - g) g
  rw [sub_add_cancel] at h3
  have h4 := vecEuclideanNorm_add_le (matVecMul a.transpose g) w
  have h5 := vecEuclideanNorm_nonneg g
  linarith only [herr, h3, h4, h5]

/-- **The local current bounds on one ball** (Section 13). The constants depend
only on the dimension and on the bounds `A₀`, `A₁` for the oscillation of the solution and for
the force; `κg` are the constants of `t.gradient`. -/
theorem installProfile_local_core (hd : 3 ≤ d) (A₀ A₁ : ℝ) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) :
    ∃ (C : ℝ) (κg : KitConstants d), 1 ≤ C ∧ ∀ p : ConstructionParams d, κg.Standing p →
      p.K.cEff ≤ 1 / 8 → ∀ (n : ℕ) (Us Vs : Set (Label d)), IsIncreasingPairBalls p n Us Vs →
      ballsSet Us ⊆ ballsSet Vs → MeasurableSet (ballsSet Us) → MeasurableSet (ballsSet Vs) →
      ∀ (z : Vec d) (ℓ : ℝ), 0 < ℓ → ∀ (a : Vec d → Mat d) (F : Vec d → Vec d)
        (u : H1Function (eBall z (4 * ℓ))),
        AEStronglyMeasurable a (volume.restrict (eBall z (4 * ℓ))) →
        (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (eBall z (4 * ℓ)), OpNormLe (a x) M) →
        (∃ κ : ℝ, 0 < κ ∧ ∀ᵐ x ∂volume.restrict (eBall z (4 * ℓ)), ∀ ξ : Vec d,
          κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
        (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ ballsSet Us →
          OpNormLe (a x - 1) (2 * p.K.cEff)) →
        (∀ᵐ x ∂volume.restrict (eBall z (4 * ℓ)), x ∈ ballsSet Us → F x = 0) →
        VecMemLp (2 * d : ℕ) (eBall z (4 * ℓ)) (fun x => u x • F x) →
        (∀ φ : H10Function (eBall z (4 * ℓ)), ∫ x in eBall z (4 * ℓ),
          vecDot (matVecMul (a x).transpose (u.grad x) + u x • F x) (φ.grad x) = 0) →
        ∀ ξ : Vec d → ℝ, EucLip ((0.18 * ℓ)⁻¹) ξ → (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) →
          tsupport ξ ⊆ eBall z (4 * ℓ) → (∀ x ∈ eBall z (2 * ℓ), ξ x = 1) →
          (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ (0.18 * ℓ)⁻¹) →
          (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ballsSet Us → classicalGradient ξ x = 0) →
        ∀ P : ℝ, 0 ≤ P → (∀ x ∈ eBall z (4 * ℓ), |u x - 1| ≤ A₀ * P) →
          ENNReal.ofReal ℓ * avgLpNorm (2 * d : ℕ) (eBall z (4 * ℓ))
              (fun x => vecEuclideanNorm (u x • F x)) ≤ ENNReal.ofReal (A₁ * P) →
          ENNReal.ofReal ℓ * vecAvgLpNorm 2 (eBall z (2 * ℓ))
              (vecIndicator (ballsSet Us)ᶜ
                (fun x => matVecMul (a x).transpose (u.grad x) + u x • F x)) ≤
            ENNReal.ofReal (C * P) ∧
          ENNReal.ofReal ℓ * vecAvgLpNorm (2 * d : ℕ) (eBall z ℓ)
              (vecIndicator (ballsSet Vs)ᶜ
                (fun x => matVecMul (a x).transpose (u.grad x) + u x • F x)) ≤
            ENNReal.ofReal (C * 2 ^ (κg.C * ((n : ℝ) + 10) ^ 2) * P) := by
  obtain ⟨κg, hgrad⟩ := t_gradient (d := d) hd
  let C₁ : ℝ := 2 ^ d * (64 * A₀ + 4 * A₁)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨max (2 * C₁ + 10 * A₁) 1, κg, le_max_right _ _, ?_⟩
  intro p hstd hcEff n Us Vs hpair hUV hUm hVm z ℓ hℓ a F u ham ⟨M, hM⟩ ⟨κ, hκ, hell⟩ hnear
    hF0 huF heq ξ hξ hξr hξs hξ1 hξg hξ0 P hP hosc hforce
  let U := eBall z (4 * ℓ)
  have h4 : 0 < 4 * ℓ := by positivity
  have h2 : 0 < 2 * ℓ := by positivity
  have hU : IsOpen U := HarnackCore.isOpen_eBall z h4
  have hUt : volume U ≠ ⊤ := installProfile_volume_eBall_ne_top z h4
  have hU0 : volume U ≠ 0 := (installProfile_volume_eBall_pos z h4).ne'
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hB2U : eBall z (2 * ℓ) ⊆ U := HarnackCore.eBall_mono_radius z (by linarith only [hℓ])
  have hB1B2 : eBall z ℓ ⊆ eBall z (2 * ℓ) :=
    HarnackCore.eBall_mono_radius z (by linarith only [hℓ])
  have hnear' : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ ballsSet Us →
      OpNormLe (a x - 1) (1 / 4) :=
    hnear.mono fun x hx h => (hx h).mono (by linarith only [hcEff])
  -- the flux is square integrable
  have hbc : RoughDrift.IsBoundedCoercive a U κ (max M 0) :=
    RoughDrift.isBoundedCoercive_of ham hM hell
  have huF2 : MemVectorL2On U (fun x => u x • F x) := fun i =>
    (huF i).mono_exponent (by
      exact_mod_cast (show 2 ≤ 2 * d by omega))
  have hJ : MemVectorL2On U (fun x => matVecMul (a x).transpose (u.grad x) + u x • F x) :=
    fun i => (RoughDrift.memVectorL2On_matVecMul_transpose hbc u.gradMemL2 i).add (huF2 i)
  -- the energy estimate off the removed set
  have hξc : HasCompactSupport ξ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (K := Metric.closedBall z (4 * ℓ)) (isCompact_closedBall _ _) fun x hx => ?_
    have h : vecEuclideanNorm (x - z) < 4 * ℓ := hξs (subset_tsupport _ hx)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans h.le
  have hS0 : ∀ᵐ x ∂volume.restrict U, x ∈ ballsSet Us →
      classicalGradient ξ x = 0 ∧ F x = 0 ∧
        0 ≤ vecDot (u.grad x) (matVecMul (a x) (u.grad x)) := by
    filter_upwards [ae_restrict_of_ae hξ0, hF0, hell] with x h1 h2 h3 hx
    exact ⟨h1 hx, h2 hx, (mul_nonneg hκ.le (vecNormSq_nonneg _)).trans (h3 _)⟩
  let M₀ : ℝ := A₀ * P
  have hM₀ : 0 ≤ M₀ := mul_nonneg hA₀ hP
  have henergy := installProfile_energy_off hU hUt u hJ huF2 heq hξ
    (inv_nonneg.mpr (by positivity)) hξr hξc hξs hξg hUm hS0 (ae_restrict_of_ae hnear')
    (k := 1) (M := M₀) hosc (HarnackCore.isOpen_eBall z h2).measurableSet hB2U hξ1
  -- the force norm as a real number
  let N : Vec d → ℝ := fun x => vecEuclideanNorm (u x • F x)
  have hN : MemLp N (2 * d : ℕ) (volume.restrict U) :=
    installProfile_vecNorm_aemeasurable huF
  have hNfin : avgLpNorm (2 * d : ℕ) U N ≠ ⊤ :=
    (hN.smul_measure (ENNReal.inv_ne_top.mpr hU0)).eLpNorm_ne_top
  let Φ : ℝ := (avgLpNorm (2 * d : ℕ) U N).toReal
  have hΦ0 : 0 ≤ Φ := ENNReal.toReal_nonneg
  have hΦ : avgLpNorm (2 * d : ℕ) U N = ENNReal.ofReal Φ := (ENNReal.ofReal_toReal hNfin).symm
  have hℓΦ : ℓ * Φ ≤ A₁ * P := by
    have h : ENNReal.ofReal ℓ * avgLpNorm (2 * d : ℕ) U N ≤ ENNReal.ofReal (A₁ * P) := hforce
    rw [hΦ, ← ENNReal.ofReal_mul hℓ.le] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA₁ hP)).mp h
  have hN2 : MemLp N 2 (volume.restrict U) :=
    hN.mono_exponent (by exact_mod_cast (show 2 ≤ 2 * d by omega))
  have hNint : ∫ x in U, vecNormSq (u x • F x) ≤ Φ ^ 2 * (volume U).toReal := by
    have hmono : avgLpNorm 2 U N ≤ avgLpNorm (2 * d : ℕ) U N :=
      PoincareForms.avgLpNorm_mono_exponent
        (by exact_mod_cast (show 2 ≤ 2 * d by omega))
        (installProfile_volume_eBall_pos z h4) hUt.lt_top N
    have habs : (fun x => |N x|) = N := by
      funext x
      exact abs_of_nonneg (vecEuclideanNorm_nonneg _)
    have h2' := ConstitutiveCore.avgLpNorm_two_abs_eq_ofReal_sqrt_div hN2
      (installProfile_volume_eBall_pos z h4) hUt
    rw [habs] at h2'
    rw [h2', hΦ] at hmono
    have h := (ENNReal.ofReal_le_ofReal_iff hΦ0).mp hmono
    have hv : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hv)] at h
    have e : ∫ x in U, vecNormSq (u x • F x) = ∫ x in U, N x ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact (vecEuclideanNorm_sq _).symm
    rw [e]
    have hI : 0 ≤ ∫ x in U, N x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt hI, mul_pow, Real.sq_sqrt hv.le] at h'
  -- the gradient off the removed set on `B_{2ℓ}`
  let G : Vec d → ℝ := fun x => vecEuclideanNorm ((ballsSet Us)ᶜ.indicator u.grad x)
  have hGeq : G = fun x => vecEuclideanNorm (vecIndicator (ballsSet Us)ᶜ u.grad x) := by
    funext x
    by_cases hx : x ∈ (ballsSet Us)ᶜ <;> simp only [G, vecIndicator, hx, ite_true, ite_false,
      indicator_of_mem, indicator_of_notMem, not_false_eq_true]
  have hG : MemLp G 2 (volume.restrict (eBall z (2 * ℓ))) := by
    rw [hGeq]
    refine installProfile_vecNorm_aemeasurable
      (installProfile_indicator_memLp hUm.compl fun i => ?_)
    exact (u.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hB2U)
  let A : ℝ := 2 ^ d * (64 * M₀ / ℓ + 4 * Φ)
  have hA : 0 ≤ A := by positivity
  have hN4 : avgLpNorm 2 (eBall z (2 * ℓ)) G ≤ ENNReal.ofReal A := by
    refine installProfile_avgLpNorm_two_le (installProfile_volume_eBall_pos z h2).ne'
      (installProfile_volume_eBall_ne_top z h2) hG hA ?_
    have hvol : (volume U).toReal = 2 ^ d * (volume (eBall z (2 * ℓ))).toReal := by
      have h := installProfile_volume_eBall_mul z h2 (k := 2) two_pos
      rw [show 2 * (2 * ℓ) = 4 * ℓ by ring] at h
      change (volume (eBall z (4 * ℓ))).toReal = _
      rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have e : ∫ x in eBall z (2 * ℓ), G x ^ 2 =
        ∫ x in eBall z (2 * ℓ), vecNormSq ((ballsSet Us)ᶜ.indicator u.grad x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact vecEuclideanNorm_sq _
    rw [e]
    set V := (volume (eBall z (2 * ℓ))).toReal with hV
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    have hbound : ∫ x in eBall z (2 * ℓ),
        vecNormSq ((ballsSet Us)ᶜ.indicator u.grad x) ≤
        (132 * (M₀ ^ 2 * ((0.18 * ℓ)⁻¹) ^ 2) + 12 * Φ ^ 2) * (2 ^ d * V) := by
      refine henergy.trans ?_
      rw [← hvol]
      have h := mul_le_mul_of_nonneg_left hNint (show (0 : ℝ) ≤ 12 by norm_num)
      exact (add_le_add le_rfl h).trans_eq (by ring)
    refine hbound.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hV0
    have hX : 0 ≤ M₀ / ℓ := div_nonneg hM₀ hℓ.le
    have hLsq : M₀ ^ 2 * ((0.18 * ℓ)⁻¹) ^ 2 = (M₀ / ℓ) ^ 2 * (2500 / 81) := by
      field_simp
      ring
    have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
    have hsq : (64 * (M₀ / ℓ)) ^ 2 + (4 * Φ) ^ 2 ≤ (64 * M₀ / ℓ + 4 * Φ) ^ 2 := by
      have h := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 64 by norm_num) hX)
        (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hΦ0)
      rw [show 64 * M₀ / ℓ = 64 * (M₀ / ℓ) from mul_div_assoc _ _ _,
        add_sq (64 * (M₀ / ℓ))]
      linarith only [h]
    have hcoef : 132 * (M₀ ^ 2 * ((0.18 * ℓ)⁻¹) ^ 2) + 12 * Φ ^ 2 ≤
        (64 * M₀ / ℓ + 4 * Φ) ^ 2 := by
      refine le_trans ?_ hsq
      rw [hLsq, mul_pow, mul_pow]
      have h1 := sq_nonneg (M₀ / ℓ)
      have h2 := sq_nonneg Φ
      linarith only [h1, h2]
    calc
      _ ≤ (64 * M₀ / ℓ + 4 * Φ) ^ 2 * 2 ^ d :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ (64 * M₀ / ℓ + 4 * Φ) ^ 2 * (2 ^ d * 2 ^ d) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h2d) (sq_nonneg _)
      _ = A ^ 2 := by
        simp only [A]
        ring
  have hℓA : ℓ * A ≤ C₁ * P := by
    have e : ℓ * A = 2 ^ d * (64 * M₀ + 4 * (ℓ * Φ)) := by
      simp only [A]
      field_simp
    rw [e]
    simp only [C₁, M₀]
    rw [mul_assoc (2 ^ d : ℝ) _ P]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := mul_le_mul_of_nonneg_left hℓΦ (show (0 : ℝ) ≤ 4 by norm_num)
    exact (add_le_add le_rfl h).trans_eq (by ring)
  have hℓN4 : ENNReal.ofReal ℓ * avgLpNorm 2 (eBall z (2 * ℓ)) G ≤ ENNReal.ofReal (C₁ * P) := by
    refine (mul_le_mul_right hN4 _).trans ?_
    rw [← ENNReal.ofReal_mul hℓ.le]
    exact ENNReal.ofReal_le_ofReal hℓA
  -- force norms on the smaller balls
  have hF2 : ENNReal.ofReal ℓ * avgLpNorm (2 * d : ℕ) (eBall z (2 * ℓ)) N ≤
      ENNReal.ofReal (2 * (A₁ * P)) := by
    have h := installProfile_avgLpNorm_ball z h2 (K := 2) one_le_two (p := ((2 * d : ℕ) : ℝ≥0∞))
      (c := 2) (by
        have e : (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = ((d : ℝ) * 2)⁻¹ := by
          rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
          push_cast
          ring
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [e, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (Real.rpow_one _).le
        have h : (d : ℝ) * ((d : ℝ) * 2)⁻¹ = 1 / 2 := by field_simp
        rw [h]
        norm_num) N
    rw [show 2 * (2 * ℓ) = 4 * ℓ by ring] at h
    refine (mul_le_mul_right h _).trans ?_
    rw [mul_left_comm, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_right hforce _
  have hF1 : ENNReal.ofReal ℓ * avgLpNorm (2 * d : ℕ) (eBall z ℓ) N ≤
      ENNReal.ofReal (2 * (A₁ * P)) := by
    have h := installProfile_avgLpNorm_ball z hℓ (K := 4) (by norm_num)
      (p := ((2 * d : ℕ) : ℝ≥0∞)) (c := 2) (by
        have e : (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal = ((d : ℝ) * 2)⁻¹ := by
          rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
          push_cast
          ring
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h4' : (4 : ℝ) = 2 ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          norm_num
        rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), h4',
          ← Real.rpow_mul two_pos.le]
        refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (Real.rpow_one _).le
        have h : (d : ℝ) * ((d : ℝ) * 2)⁻¹ = 1 / 2 := by field_simp
        rw [h]
        norm_num) N
    refine (mul_le_mul_right h _).trans ?_
    rw [mul_left_comm, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_right hforce _
  -- the current off a larger set
  have hJbound (S : Set (Vec d)) (hS : MeasurableSet S) (hUS : ballsSet Us ⊆ S)
      (B : Set (Vec d)) (hBU : B ⊆ U) (q : ℝ≥0∞) (hq : 1 ≤ q)
      (hq' : q ≤ ((2 * d : ℕ) : ℝ≥0∞)) :
      vecAvgLpNorm q B (vecIndicator Sᶜ
          (fun x => matVecMul (a x).transpose (u.grad x) + u x • F x)) ≤
        ENNReal.ofReal 2 * avgLpNorm q B
            (fun x => vecEuclideanNorm (vecIndicator Sᶜ u.grad x)) + avgLpNorm q B N := by
    have hμ : volume.restrict B ≤ volume.restrict U := Measure.restrict_mono_set volume hBU
    have hJm : VecMemLp 2 B (vecIndicator Sᶜ
        (fun x => matVecMul (a x).transpose (u.grad x) + u x • F x)) :=
      installProfile_indicator_memLp hS.compl fun i => (hJ i).mono_measure hμ
    have hgm : VecMemLp 2 B (vecIndicator Sᶜ u.grad) :=
      installProfile_indicator_memLp hS.compl fun i => (u.gradMemL2 i).mono_measure hμ
    unfold vecAvgLpNorm
    refine installProfile_avgLpNorm_le_add hq zero_le_two
      (installProfile_vecNorm_aemeasurable hJm).aestronglyMeasurable
      (installProfile_vecNorm_aemeasurable hgm).aestronglyMeasurable
      (hN.aestronglyMeasurable.mono_measure hμ) ?_
    filter_upwards [ae_mono hμ (ae_restrict_of_ae hnear')] with x hx
    rw [abs_of_nonneg (vecEuclideanNorm_nonneg _), abs_of_nonneg (vecEuclideanNorm_nonneg _),
      abs_of_nonneg (show 0 ≤ N x from vecEuclideanNorm_nonneg _)]
    by_cases hxS : x ∈ Sᶜ
    · have h := installProfile_current_bound (hx fun h => hxS (hUS h)) (u.grad x) (u x • F x)
      simp only [vecIndicator, hxS, ite_true]
      exact h
    · have h0 : vecEuclideanNorm (0 : Vec d) = 0 := vecEuclideanNorm_eq_zero_iff.mpr rfl
      simp only [vecIndicator, hxS, ite_false, h0, mul_zero, zero_add]
      exact vecEuclideanNorm_nonneg _
  have h2d1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have h22d : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hC₁A : 0 ≤ A₁ * P := mul_nonneg hA₁ hP
  have hCP : 0 ≤ C₁ * P := mul_nonneg hC₁ hP
  constructor
  · -- the `L²` bound
    have h := hJbound (ballsSet Us) hUm Subset.rfl (eBall z (2 * ℓ)) hB2U 2 one_le_two h22d
    rw [← hGeq] at h
    have hN22 : avgLpNorm 2 (eBall z (2 * ℓ)) N ≤
        avgLpNorm (2 * d : ℕ) (eBall z (2 * ℓ)) N :=
      PoincareForms.avgLpNorm_mono_exponent h22d (installProfile_volume_eBall_pos z h2)
        (installProfile_volume_eBall_ne_top z h2).lt_top N
    refine (mul_le_mul_right (h.trans (add_le_add le_rfl hN22)) _).trans ?_
    rw [mul_add, mul_left_comm]
    refine (add_le_add (mul_le_mul_right hℓN4 _) hF2).trans ?_
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg zero_le_two hCP)
      (mul_nonneg zero_le_two hC₁A)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : 2 * C₁ + 10 * A₁ ≤ max (2 * C₁ + 10 * A₁) 1 := le_max_left _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hle hP)
    have h := hC₁A
    linarith only [h]
  · -- the `L^{2d}` bound
    let Λ : ℝ := 2 ^ (κg.C * ((n : ℝ) + 10) ^ 2)
    have hΛ1 : 1 ≤ Λ := Real.one_le_rpow one_le_two
      (mul_nonneg (zero_le_one.trans κg.one_le_C) (sq_nonneg _))
    have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
    let aT : Vec d → Mat d := fun x => (a x).transpose
    have hnearT : NearIdentityOff p (eBall z (2 * ℓ)) (ballsSet Us) aT := by
      have hμ : volume.restrict (eBall z (2 * ℓ)) ≤ volume.restrict U :=
        Measure.restrict_mono_set volume hB2U
      refine ⟨?_, ⟨max M 0, ?_⟩, ⟨κ, hκ, ?_⟩, ?_⟩
      · have hc : Continuous (fun m : Mat d => m.transpose) := continuous_id.matrix_transpose
        have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
          inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
        exact hc.comp_aestronglyMeasurable (ham.mono_measure hμ)
      · filter_upwards [ae_mono hμ hM] with x hx
        exact OpNormLe.transpose (le_max_right _ _) (hx.mono (le_max_left _ _))
      · filter_upwards [ae_mono hμ hell] with x hx v
        have h : vecDot v (matVecMul (symmPart (aT x)) v) = vecDot v (matVecMul (a x) v) := by
          rw [Truncation.vecDot_matVecMul_symmPart]
          have h1 : matVecMul (aT x) v = Matrix.vecMul v (a x) := Matrix.mulVec_transpose _ _
          rw [h1]
          change dotProduct v (Matrix.vecMul v (a x)) = dotProduct v (Matrix.mulVec (a x) v)
          rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
        rw [h]
        exact hx v
      · have h := ae_restrict_of_ae (s := eBall z (2 * ℓ) \ ballsSet Us) hnear
        filter_upwards [h, ae_restrict_mem
          ((HarnackCore.isOpen_eBall z h2).measurableSet.diff hUm)] with x hx hxm
        have h' := hx hxm.2
        have hc0 : 0 ≤ 2 * p.K.cEff := by
          have h0 := h' (basisVec ⟨0, by omega⟩)
          have hb : 0 < vecEuclideanNorm (basisVec (d := d) ⟨0, by omega⟩) := by
            refine (vecEuclideanNorm_nonneg _).lt_of_ne fun h => ?_
            have h1 := congrFun (vecEuclideanNorm_eq_zero_iff.mp h.symm) ⟨0, by omega⟩
            simp [basisVec_apply] at h1
          exact nonneg_of_mul_nonneg_left ((vecEuclideanNorm_nonneg _).trans h0) hb
        have ht := OpNormLe.transpose hc0 h'
        rwa [Matrix.transpose_sub, Matrix.transpose_one] at ht
    have hsrc : ∀ᵐ x ∂volume.restrict (eBall z (2 * ℓ)),
        |sourceSize aT (fun y => u y • F y) x| ≤ 2 * |N x| + |(0 : ℝ)| := by
      have hμ : volume.restrict (eBall z (2 * ℓ)) ≤ volume.restrict U :=
        Measure.restrict_mono_set volume hB2U
      filter_upwards [ae_mono hμ hF0, ae_mono hμ (ae_restrict_of_ae hnear')] with x h0 h1
      rw [abs_zero, add_zero, abs_of_nonneg (show 0 ≤ N x from vecEuclideanNorm_nonneg _),
        abs_of_nonneg (show 0 ≤ sourceSize aT (fun y => u y • F y) x from Real.sqrt_nonneg _)]
      by_cases hx : x ∈ ballsSet Us
      · have e : sourceSize aT (fun y => u y • F y) x = 0 := by
          unfold sourceSize
          simp only [h0 hx, smul_zero]
          simp [vecDot]
        rw [e]
        exact mul_nonneg zero_le_two (vecEuclideanNorm_nonneg _)
      · have hfloor (v : Vec d) : (1 / 2) * vecNormSq v ≤
            vecDot v (matVecMul (symmPart (aT x)) v) := by
          have hh := one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE
            (show IsMatrixPerturbationLE (1 / 4) (aT x) (1 : Mat d) from by
              have ht := OpNormLe.transpose (by norm_num : (0 : ℝ) ≤ 1 / 4) (h1 hx)
              rwa [Matrix.transpose_sub, Matrix.transpose_one] at ht) v
          rw [← Truncation.vecDot_matVecMul_symmPart] at hh
          exact (mul_le_mul_of_nonneg_right (by norm_num) (vecNormSq_nonneg _)).trans hh
        have h := PatchCore.patch_sourceSize_le (A := aT x) (by norm_num : (0 : ℝ) < 1 / 2)
          hfloor (u x • F x)
        refine h.trans (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _))
        have hs : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) :=
          Real.le_sqrt_of_sq_le (by norm_num)
        exact (inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) two_pos).mpr
          (by rw [inv_eq_one_div]; exact hs)
    have huF' : VecMemLp (2 * d : ℕ) (eBall z (2 * ℓ)) (fun x => u x • F x) := fun i =>
      (huF i).mono_measure (Measure.restrict_mono_set volume hB2U)
    let u2 : H1Function (eBall z (2 * ℓ)) :=
      (u.toW1pFunction.restrict (HarnackCore.isOpen_eBall z h2) hB2U).toH1Function
    have heq2 : ∀ ψ : H10Function (eBall z (2 * ℓ)), ∫ x in eBall z (2 * ℓ),
        vecDot (matVecMul (aT x) (u2.grad x) + u x • F x) (ψ.grad x) = 0 := by
      refine installProfile_flux_test (U := eBall z (2 * ℓ)) (W := U) hB2U
        (J := fun x => matVecMul (aT x) (u.grad x) + u x • F x)
        (fun i => (hJ i).mono_measure (Measure.restrict_mono_set volume hB2U)) fun φ => ?_
      let ψ := H10Function.ofContDiff hU φ.contDiff φ.hasCompactSupport φ.tsupport_subset
      exact heq ψ
    have hg := ((hgrad p hstd z ℓ hℓ aT (fun x => u x • F x) u2 heq2).2 n Us Vs hpair hnearT
      huF')
    have hg2 : vecAvgLpNorm (2 * d : ℕ) (eBall z ℓ) (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
        ENNReal.ofReal Λ * (avgLpNorm 2 (eBall z (2 * ℓ)) G +
          avgLpNorm (2 * d : ℕ) (eBall z (2 * ℓ)) (sourceSize aT (fun y => u y • F y))) := by
      have h := hg.2
      rw [hGeq]
      exact h
    have hsm : avgLpNorm (2 * d : ℕ) (eBall z (2 * ℓ)) (sourceSize aT (fun y => u y • F y)) ≤
        ENNReal.ofReal 2 * avgLpNorm (2 * d : ℕ) (eBall z (2 * ℓ)) N := by
      have hμ : volume.restrict (eBall z (2 * ℓ)) ≤ volume.restrict U :=
        Measure.restrict_mono_set volume hB2U
      have hsm : AEStronglyMeasurable (sourceSize aT (fun y => u y • F y))
          (volume.restrict (eBall z (2 * ℓ))) :=
        (GradientCore.sourceSize_memLp hnearT huF').aestronglyMeasurable
      have h := installProfile_avgLpNorm_le_add h2d1 zero_le_two hsm
        (hN.aestronglyMeasurable.mono_measure hμ) (h := fun _ => (0 : ℝ))
        aestronglyMeasurable_const hsrc
      have h0 : avgLpNorm (2 * d : ℕ) (eBall z (2 * ℓ)) (fun _ : Vec d => (0 : ℝ)) = 0 :=
        eLpNorm_zero
      rwa [h0, add_zero] at h
    have hℓg : ENNReal.ofReal ℓ * vecAvgLpNorm (2 * d : ℕ) (eBall z ℓ)
        (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
        ENNReal.ofReal (Λ * (C₁ * P + 4 * (A₁ * P))) := by
      refine (mul_le_mul_right (hg2.trans
        (mul_le_mul_right (add_le_add le_rfl hsm) _)) _).trans ?_
      rw [mul_left_comm, mul_add, mul_left_comm (ENNReal.ofReal ℓ) (ENNReal.ofReal 2),
        ENNReal.ofReal_mul hΛ0]
      refine mul_le_mul_right ?_ _
      refine (add_le_add hℓN4 (mul_le_mul_right hF2 _)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add hCP
        (mul_nonneg zero_le_two (mul_nonneg zero_le_two hC₁A))]
      congr 1
      ring
    have h := hJbound (ballsSet Vs) hVm hUV (eBall z ℓ) (hB1B2.trans hB2U) _ h2d1 le_rfl
    refine (mul_le_mul_right h _).trans ?_
    rw [mul_add, mul_left_comm]
    have hℓg' : ENNReal.ofReal ℓ * avgLpNorm (2 * d : ℕ) (eBall z ℓ)
        (fun x => vecEuclideanNorm (vecIndicator (ballsSet Vs)ᶜ u.grad x)) ≤
        ENNReal.ofReal (Λ * (C₁ * P + 4 * (A₁ * P))) := hℓg
    refine (add_le_add (mul_le_mul_right hℓg' _) hF1).trans ?_
    have hX : 0 ≤ Λ * (C₁ * P + 4 * (A₁ * P)) :=
      mul_nonneg hΛ0 (add_nonneg hCP (mul_nonneg (by norm_num) hC₁A))
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg zero_le_two hX)
      (mul_nonneg zero_le_two hC₁A)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : 2 * C₁ + 10 * A₁ ≤ max (2 * C₁ + 10 * A₁) 1 := le_max_left _ _
    have h1 : 2 * (A₁ * P) ≤ Λ * (2 * (A₁ * P)) :=
      le_mul_of_one_le_left (mul_nonneg zero_le_two hC₁A) hΛ1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle hΛ0) hP)
    linarith only [h1]

end IsotropicDrift.Construction

end
