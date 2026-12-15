/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.VolumeConv
public import IsotropicDrift.Construction.UpdateObjects

/-!
# The pass test, in the form used by `l.patch`(b) (Section 11)

At a passing hole, `‖ρ_n Δb_n‖_{L̲^{2d}(D)}` is small in the volume-normalized norm. For a datum `v` with
`|v| ≤ 2 ρ_n |Δb_n|` on `D` (as `v = ρ_g Δb_n` with `ρ_g ≤ 2ρ_n`, `Q1`), `pass_size` bounds
`r^{2δ₁} R^{1/2} ‖v‖_{L^{2d}(D)}` by `ω_d^{1/(2d)} r^{-1.9τ} ε_n` (the unnormalized norm of
`l.patch`(b)).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem sqrt18_le : (1.8 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
  calc (1.8 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num

/-- **`‖v‖_{L^{2d}(D)} < ∞` and `r^{2δ₁} R^{1/2} ‖v‖_{L^{2d}(D)} ≤ ω_d^{1/(2d)} r^{-1.9τ} ε_n`** at a passing hole
(Section 11), for a datum `v` with `|v| ≤ 2 ρ_n |Δb_n|` on `D`. -/
theorem pass_size (hd : 0 < d) {p : ConstructionParams d} {n : ℕ} {st : State d}
    {ω : Realization d} {D : Hole d} (hR : 0 < D.rootRadius)
    (hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius))
    (hpass : ENNReal.ofReal (2 * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius) *
        vecAvgLpNorm (2 * d : ℕ) D.carrier (fun x => st.fields.rho x • deltaB p n ω x) ≤
      ENNReal.ofReal (9 / 10 ^ 6 * p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n))
    {vv : PDE.Vec d → PDE.Vec d} (hvm : VecMemLp (2 * d : ℕ) D.carrier vv)
    (hvv : ∀ᵐ x ∂(volume.restrict D.carrier : Measure (PDE.Vec d)),
      PDE.vecEuclideanNorm (vv x) ≤
        2 * PDE.vecEuclideanNorm (st.fields.rho x • deltaB p n ω x)) :
    vecLpNorm (2 * d : ℕ) D.carrier vv ≠ ⊤ ∧
    p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal ≤
      ((volume (eBall (0 : PDE.Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ))) *
        p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n := by
  set r := p.S.r n with hr
  have hr0 : 0 < r := by rw [hr]; unfold ScaleParameters.r; positivity
  have hε : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps; positivity
  set A := vecAvgLpNorm (2 * d : ℕ) D.carrier (fun x => st.fields.rho x • deltaB p n ω x) with hA
  set Kd := ((volume (eBall (0 : PDE.Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ))) with hKd
  have hKd0 : 0 ≤ Kd := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have ha0 : 0 < 2 * r ^ (2 * p.K.delta1 p.α) * D.rootRadius := by positivity
  have hAfin : A ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by simpa using ha0)] at hpass
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hpass)
  have hpass' : 2 * r ^ (2 * p.K.delta1 p.α) * D.rootRadius * A.toReal ≤
      9 / 10 ^ 6 * r ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpass
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0.le,
      ENNReal.toReal_ofReal (by positivity)] at h
  -- the norm of `vv`
  have h1 : vecLpNorm (2 * d : ℕ) D.carrier vv ≤
      2 * vecLpNorm (2 * d : ℕ) D.carrier (fun x => st.fields.rho x • deltaB p n ω x) := by
    unfold vecLpNorm
    have : eLpNorm (fun x => 2 * PDE.vecEuclideanNorm (st.fields.rho x • deltaB p n ω x))
        (2 * d : ℕ) (volume.restrict D.carrier) =
        2 * eLpNorm (fun x => PDE.vecEuclideanNorm (st.fields.rho x • deltaB p n ω x))
          (2 * d : ℕ) (volume.restrict D.carrier) := by
      have h := eLpNorm_const_smul (μ := volume.restrict D.carrier) (p := ((2 * d : ℕ) : ℝ≥0∞))
        (2 : ℝ) (fun x => PDE.vecEuclideanNorm (st.fields.rho x • deltaB p n ω x))
      have h2 : (‖(2 : ℝ)‖ₑ) = 2 := by
        rw [Real.enorm_eq_ofReal (by norm_num)]; simp
      rw [h2] at h
      exact h
    rw [← this]
    refine eLpNorm_mono_ae_real (p := ((2 * d : ℕ) : ℝ≥0∞)) (μ := volume.restrict D.carrier)
      (f := fun x => PDE.vecEuclideanNorm (vv x))
      (g := fun x => 2 * PDE.vecEuclideanNorm (st.fields.rho x • deltaB p n ω x))
      (aesm_vecEuclideanNorm_of_memLp hvm) ?_
    filter_upwards [hvv] with x hx
    rw [Real.norm_of_nonneg (PDE.vecEuclideanNorm_nonneg _)]
    exact hx
  have h2 : vecLpNorm (2 * d : ℕ) D.carrier (fun x => st.fields.rho x • deltaB p n ω x) ≤
      ENNReal.ofReal (Kd * (1.8 * D.rootRadius) ^ (1 / 2 : ℝ)) * A :=
    vecLpNorm_le_avg hd (mul_pos (by norm_num : (0 : ℝ) < 1.8) hR) hDB
      (fun x => st.fields.rho x • deltaB p n ω x)
  have h3 : vecLpNorm (2 * d : ℕ) D.carrier vv ≤
      2 * (ENNReal.ofReal (Kd * (1.8 * D.rootRadius) ^ (1 / 2 : ℝ)) * A) :=
    h1.trans (by gcongr)
  have hfin : 2 * (ENNReal.ofReal (Kd * (1.8 * D.rootRadius) ^ (1 / 2 : ℝ)) * A) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin)
  refine ⟨ne_top_of_le_ne_top hfin h3, ?_⟩
  have h4 := ENNReal.toReal_mono hfin h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h4
  have h5 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h5] at h4
  have hAn : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hs : (1.8 * D.rootRadius) ^ (1 / 2 : ℝ) ≤ 2 * D.rootRadius ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hR.le]
    exact mul_le_mul_of_nonneg_right sqrt18_le (Real.rpow_nonneg hR.le _)
  have hRR : D.rootRadius ^ (1 / 2 : ℝ) * D.rootRadius ^ (1 / 2 : ℝ) = D.rootRadius := by
    rw [← Real.rpow_add hR]; norm_num
  have hRp : 0 < D.rootRadius ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR _
  have hrp : 0 < r ^ (2 * p.K.delta1 p.α) := Real.rpow_pos_of_pos hr0 _
  calc r ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal
      ≤ r ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (2 * (Kd * (1.8 * D.rootRadius) ^ (1 / 2 : ℝ) * A.toReal)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ r ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (2 * (Kd * (2 * D.rootRadius ^ (1 / 2 : ℝ)) * A.toReal)) := by
        gcongr
    _ = 2 * Kd * (2 * r ^ (2 * p.K.delta1 p.α) * D.rootRadius * A.toReal) := by
        linear_combination (4 * Kd * r ^ (2 * p.K.delta1 p.α) * A.toReal) * hRR
    _ ≤ 2 * Kd * (9 / 10 ^ 6 * r ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n) := by
        gcongr
    _ ≤ Kd * r ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n := by
        have hpos : 0 ≤ Kd * r ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n := by positivity
        nlinarith only [hpos]

end IsotropicDrift.Construction

end
