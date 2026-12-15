/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDec.LpBound
public import IsotropicDrift.Proofs.UpdateDec.ErrSum
public import IsotropicDrift.Proofs.UpdateDec.Convert

/-!
# `hdec`: the normalized `L^{2d}` bound for `S` (Section 11)

`dec_S_avg`: `T ‖S‖_{L̲^{2d}(W)} ≤ 9 Λ_n² r^{3δ₁} T ‖Δb_n‖_{L̲^{2d}(W^+)}`, with `Λ_n = C_d^{n+1}`, for the
cube `W` of side `T ≥ r_n` and its `2r_n`-neighbourhood `W^+`, from `‖ℰ_{g,D}‖_{L^{2d}} ≤
C_d Λ_n r^{2δ₁} ‖ρ_g Δb‖_{L^{2d}(D)}` (`l.patch`(b)), `|ρ_g| ≤ 2 r^{δ₁}` on `D`, the disjointness of the
holes of one generation, `r_D ≤ r_n/4` and `C_d ≥ 2` (to absorb the number `n` of generations).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {dat : UpdateData d} {n : ℕ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d}

theorem dec_S_avg (hd : 0 < d) (hG : UpdResGeom p n st)
    (hrad : ∀ D ∈ holes p st.labels, D.rootRadius ≤ p.S.r n / 4)
    (hcD : 2 ≤ p.E.cDepth) {T : ℝ} (hr : 0 < p.S.r n) (hrT : p.S.r n ≤ T)
    (hEsupp : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).E y = 0)
    (hE : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
      vecLpNorm (2 * d : ℕ) univ (dat.nl g D).E ≤
        ENNReal.ofReal (p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          vecLpNorm (2 * d : ℕ) D.carrier (fun x => dat.rhoSeq g x • deltaB p n ω x))
    (hvv : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
      vecLpNorm (2 * d : ℕ) D.carrier (fun x => dat.rhoSeq g x • deltaB p n ω x) ≠ ⊤)
    (hρ : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
      ∀ᵐ x ∂(volume.restrict D.carrier : Measure (Vec d)),
        vecEuclideanNorm (dat.rhoSeq g x • deltaB p n ω x) ≤
          2 * p.S.r n ^ p.K.delta1 p.α * vecEuclideanNorm (deltaB p n ω x))
    (hΔ : AEStronglyMeasurable (fun y => vecEuclideanNorm (deltaB p n ω y)) volume)
    (x : Vec d) :
    ENNReal.ofReal T * avgLpNorm (2 * d : ℕ) (cube x T) (decS p dat n Pm st ω) ≤
      ENNReal.ofReal (9 * (p.E.cDepth ^ (n + 1)) ^ 2 * p.S.r n ^ (3 * p.K.delta1 p.α)) *
        (ENNReal.ofReal T * avgLpNorm (2 * d : ℕ) (cube x (T + 4 * p.S.r n))
          (fun y => vecEuclideanNorm (deltaB p n ω y))) := by
  have hc0 : 0 < p.E.cDepth := by linarith only [hcD]
  have hK₁ : 0 ≤ p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _)
  have hK₂ : 0 ≤ 2 * p.S.r n ^ p.K.delta1 p.α :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _)
  have hlint : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
      ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D).E y)) ^ ((2 * d : ℕ) : ℝ) ≤
        ENNReal.ofReal ((p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          (2 * p.S.r n ^ p.K.delta1 p.α)) ^ ((2 * d : ℕ) : ℝ) *
          ∫⁻ y in D.carrier, ENNReal.ofReal (vecEuclideanNorm (deltaB p n ω y)) ^ ((2 * d : ℕ) : ℝ) :=
    fun g hg D hD => dec_lintegral_bound hd hK₁ hK₂ (hvv g hg D hD) hΔ (hE g hg D hD) (hρ g hg D hD)
  have hS := dec_S_eLpNorm (dat := dat) (Pm := Pm) (ω := ω) hd hG hrad
    (Kc := (p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α)) *
      (2 * p.S.r n ^ p.K.delta1 p.α))
    (fun g hg D hD => dec_E_aemeasurable (hvv g hg D hD) (hE g hg D hD)) hEsupp hlint x T hΔ.restrict
  have hconv := dec_avg_of_eLpNorm hd hr hrT x (decS p dat n Pm st ω)
    (fun y => vecEuclideanNorm (deltaB p n ω y)) hS
  refine hconv.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hpow : p.S.r n ^ (2 * p.K.delta1 p.α) * p.S.r n ^ p.K.delta1 p.α =
      p.S.r n ^ (3 * p.K.delta1 p.α) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have h := dec_const_ineq hcD n
  have hr3 : 0 ≤ p.S.r n ^ (3 * p.K.delta1 p.α) := Real.rpow_nonneg hr.le _
  calc 2 * ((n - 8 : ℕ) : ℝ) *
        (p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α) *
          (2 * p.S.r n ^ p.K.delta1 p.α)) * Real.sqrt 5
      = (2 * ((n - 8 : ℕ) : ℝ) * (p.E.cDepth * p.E.cDepth ^ (n + 1) * 2) * Real.sqrt 5) *
          (p.S.r n ^ (2 * p.K.delta1 p.α) * p.S.r n ^ p.K.delta1 p.α) := by ring
    _ = (2 * ((n - 8 : ℕ) : ℝ) * (p.E.cDepth * p.E.cDepth ^ (n + 1) * 2) * Real.sqrt 5) *
          p.S.r n ^ (3 * p.K.delta1 p.α) := by rw [hpow]
    _ ≤ 9 * (p.E.cDepth ^ (n + 1)) ^ 2 * p.S.r n ^ (3 * p.K.delta1 p.α) :=
        mul_le_mul_of_nonneg_right h hr3

end IsotropicDrift.Construction

end
