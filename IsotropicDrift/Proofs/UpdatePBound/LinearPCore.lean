/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.LinearW
public import IsotropicDrift.Proofs.UpdatePBound.BallNorm
import IsotropicDrift.Proofs.UpdateBounds.VolumeNorm
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# `p.update`, Step 2: the bound of `P_{ν,D}` at fixed parameters (Section 11)

From `l.patch`(a)'s last bound (`hpatch`), the bound `S|𝐠_ν| ≤ c₃ (1+n) M` and the bound of the shell
datum off `𝒲_1` (`hsh`): on `B_{1.65 R}(x_D) ∖ (D ∩ 𝒲_2)`,
`|P_{ν,D}| ≤ 2^{C(n+10)²} R^{1/2} (r^{2δ₁} ‖𝐠_ν‖_{L^{2d}(D)} + ‖1_{ℝ^d∖𝒲_1}(a_nᵗ∇v + ξ)‖_{L^{2d}(D)})`
with the two norms bounded explicitly.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem linear_P_core (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d} {C : ℝ}
    (hC : 1 ≤ C) {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} {ν : ℕ} {D : Hole d} {M c3 A kC : ℝ} (hM : 0 ≤ M) (hc3 : 0 ≤ c3)
    (hA : 0 ≤ A)
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hrep : st.fields.IsRepresentative) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d)
    (hD : D ∈ selectedHoles p n Pm st ω) (hG : UpdResGeom p n st)
    (hpatch : ∀ D ∈ holes p st.labels,
      PatchHyp p C n st.labels 0 D ω.a st.fields.rho st.fields.drho st.fields.h st.fields.dh →
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
        PatchData D (st.coeff ω) F v Dv ξ →
        ∀ out : PatchOut d, IsPatchOut p kit n st.labels 0 D (st.coeff ω) F v Dv ξ out →
        ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
            (D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2)) →
          ENNReal.ofReal (matNorm (out.P x)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * D.rootRadius ^ (1 / 2 : ℝ)) *
              (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) * vecLpNorm (2 * d : ℕ) D.carrier F +
                vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
                  (ballsSet (dilatedBalls p n st.labels 1))ᶜ
                  (fun y => matTVec (st.coeff ω y) (Dv y) + ξ y))))
    (hpatchZ : ∀ D ∈ holes p st.labels,
      PatchHyp p C n st.labels 0 D ω.a st.fields.rho st.fields.drho st.fields.h st.fields.dh →
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
        PatchData D (st.coeff ω) F v Dv ξ →
        ∀ out : PatchOut d, IsPatchOut p kit n st.labels 0 D (st.coeff ω) F v Dv ξ out →
        ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → out.P x = 0)
    (hgb : ∀ᵐ x ∂(volume : Measure (Vec d)),
      substepScale p n (ν + 1) * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤
        c3 * (1 + (n : ℝ)) * M)
    (hsh : vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator (ballsSet (dilatedBalls p n st.labels 1))ᶜ
          (fun y => matTVec (st.coeff ω y) (dvLin p dat n σ Pm st ω ν D y) +
            xiLin p kit dat n σ Pm st ω ν D y)) ≤
        ENNReal.ofReal (A * (1 + (n : ℝ)) * (2 : ℝ) ^ (kC * ((n : ℝ) + 10) ^ 2) *
          (ballVolConst d ^ (1 / (2 * (d : ℝ))) * (4 * substepScale p n (ν + 1)) ^ (1 / 2 : ℝ) *
            (M / substepScale p n (ν + 1))))) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2) →
      matNorm ((dat.lin ν D).P x) ≤
        (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * D.rootRadius ^ (1 / 2 : ℝ) *
          (p.S.r n ^ (2 * p.K.delta1 p.α) *
              ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * D.rootRadius) ^ (1 / 2 : ℝ) *
                (c3 * (1 + (n : ℝ)) * M / substepScale p n (ν + 1))) +
            A * (1 + (n : ℝ)) * (2 : ℝ) ^ (kC * ((n : ℝ) + 10) ^ 2) *
              (ballVolConst d ^ (1 / (2 * (d : ℝ))) * (4 * substepScale p n (ν + 1)) ^ (1 / 2 : ℝ) *
                (M / substepScale p n (ν + 1)))) := by
  classical
  have hd0 : 0 < d := by omega
  have hDholes : D ∈ holes p st.labels := hD.1
  obtain ⟨hDo, hDc, hRpos, hRle, hDsub, -⟩ := hG.hole D hDholes
  have hlin := (hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD
  have hPH := patchHyp_of_state hd hC hω hΛ1 hΛ hrep hρ hskew hH3 hDo hRpos
    (fun x hx => (hD.2.2.2 x hx).1)
  have hData : PatchData D (st.coeff ω) (gNu p kit dat n σ Pm st ω ν)
      (vLin p dat n σ Pm st ω ν D) (dvLin p dat n σ Pm st ω ν D)
      (xiLin p kit dat n σ Pm st ω ν D) := hlin.1
  have hP := hpatch D hDholes hPH _ _ _ _ hData _ hlin
  have hPz := hpatchZ D hDholes hPH _ _ _ _ hData _ hlin
  obtain ⟨hS1, hSr, -⟩ := hG.scale ν
  set S := substepScale p n (ν + 1) with hSdef
  have hSpos : 0 < S := by linarith only [hS1]
  set R := D.rootRadius with hRdef
  have hg : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ D.carrier →
      vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤ c3 * (1 + (n : ℝ)) * M / S := by
    filter_upwards [hgb] with x hx _
    rw [le_div_iff₀ hSpos]
    linarith only [hx]
  have hLp := vecLpNorm_le_of_sup hd0 hDo.measurableSet (by linarith only [hRpos] : 0 < 1.01 * R)
    hDsub hData.1 hg
  have hrn : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hnn : 0 ≤ (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * R ^ (1 / 2 : ℝ) *
      (p.S.r n ^ (2 * p.K.delta1 p.α) *
        ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * R) ^ (1 / 2 : ℝ) *
          (c3 * (1 + (n : ℝ)) * M / S)) +
      A * (1 + (n : ℝ)) * (2 : ℝ) ^ (kC * ((n : ℝ) + 10) ^ 2) *
        (ballVolConst d ^ (1 / (2 * (d : ℝ))) * (4 * S) ^ (1 / 2 : ℝ) * (M / S))) := by
    have := ballVolConst_nonneg d
    have := unitBallVolume_nonneg d
    positivity
  filter_upwards [hP, hPz] with x hx hz hxn
  by_cases hb : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
  swap
  · rw [hz hb]
    have h0 : matNorm (0 : Mat d) = 0 := by simp [matNorm]
    rw [h0]
    exact hnn
  have h1 := hx ⟨hb, hxn⟩
  have h2 : ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) * vecLpNorm (2 * d : ℕ) D.carrier
        (gNu p kit dat n σ Pm st ω ν) +
      vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator (ballsSet (dilatedBalls p n st.labels 1))ᶜ
          (fun y => matTVec (st.coeff ω y) (dvLin p dat n σ Pm st ω ν D y) +
            xiLin p kit dat n σ Pm st ω ν D y)) ≤
      ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α) *
        ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * R) ^ (1 / 2 : ℝ) *
          (c3 * (1 + (n : ℝ)) * M / S)) +
      A * (1 + (n : ℝ)) * (2 : ℝ) ^ (kC * ((n : ℝ) + 10) ^ 2) *
        (ballVolConst d ^ (1 / (2 * (d : ℝ))) * (4 * S) ^ (1 / 2 : ℝ) * (M / S))) := by
    have hxr : 0 ≤ p.S.r n ^ (2 * p.K.delta1 p.α) := Real.rpow_nonneg hrn.le _
    have hu0 : 0 ≤ (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * R) ^ (1 / 2 : ℝ) *
        (c3 * (1 + (n : ℝ)) * M / S) := by
      have := unitBallVolume_nonneg d
      positivity
    rw [ENNReal.ofReal_add (mul_nonneg hxr hu0) (by
        have := ballVolConst_nonneg d
        positivity), ENNReal.ofReal_mul hxr]
    exact add_le_add (mul_le_mul_right hLp _) hsh
  have h3 := h1.trans (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_mul (by positivity)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp h3

end IsotropicDrift.Construction

end
