/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
public import IsotropicDrift.Proofs.UpdateBounds.VLinBound
public import IsotropicDrift.Proofs.UpdateBounds.PatchScalarBound
public import IsotropicDrift.Proofs.UpdateBounds.VolumeNorm
public import IsotropicDrift.Proofs.UpdateBounds.DfArithmetic
public import IsotropicDrift.Proofs.UpdateBounds.ScaleArith
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.UpdateBounds.EnergyBound
import PDEFoundation.Sobolev.H1.Pairing

/-!
# `p.update`, Step 2: `‖w_{ν,D}‖_∞ ≤ 3 C_cap M` (Section 11)

The core of the argument at fixed parameters: `w = v + (weights ≤ 1)·d_F`, `|v| ≤ 2 C_cap M`
(`vLin_bound`), and by `l.patch`(a) and Hölder `‖d_F‖_∞ ≤ C_cap M`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `1_D F ∈ L²(B)` for `F ∈ L^{2d}(D)`. -/
private theorem memVectorL2On_vecIndicator_hole (hd : 3 ≤ d) {D : Hole d} {R : ℝ} (hDo : IsOpen D.carrier)
    (hRpos : 0 < R) {F : Vec d → Vec d} (hF : VecMemLp (2 * d : ℕ) D.carrier F) :
    MemVectorL2On (eBall D.rootCenter (1.8 * R)) (vecIndicator D.carrier F) := by
  classical
  let B := eBall D.rootCenter (1.8 * R)
  have hB : Bornology.IsBounded B :=
    (Foundations.HarnackCore.eBall_closure_compact D.rootCenter
      (by linarith only [hRpos] : 0 < 1.8 * R)).isBounded.subset subset_closure
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  intro i
  have hI : MemLp (D.carrier.indicator (fun x => F x i)) (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict hDo.measurableSet).mpr (hF i)
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  apply ((hI.mono_measure Measure.restrict_le_self).mono_exponent hq).ae_eq
  exact ae_of_all _ fun x => by
    change D.carrier.indicator (fun y => F y i) x = vecIndicator D.carrier F x i
    by_cases hx : x ∈ D.carrier
    · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
    · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]

/-- **The sup bound of the linear correction at fixed parameters** (Section 11): given the
consequence of `l.patch`(a) used there (the `L^∞` bound of `d_F`), the geometry of the
hierarchy, the cap bound `|v| ≤ 2 C_cap M` and `S|𝐠_ν| ≤ c₃ (1+n) M`, one has `|w_{ν,D}| ≤ 3 C_cap M`
when `((1.01)^{1/2} C_d ω_d^{1/(2d)} c₃ / C_cap)(1+n) r^{2δ₁} r_n ≤ s_{ν+1}`. -/
theorem linear_w_core (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d} {C : ℝ}
    (hC : 1 ≤ C) {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} {ν : ℕ} {D : Hole d} {M c3 : ℝ} (hM : 0 ≤ M) (hc3 : 0 ≤ c3)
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
        ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
            (fun x => (st.coeff ω x).transpose) (vecIndicator D.carrier F)
            (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
          ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume ≤
            ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier F)
    (hwsup : ∀ (tr : ℕ) (c : Vec d → Mat d) (F : Vec d → Vec d) (v : Vec d → ℝ)
      (Dv ξ : Vec d → Vec d) (out : PatchOut d),
      IsPatchOut p kit n st.labels tr D c F v Dv ξ out →
      ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius)) (fun x => (c x).transpose)
          (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
        ∀ (Av B : ℝ), 0 ≤ B → (∀ᵐ x ∂volume, |v x| ≤ Av) →
          (∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)), |dF x| ≤ B) →
          ∀ᵐ x ∂volume, |out.w x| ≤ Av + B)
    (hv : ∀ᵐ x ∂(volume : Measure (Vec d)),
      |vLin p dat n σ Pm st ω ν D x| ≤ 2 * (p.E.cCap * M))
    (hgb : ∀ᵐ x ∂(volume : Measure (Vec d)),
      substepScale p n (ν + 1) * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤
        c3 * (1 + (n : ℝ)) * M)
    (harith : (Real.sqrt 1.01 * p.E.cDepth * (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * c3 /
        p.E.cCap) * (1 + (n : ℝ)) * p.S.r n ^ (2 * p.K.delta1 p.α) * p.S.r n ≤
      substepScale p n (ν + 1)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), |(dat.lin ν D).w x| ≤ 3 * (p.E.cCap * M) := by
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
  obtain ⟨dF', DdF', hsol', hbound⟩ := hpatch D hDholes hPH _ _ _ _ hData _ hlin
  obtain ⟨dF, DdF, hsolW, hsup⟩ := hwsup 0 _ _ _ _ _ _ hlin
  have hcapnn : 0 ≤ p.E.cCap * M := mul_nonneg p.E.cCap_pos.le hM
  have hS : 0 < substepScale p n (ν + 1) := by
    unfold substepScale ScaleParameters.r
    positivity
  set R := D.rootRadius with hRdef
  set S := substepScale p n (ν + 1) with hSdef
  have hBo : IsOpen (eBall D.rootCenter (1.8 * R)) :=
    Foundations.HarnackCore.isOpen_eBall _ (by linarith only [hRpos])
  have hBb : Bornology.IsBounded (eBall D.rootCenter (1.8 * R)) :=
    (Foundations.HarnackCore.eBall_closure_compact D.rootCenter
      (by linarith only [hRpos] : 0 < 1.8 * R)).isBounded.subset subset_closure
  -- the two `d_F` agree
  obtain ⟨μ, Mc, hμ, hcoer⟩ := Foundations.PatchCore.patch_coeff_transpose_boundedCoercive hPH
  have hF2 := memVectorL2On_vecIndicator_hole hd hDo hRpos hData.1
  have huniq := Foundations.PatchCore.patch_dirichlet_unique hd hBo hBb hμ hcoer hF2 hsolW hsol'
  -- Hölder
  have hg : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ D.carrier →
      vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤ c3 * (1 + (n : ℝ)) * M / S := by
    filter_upwards [hgb] with x hx _
    rw [le_div_iff₀ hS]
    linarith only [hx]
  have hLp := vecLpNorm_le_of_sup hd0 hDo.measurableSet (by linarith only [hRpos] : 0 < 1.01 * R)
    hDsub hData.1 hg
  set Z := R ^ (1 / 2 : ℝ) * (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
    ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * R) ^ (1 / 2 : ℝ) *
      (c3 * (1 + (n : ℝ)) * M / S)) with hZ
  have hrn : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hZcap : Z ≤ p.E.cCap * M := by
    refine dF_arith hRpos hRle hS p.E.cCap_pos hM (zero_le_one.trans p.E.one_le_cDepth)
      (unitBallVolume_nonneg d |> fun h => Real.rpow_nonneg h _) hc3
      (Real.rpow_nonneg hrn.le _) (Nat.cast_nonneg n) harith
  have hE : eLpNorm dF' ⊤ volume ≤ ENNReal.ofReal Z := by
    have hs0 : 0 ≤ R ^ (1 / 2 : ℝ) := Real.rpow_nonneg hRpos.le _
    have hcDρ : 0 ≤ p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) :=
      mul_nonneg (zero_le_one.trans p.E.one_le_cDepth) (Real.rpow_nonneg hrn.le _)
    have hGnn : 0 ≤ c3 * (1 + (n : ℝ)) * M / S := by positivity
    have hωnn : 0 ≤ (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) :=
      Real.rpow_nonneg (unitBallVolume_nonneg d) _
    have h1 : ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF' ⊤ volume ≤
        ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          ENNReal.ofReal ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * R) ^ (1 / 2 : ℝ) *
            (c3 * (1 + (n : ℝ)) * M / S)) := by
      refine hbound.trans ?_
      gcongr
    have h2 : eLpNorm dF' ⊤ volume = ENNReal.ofReal (R ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF' ⊤ volume) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hs0, ← Real.rpow_add hRpos]
      norm_num
    rw [h2]
    calc ENNReal.ofReal (R ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF' ⊤ volume)
        ≤ ENNReal.ofReal (R ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          ENNReal.ofReal ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * R) ^ (1 / 2 : ℝ) *
            (c3 * (1 + (n : ℝ)) * M / S))) := by gcongr
      _ = ENNReal.ofReal Z := by
        rw [← ENNReal.ofReal_mul hcDρ, ← ENNReal.ofReal_mul hs0, hZ]
        congr 1
        ring

  have hdF' : ∀ᵐ x ∂(volume : Measure (Vec d)), |dF' x| ≤ p.E.cCap * M :=
    ae_abs_le_of_eLpNorm_top_le hcapnn (hE.trans (ENNReal.ofReal_le_ofReal hZcap))
  have hdF : ∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * R)), |dF x| ≤ p.E.cCap * M := by
    filter_upwards [huniq.1, ae_restrict_of_ae hdF'] with x hx hx'
    rw [hx]
    exact hx'
  have := hsup (2 * (p.E.cCap * M)) (p.E.cCap * M) hcapnn hv hdF
  filter_upwards [this] with x hx
  linarith only [hx]

end IsotropicDrift.Construction

end
