/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateNewResidual.Defs
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateWeights.CurrentField
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Proofs.KitMonotone.Order
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Proofs.PatchAFinal.Statement
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateCleanCell.Hypotheses
import IsotropicDrift.Proofs.UpdateLifts.GNuLocal
import IsotropicDrift.Proofs.UpdateNewResidual.Absorb
import IsotropicDrift.Proofs.UpdateNewResidual.GBound
import IsotropicDrift.Proofs.UpdateNewResidual.HoleGen
import IsotropicDrift.Proofs.UpdateNewResidual.Outgoing
import IsotropicDrift.Proofs.UpdateNewResidual.OutgoingArith
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateTrialCap.Incoming
import IsotropicDrift.Proofs.UpdateTrialCap.Scales

/-!
# The outgoing bound `S ‖f_{ν+1}‖_{L̲^{2d}(Q_S(y))} ≤ d_{ν+1}` (Section 11)

Under `(H-inc)`, `(H-ov)`, `(H-cmp)`, `(H-sub)` (the printed claims `e.upd.incoming`,
`e.upd.overlap`, `e.upd.compare`, `e.substep.tests`; `(H-ov)` with an arbitrary constant `Cov`),
for `Q_S(y) ⊆ Q_{R_ν}`, `S = s_{ν+1}`, one has `S ‖f_{ν+1}‖_{L̲^{2d}(Q_S(y))} ≤ d_{ν+1}` at a large
base scale. The proof is `newres_g_bound_caps` (target (2)), `l.patch`(a) (`patch_a`) for the errors
of the selected holes, the disjointness of the patch balls within a generation (`newres_hole_gen`),
the absorption `3 C (1 + Cov) (1+n)² C_d^{n+2} ≤ r_n^{1.01 δ₁}` (`newres_exp_absorb`) and
`newres_outgoing_core`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **Target (3): the outgoing bound** (Section 11). -/
theorem newres_outgoing (hd : 3 ≤ d) :
    ∃ κ₀ : KitConstants d, ∀ κ : KitConstants d, κ₀.NumLE κ → ∀ Cov : ℝ, 0 ≤ Cov →
      EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      EventuallyScales (K := K) (α := α) fun Sc η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, Sc, η, Lam⟩ kit →
      ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, Sc, η, Lam⟩
      let S := substepScale p n (ν + 1)
      IsAdmissibleHierarchy Sc n st.labels → InRealizationSpace Lam ω →
      |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm → st.fields.IsRepresentative →
      (∀ x, 0 < st.fields.rho x) → (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω → ν < nSub d →
      -- (H-inc): `e.upd.incoming` at `ν` (Section 11)
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) (workSideBefore p n ν) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      -- (H-ov): `e.upd.overlap` (Section 11)
      (∀ z₀ z'' : Fin d → ℤ,
        latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S →
        eLpNorm (fun x => trialPhi p dat n σ Pm st ω ν z'' x - trialPhi p dat n σ Pm st ω ν z₀ x) ⊤
            (volume.restrict (eBall (latticePoint z₀) (1.8 * S))) +
          ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.5 * S))
            (vecIndicator (Vext p st.labels) fun x =>
              trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x) ≤
          ENNReal.ofReal (Cov * ovBound p n ν)) →
      -- (H-cmp): `e.upd.compare` (Section 11) for the test pairs `(0, S Φ_S(x - ·) e_i)`
      (∀ (z₀' : Fin d → ℤ), latticePoint z₀' ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        ∀ (x : Vec d) (i' : Fin d), vecEuclideanNorm (x - latticePoint z₀') ≤ S / 2 →
        ∀ (w : Vec d → ℝ) (Dw : Vec d → Vec d) (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d)
          (Y a : (Fin d → ℤ) → Vec d),
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (fun _ => 1)
          (currentTest kit.mollifier S i' x) (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw →
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (trialCoeff σ Pm st ω)
          (fun y => matVecMul (trialCoeff σ Pm st ω y)
            (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y))
          (fun _ => 0) (fun _ => 0) (fun _ => 0) Ψ DΨ →
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        (∀ k, (inSelector p n ν (latticePoint z₀') (cellCenter p n z k) →
            a k = ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
              (currentTest kit.mollifier S i' x y + Dw y)) ∧
          (¬ inSelector p n ν (latticePoint z₀') (cellCenter p n z k) → a k = 0)) →
        |(∫ y in eBall (latticePoint z₀') (6 * S), vecDot (dat.f ν y)
              (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y + DΨ y)) -
            ∑ᶠ k, vecDot (a k) (Y k)| ≤
          p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν) →
      -- (H-sub): the substep test `e.substep.tests` at `z`
      substepTest p kit n ν Pm st ω (dat.f ν) z →
      ∀ y : Vec d, cube y S ⊆ cube (latticePoint z) (workSide p n ν) →
        ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (cube y S) (dat.f (ν + 1)) ≤
          ENNReal.ofReal (substepD p n (ν + 1)) := by
  classical
  obtain ⟨κ₀, hg⟩ := newres_g_bound_caps hd
  obtain ⟨Cb, hCb, hwbF⟩ := etaPart_weight_bounds hd
  refine ⟨κ₀, fun κ hκ Cov hCov => ?_⟩
  obtain ⟨C₂, Cg, hC₂, hCg, hgF⟩ := hg κ hκ
  obtain ⟨C₁, hC₁, hP⟩ := patch_a hd κ
  have hF := ForHierarchyScales.and hgF (ForHierarchyScales.and (newres_hole_gen hd)
    (ForHierarchyScales.and (updRes_geometry hd) (ForHierarchyScales.and (Foundations.PatchCore.patch_standing hd κ)
    (ForHierarchyScales.and hwbF (gNu_memLp_compact hd)))))
  unfold ForHierarchyScales at hF
  unfold EventuallyDim EventuallyScales at hP hF ⊢
  filter_upwards [hP, hF] with γA hP hF
  filter_upwards [hP, hF] with cEff hP hF
  filter_upwards [hP, hF] with rSep hP hF
  filter_upwards [hP, hF] with cShell hP hF
  filter_upwards [hP, hF] with cB hP hF
  filter_upwards [hP, hF, eventually_ge_atTop (18 * C₂)] with cCap hP hF hCap
  filter_upwards [hP, hF] with cDep hP hF
  filter_upwards [hP, hF] with c0 hP hF
  intro K h₁ h₂' h₃' h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize hP K h₁ h₂' h₃' h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize hF K h₁ h₂' h₃' h₄ h₅ E h₆ h₇ h₈ α hα hαd
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  obtain ⟨hδ0, -⟩ := UpdateCleanCell.delta1_pos_le hd hτ
  have hcD : 1 ≤ E.cDepth := E.one_le_cDepth
  obtain ⟨M, hM⟩ := newres_exp_absorb K hα (3 * Cg * (1 + Cov)) E.cDepth (1.01 * K.delta1 α)
    (by positivity) hcD (by positivity)
  filter_upwards [hP, hF, eventually_ge_atTop M] with m hP hF hm
  filter_upwards [hP, hF, Ioo_mem_nhdsGT K.c0_pos] with η hP hF hη
  intro Sc hSc Lam hLam hLamη kit hkit
  have hPS := hP Sc hSc Lam hLam hLamη kit hkit
  obtain ⟨hgS, hgenS, hgeomS, hstandS, hwbS, hgloc⟩ := hF Sc hSc
  intro dat n σ Pm st ω ν z
  dsimp only
  intro hH hω hσ hPm hrep hρ hskew hH3 hdat hν hinc hov hcmp hsub y hy
  have hΛ : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [hη.2.le])
  have hMoll : kit.mollifier = κ.mollifier := hkit.2.2.2.2.2.2.2.1
  have hKit : LiftSpec κ ⟨K, E, α, Sc, η, Lam⟩ kit.lift := hkit.1
  have hstand : κ.Standing ⟨K, E, α, Sc, η, Lam⟩ := hstandS E η Lam
  have hCapE : 18 * C₂ ≤ E.cCap := by rw [h₇]; exact hCap
  obtain ⟨hcapAll, hgb⟩ := hgS E η Lam hCapE kit dat n σ Pm st ω ν z Cov hMoll hKit hstand hH hω hLam
    hΛ hσ hPm hrep hρ hskew hH3 hdat hν hCov hinc hov hcmp hsub
  have hG := hgeomS E η Lam n st hH
  obtain ⟨gen, hgle, hgdis⟩ := hgenS E η Lam n st hH
  have hΦ : MollifierSpec kit.mollifier := hMoll ▸ κ.mollifier_spec
  obtain ⟨hS1, hrS, hcapR⟩ := hG.scale ν
  have hη1 : ∀ x, ∑ᶠ z' : Fin d → ℤ, etaPart st (substepScale ⟨K, E, α, Sc, η, Lam⟩ n (ν + 1)) z' x =
      1 := fun x => ((hwbS n st _ hH hrS hcapR) x).2
  have hdeta := hdat.2.2.2.1 ν hν
  have hgl := hgloc E η Lam kit dat n σ Pm st ω ν hΦ hH hLam hω hσ hPm hrep hρ hskew hdeta
    (fun z' => ((hdat.2.2.2.2.1 ν hν).1 z').1) (hdat.2.2.2.2.1 ν hν).2.1
    (hdat.2.2.2.2.1 ν hν).2.2.1
  -- the errors of the selected holes
  set p : ConstructionParams d := ⟨K, E, α, Sc, η, Lam⟩ with hp
  set Cp : ℝ := E.cDepth ^ (n + 1) * (E.cDepth * Sc.r n ^ (2 * K.delta1 α)) with hCpdef
  have hrn : 0 < Sc.r n := by unfold ScaleParameters.r; positivity
  have hCp : 0 ≤ Cp := by positivity
  have hEb : ∀ D ∈ selectedHoles p n Pm st ω,
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ eBall D.rootCenter (1.65 * D.rootRadius) →
        (dat.lin ν D).E x = 0) ∧
      vecLpNorm (2 * d : ℕ) Set.univ (dat.lin ν D).E ≤
        ENNReal.ofReal Cp * vecLpNorm (2 * d : ℕ) D.carrier (gNu p kit dat n σ Pm st ω ν) := by
    intro D hD
    have hDholes := hD.1
    obtain ⟨hDo, hDc, hRpos, hRle, hDsub, -⟩ := hG.hole D hDholes
    have hlin := (hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD
    have hPH := patchHyp_of_state hd hC₁ hω hLam hΛ hrep hρ hskew hH3 hDo hRpos
      (fun x hx => (hD.2.2.2 x hx).1)
    have hData := hlin.1
    obtain ⟨-, hrest⟩ := hPS n st.labels hH D 0 hDholes (Or.inl rfl) ω.a st.fields.rho
      st.fields.drho st.fields.h st.fields.dh hPH
    obtain ⟨-, hmain⟩ := hrest _ _ _ _ hData
    obtain ⟨-, dF, DdF, Dw, P₀, DP, -, -, -, -, -, -, -, -, -, -, -, -, -, hEs, hbound, -⟩ :=
      hmain _ hlin
    refine ⟨?_, ?_⟩
    · filter_upwards [hEs] with x hx hxn
      exact hx.resolve_left (fun h => hxn h.1)
    · have h3 := le_add_self.trans hbound
      set X := (dat.lin ν D).E with hX
      have hc0 : 0 < E.cDepth ^ (n + 1) := pow_pos (by linarith only [hcD]) _
      have hinv : ENNReal.ofReal ((E.cDepth ^ (n + 1))⁻¹) = (ENNReal.ofReal (E.cDepth ^ (n + 1)))⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc0
      rw [hinv] at h3
      have h4 := mul_le_mul' (le_refl (ENNReal.ofReal (E.cDepth ^ (n + 1)))) h3
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc0).ne'
        ENNReal.ofReal_ne_top, one_mul] at h4
      refine h4.trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc0.le]
  have hG0 : 0 ≤ Cg * (1 + (n : ℝ)) * (1 + Cov) * ovBound p n ν := by
    have : 0 ≤ ovBound p n ν := by
      unfold ovBound
      have h2 := Real.rpow_pos_of_pos hrn (0.99 * K.delta1 α)
      have hl0 : 0 < substepRatio p n ν := by
        unfold substepRatio substepScale ScaleParameters.r
        positivity
      have h3 := Real.rpow_pos_of_pos hl0 (-(1 / 2 : ℝ))
      have h4 := trialCap_substepD_pos p n ν
      positivity
    positivity
  have hcore := newres_outgoing_core hd (p := p) (kit := kit) (dat := dat) (n := n) (σ := σ)
    (Pm := Pm) (st := st) (ω := ω) (ν := ν) (z := z) (S := substepScale p n (ν + 1))
    (G := Cg * (1 + (n : ℝ)) * (1 + Cov) * ovBound p n ν) (Cp := Cp) rfl hν hdat hG gen hgle
    hgdis hη1 hcapAll hgl hCp hEb hG0 hgb hy
  refine hcore.trans (ENNReal.ofReal_le_ofReal ?_)
  have hr1 : 1 ≤ Sc.r n := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have hY : 1 ≤ Sc.r n ^ (2 * K.delta1 α) := Real.one_le_rpow hr1 (by positivity)
  have hP1 : 1 ≤ E.cDepth ^ (n + 2) := one_le_pow₀ hcD
  have hZ := hM Sc (hSc ▸ hm) n
  have hX0 : 0 ≤ Sc.r n ^ (0.99 * K.delta1 α) := Real.rpow_nonneg hrn.le _
  have hl0 : 0 < substepRatio p n ν := by
    unfold substepRatio substepScale ScaleParameters.r
    positivity
  have hW0 : 0 ≤ substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν :=
    mul_nonneg (Real.rpow_nonneg hl0.le _) (trialCap_substepD_pos p n ν).le
  have harith := newres_outgoing_arith (Cg := Cg) (Cov := Cov) (P := E.cDepth ^ (n + 2))
    (Y := Sc.r n ^ (2 * K.delta1 α)) (Z := Sc.r n ^ (1.01 * K.delta1 α))
    (X := Sc.r n ^ (0.99 * K.delta1 α))
    (W := substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν) n hCg hCov hP1 hY hX0 hW0 hZ
  have hXYZ : Sc.r n ^ (0.99 * K.delta1 α) * Sc.r n ^ (2 * K.delta1 α) *
      Sc.r n ^ (1.01 * K.delta1 α) = Sc.r n ^ (4 * K.delta1 α) := by
    rw [← Real.rpow_add hrn, ← Real.rpow_add hrn]
    congr 1
    ring
  have e2 : substepD p n (ν + 1) = (Sc.r n ^ (0.99 * K.delta1 α) * Sc.r n ^ (2 * K.delta1 α) *
      Sc.r n ^ (1.01 * K.delta1 α)) * (substepRatio p n ν ^ (-(1 / 2 : ℝ)) *
        substepD p n ν) := by
    show Sc.r n ^ (4 * K.delta1 α) * substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν = _
    rw [hXYZ]
    ring
  have e1 : ovBound p n ν = Sc.r n ^ (0.99 * K.delta1 α) *
      (substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν) := by
    unfold ovBound
    ring
  have e3 : Cp = E.cDepth ^ (n + 2) * Sc.r n ^ (2 * K.delta1 α) := by
    rw [hCpdef, pow_succ _ (n + 1)]
    ring
  rw [e2, e1, e3]
  calc _ ≤ _ := harith
    _ = _ := by ring

end IsotropicDrift.Construction

end
