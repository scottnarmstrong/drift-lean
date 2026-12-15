/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Proofs.UpdateCompareA.Terms
import IsotropicDrift.Proofs.UpdateCompareA.Sums
import IsotropicDrift.Proofs.UpdateCompareA.Inputs
import IsotropicDrift.Proofs.UpdateCompareA.Cells
import IsotropicDrift.Proofs.UpdateCompareA.Core
import IsotropicDrift.Proofs.UpdateStage2b.Theorem
import IsotropicDrift.Proofs.UpdateStage2b.Geometry
import IsotropicDrift.Proofs.UpdateStage2b.Obstacle
import IsotropicDrift.Proofs.UpdateStage3.AnnMean
import IsotropicDrift.Proofs.UpdateCells.Scales
import IsotropicDrift.Proofs.UpdateBoundsA.Arith
import IsotropicDrift.Proofs.UpdateCleanCell.Hypotheses
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.ConstitutiveCore.SamplingCutoff
import IsotropicDrift.Foundations.ConstitutiveCore.Thresholds
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.Absorption

/-!
# `e.upd.compare` (Section 11) on the objects of `d.update`

`e_upd_compare_of_inputs`: for a test pair `(a, 𝐕)` on `U = B_{6S}(z_c)`, the solution `Ψ` of
`-∇·a_n^Z(Ṽ + ∇Ψ) = a` and the cell masses `Y_W` of the residual `f_ν`,

`|∫_U f_ν·(Ṽ + ∇Ψ) - Σ_{W∈𝒮_{z_c}} p_W·Y_W| ≤ r^{-0.18τ} l d_ν`,

under the standing prefix `ForParamsK`.  The comparison competitor `Ψ⁰`
(`UpdateCompetitor.competitorPsi`) and its correction `Ψ_#` are those of
`UpdateStage2b.s2b_e_upd_local`; the energy comparison is `UpdateStage3.stage3_compare_final`.

Besides the stage facts of `d.update` and the volume of the strip (the conclusion of
`cmp_strip_volume`; discharged for a run in `Run.lean`), the hypotheses are:

* (i) the facts about the *clean* cells `W` of `𝒮'` for functions `u_W` (`H¹(2W)`,
  `∇·a_n^Z∇u_W = 0`, `e.upd.energy` with the constant `C_E`, both parts of `e.upd.H`);
* (ii) the covering bound `‖f_ν‖_{L²(U)} S^{1-d/2} ≤ C_inc l d_ν` (from `e.upd.incoming`);
* (iii) the identification of the cell masses `Y_W` with `∫ π_W ∇u_{W,j}·f_ν` and the linearity
  `∇u_W = Σ_j (p_W)_j ∇u_{W,j}` on the clean cells.

The cells with `2W ⊆ 𝒫_n^-` need no hypothesis: there `u_W = p_W·y` and `Y_W = 0`.  The
constants `C_F` (of the test pair), `C_E`, `C_v`, `C_inc` are functions of the kit constants `κ`
only, chosen before every other parameter.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

/-- **`e.upd.compare`** (Section 11), see the module docstring. -/
theorem e_upd_compare_of_inputs (hd : 3 ≤ d) (CF CE Cv Cinc : KitConstants d → ℝ) :
    ForParamsK fun κ _ p kit =>
      ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      -- the stage
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm → IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ z zc : Fin d → ℤ,
      let H := p.rShifted (n + 1)
      let S := substepScale p n (ν + 1)
      let U := eBall (latticePoint zc) (6 * S)
      (∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 st.labels),
        OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff)) →
      -- the volume of the strip
      volume (cmpSigmaHPlus U Pm H ∩ U) ≤
        ENNReal.ofReal (Cv κ * (p.S.capN (n + 8) : ℝ) * H * S ^ (d - 1)) →
      -- the test pair and the solution of the test equation
      ∀ tp : TestPair p st σ S (CF κ) zc,
      ∀ (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d),
      IsDirichletSolution U (trialCoeff σ Pm st ω)
        (fun x => matVecMul (trialCoeff σ Pm st ω x)
          (testVtilde p st S zc dat.dlam tp.V x)) tp.a (fun _ => 0) (fun _ => 0) Ψ DΨ →
      -- the cell masses
      ∀ Y : (Fin d → ℤ) → Vec d,
      (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
      -- (i) the clean cells
      ∀ (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d),
      (∀ k ∈ cmpCells p n ν z zc Pm,
        Disjoint (cube (cellCenter p n z k) (2 * H)) Pm →
          (MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * H))) ∧
            VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Du k) ∧
            HasWeakGradientOn (cube (cellCenter p n z k) (2 * H)) (u k) (Du k)) ∧
          (∀ ψ : H10Function (cube (cellCenter p n z k) (2 * H)),
            ∫ y in cube (cellCenter p n z k) (2 * H),
              vecDot (matVecMul (trialCoeff σ Pm st ω y) (Du k y))
                (ψ.toH1Function.grad y) = 0) ∧
          vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * H))
              (vecIndicator (Vext p st.labels) (Du k)) ≤
            ENNReal.ofReal (CE κ *
              vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F) *
              Real.sqrt (H ^ d)) ∧
          avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * H))
              (fun x => |u k x - vecDot (testPW p n (cellCenter p n z k) tp.F) x|) ≤
            ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H *
              vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F)) ∧
          (∀ t : Fin d → H10Function (cube (cellCenter p n z k) (7 / 4 * H)),
            |∫ x in cube (cellCenter p n z k) (7 / 4 * H),
                vecDot (constitutiveQhat kit st.labels (cube (cellCenter p n z k) (2 * H))
                    (fun x => matVecMul (st.coeff ω x) (Du k x)) (fun _ => 0) x -
                  σ • testPW p n (cellCenter p n z k) tp.F)
                  (fun i => (t i).toH1Function.toFun x) /
                volume.real (cube (cellCenter p n z k) (7 / 4 * H))| ≤
              p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H *
                vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F) *
                Real.sqrt (⨍ x in cube (cellCenter p n z k) (7 / 4 * H),
                  ∑ i, vecNormSq ((t i).toH1Function.grad x)))) →
      -- (ii) the covering bound of the residual
      Real.sqrt (∫ x in U, vecNormSq (dat.f ν x)) * S ^ (1 - (d : ℝ) / 2) ≤
        Cinc κ * substepRatio p n ν * substepD p n ν →
      -- (iii) the cell masses of the clean cells
      (∃ Duj : (Fin d → ℤ) → Fin d → Vec d → Vec d, ∀ k ∈ cmpCells p n ν z zc Pm,
        Disjoint (cube (cellCenter p n z k) (2 * H)) Pm →
          (∀ j, VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Duj k j)) ∧
          (∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * H)),
            Du k x = ∑ j, testPW p n (cellCenter p n z k) tp.F j • Duj k j x) ∧
          ∀ j, Y k j = ∫ x, cmpCellWeight kit.partition H (cellCenter p n z k) x *
            vecDot (Duj k j x) (dat.f ν x)) →
      ∀ [∀ k : Fin d → ℤ,
        Decidable (inSelector p n ν (latticePoint zc) (cellCenter p n z k))],
      |(∫ x in U, vecDot (dat.f ν x) (testVtilde p st S zc dat.dlam tp.V x + DΨ x)) -
        ∑ᶠ k, (if inSelector p n ν (latticePoint zc) (cellCenter p n z k) then
          vecDot (testPW p n (cellCenter p n z k) tp.F) (Y k) else 0)| ≤
        p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν := by
  intro κ
  obtain ⟨Cπ1, -, hprof, -, -⟩ := exists_cmpProfile_bound κ.partition_spec
  obtain ⟨Cπ2, -, hweight⟩ := exists_cmpCellWeight_bounds κ.partition_spec
  set Cπ := max Cπ1 Cπ2 with hCπ
  set CF' := max (CF κ) 0 with hCF'
  set CE' := max (CE κ) (Real.sqrt ((3 / 2 : ℝ) ^ d)) with hCE'
  set Cv' := max (Cv κ) 0 with hCv'
  set Ci := max (Cinc κ) 0 with hCi
  have hCF0 : 0 ≤ CF' := le_max_right _ _
  have hCE0 : 0 ≤ CE' := (Real.sqrt_nonneg _).trans (le_max_right _ _)
  have hCv0 : 0 ≤ Cv' := le_max_right _ _
  have hCi0 : 0 ≤ Ci := le_max_right _ _
  obtain ⟨Cx, hCx1, h1⟩ :=
    UpdateStage2b.s2b_e_upd_local hd κ.partition_spec CF' CE' Cv' hCF0 hCE0 hCv0 κ
  obtain ⟨_, _, h2⟩ := UpdateCells.forParamsK_of_standing hd
    (fun κ _ p kit => κ.Standing p ∧ FillIISpec κ p kit.fillComp ∧
      p.K.cEff ≤ 1 / 8 ∧ 1 ≤ p.Lam) (fun _ => 1) (fun _ => le_rfl)
    (fun _ _ _ hstand hfill hc hL _ _ _ _ _ _ => ⟨hstand, hfill, hc, hL⟩) κ
  set sep : ℝ := 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) with hsep
  have h3 : ForHierarchyScales d fun K α T =>
      ∀ (N : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy T N H →
        ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
          closedEBall β.center (0.51 * (cRad d * β.radius)) := by
    refine forHierarchyScales_of_threshold sep fun K hK α hα _ => ?_
    obtain ⟨M, hM⟩ :=
      Foundations.ConstitutiveCore.exists_constitutive_scale_threshold hd hα κ hK
    exact ⟨M, fun S hS N H hH => ((hM S hS).2.2.2.2.2 N H hH).2⟩
  have h4 := ForHierarchyScales.and h3 (ForHierarchyScales.and
    (UpdateStage2b.s2b_geometry hd κ.partition_spec)
    (UpdateStage2b.s2b_obstacle_geometry hd))
  set Q := cmpAQ (cmpAC1 d Cπ CF' Cv') (cmpAC2 d Cπ CF') (cmpAC3 d CF' Cv' Cx)
    (cmpAC4 d Cπ CF') with hQ
  refine ⟨1, le_rfl, ?_⟩
  unfold ForHierarchyScales at h4
  unfold EventuallyDim EventuallyScales at h1 h2 h4 ⊢
  filter_upwards [h1, h2, h4] with γA h1 h2 h4
  filter_upwards [h1, h2, h4] with cEff h1 h2 h4
  filter_upwards [h1, h2, h4] with rSep h1 h2 h4
  filter_upwards [h1, h2, h4] with cShell h1 h2 h4
  filter_upwards [h1, h2, h4] with cB h1 h2 h4
  filter_upwards [h1, h2, h4] with cCap h1 h2 h4
  filter_upwards [h1, h2, h4, eventually_ge_atTop (max 2 κ.C)] with cDep h1 h2 h4 hDep
  filter_upwards [h1, h2, h4] with c0 h1 h2 h4
  intro K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  specialize h1 K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  specialize h2 K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  specialize h4 K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  have hcD : max 2 κ.C ≤ E.cDepth := by rw [e8]; exact hDep
  have hτ : 0 < K.tau α := K.tau_pos hα
  obtain ⟨M1, hM1⟩ := ScaleParameters.eventually_update_numeric K hd hα E.cDepth
    (K.cEff / 2) (half_pos K.cEff_pos)
  obtain ⟨M2, hM2⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (Q * Ci)
    (show 0 < 0.01 * K.tau α by positivity)
  filter_upwards [h1, h2, h4, eventually_ge_atTop (max M1 M2)] with m h1 h2 h4 hm
  filter_upwards [h1, h2, h4] with η h1 h2 h4
  intro S0 hS0 Lam hL1 hL2 kit hkit
  specialize h1 S0 hS0 Lam hL1 hL2 kit hkit
  specialize h2 S0 hS0 Lam hL1 hL2 kit hkit
  obtain ⟨hsamp, hgeom, hobs⟩ := h4 S0 hS0
  obtain ⟨hstand, hfill, hcEff, hLam⟩ := h2
  have hflat : FlatSpec κ kit.currentRep := hkit.2.2.2.2.2.2.1
  have hπ : kit.partition = κ.partition := hkit.2.2.2.2.2.2.2.2
  have hnum := hM1 S0 (hS0 ▸ (le_max_left _ _).trans hm)
  have hQr := hM2 S0 (hS0 ▸ (le_max_right _ _).trans hm)
  intro dat n σ Pm st ω hadm hω hrep hρ hskew hσ hPm hdat ν hν z zc H S U hclose hvol tp Ψ DΨ
    hΨ Y hY u Du hcells hcov hmass hdec
  have G : UpdateStage2b.S2bGeom κ.partition ⟨K, E, α, S0, η, Lam⟩ n ν st :=
    hgeom E η Lam n ν st hadm
  have hH : 0 < H := G.side_pos
  have hS : 0 < S := by
    have h : 1000 * H ≤ S := G.side_le
    linarith only [h, hH]
  have hr0 : 0 ≤ S0.r n := zero_le_one.trans G.one_le_r
  -- the test pair
  obtain ⟨hFb, hFh, hVd, ⟨Ψbar, hFV⟩, hFw⟩ :=
    cmpA_testPair_data hS tp (le_max_left (CF κ) 0)
  have hvol' : volume (cmpSigmaHPlus U Pm H ∩ U) ≤
      ENNReal.ofReal (Cv' * (S0.capN (n + 8) : ℝ) * H * S ^ (d - 1)) := by
    refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
    have hH0 := hH.le
    have hS' := hS.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hH0)
      (pow_nonneg hS' _)
  -- the cells
  have hcf := cmpA_cell_facts (p := ⟨K, E, α, S0, η, Lam⟩) (n := n) (ν := ν) (z := z)
    (z0 := zc) (Pm := Pm) (F := tp.F) (u := u) (Du := Du) (σ := σ) (st := st) (ω := ω)
    (CE := CE') (κ' := S0.r n ^ (-(0.22 * K.tau α))) hH (le_max_right _ _) (fun k hk hcl => by
      obtain ⟨c1, c2, c3, c4, -⟩ := hcells k hk hcl
      refine ⟨c1, c2, c3.trans (ENNReal.ofReal_le_ofReal ?_), c4⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (vecEuclideanNorm_nonneg _)) (Real.sqrt_nonneg _))
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcf
  have hdlam := hdat.2.2.1
  -- Stages 1 and 2
  obtain ⟨g, Ψ0, mf, DΨs, -, -, hexp, hΨs, -, -, hsolD, hsolU, -, hlocal⟩ :=
    h1 n ν st ω σ Pm z zc hadm hω hrep hρ hskew hσ hPm hclose hvol' dat.dlam hdlam tp.V tp.F
      Ψbar tp.V_contDiff tp.V_support hVd hFV hFb hFh _ _ hc1 hc2 hc3 hc4
  -- the data
  set u' := cmpAu (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z Pm tp.F u with hu'
  set Du' := cmpADu (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z Pm tp.F Du with hDu'
  set q := cmpAq (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z Pm tp.F Du σ st ω with hq
  have D : CmpAData ⟨K, E, α, S0, η, Lam⟩ κ kit st ω n ν z zc Pm σ CF' Cπ dat.dlam tp.V tp.F
      u' Du' q :=
    { dim := hd
      geom := hπ ▸ G
      partition := hπ ▸ κ.partition_spec
      profile := fun y => by
        rw [hπ]
        exact (hprof y).trans (le_max_left _ _)
      weight := fun H' hH' xW y => by
        rw [hπ]
        have h := hweight H' hH' xW y
        refine ⟨h.2.1.trans (div_le_div_of_nonneg_right (le_max_right _ _) hH'.le),
          fun i j => (h.2.2 i j).trans
            (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
      standing := hstand
      fill := hfill
      flat := hflat
      sampling := hsamp n st.labels hadm
      adm := hadm
      real := hω
      lam_one := hLam
      rep := hrep
      rho_pos := hρ
      skew := hskew
      sigma := hσ
      cEff_le := hcEff
      mask_meas := hPm
      holes_plateau := (hobs E η Lam n st hadm).2.2
      close := hclose
      weak := hdlam
      V_cont := tp.V_contDiff.continuous
      V_compact := tp.V_compact
      V_support := tp.V_support
      CF_nonneg := hCF0
      F_bound := hFb
      F_holder := hFh
      cells := hc1
      flux_eq := fun k hk => cmpA_flux_eq hk
      flux_masked := fun k _ hm x => by
        rw [hq, cmpAq_masked hm]
      flux_solenoidal := fun k hk ψ => by
        refine (setIntegral_congr_fun
          (Foundations.PoincareForms.isOpen_cube _ _).measurableSet fun y hy => ?_).trans
          (hc2 k hk ψ)
        simp only [hq, hDu', cmpA_flux_eq hk y hy]
      affine := hc4
      flux_H := fun k hk hm t => by
        have hcl := cmpA_clean_of_not_masked hk hm
        have e : q k = fun x => matVecMul (st.coeff ω x) (Du k x) := by
          rw [hq, cmpAq_clean hm]
        rw [e]
        exact (hcells k hk hcl).2.2.2.2 t }
  -- the masses
  obtain ⟨Duj, hDuj⟩ := hmass
  have hfz := cmpA_residual_zero hdat hν
  classical
  set Duj' : (Fin d → ℤ) → Fin d → Vec d → Vec d := fun k j =>
    if cube (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k) (2 * H) ⊆ Pm then
      fun _ => basisVec j else Duj k j with hDuj'
  have hmasked : ∀ k, cube (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k)
      (2 * H) ⊆ Pm → ∀ j, Duj' k j = fun _ => basisVec j := fun k hm j => by
    simp only [hDuj', hm, ite_true]
  have hclean : ∀ k, ¬ cube (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k)
      (2 * H) ⊆ Pm → ∀ j, Duj' k j = Duj k j := fun k hm j => by
    simp only [hDuj', hm, ite_false]
  have hDj2 : ∀ k ∈ cmpCells (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n ν z zc Pm, ∀ j,
      VecMemLp 2 (cube (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k)
        (2 * H)) (Duj' k j) := by
    intro k hk j
    by_cases hm : cube (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k)
        (2 * H) ⊆ Pm
    · rw [hmasked k hm j]
      have hQc := Foundations.PoincareForms.isOpenBoundedConvexDomain_cube
        (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k) (2 * H)
      have hfin := hQc.isFiniteMeasure_volumeOn
      exact fun i => memLp_const _
    · rw [hclean k hm j]
      exact (hDuj k hk (cmpA_clean_of_not_masked hk hm)).1 j
  have hlin : ∀ k ∈ cmpCells (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n ν z zc Pm,
      ∀ᵐ x ∂volume.restrict (cube (cellCenter
        (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k) (2 * H)),
        Du' k x = ∑ j, cmpSlope H tp.F
          (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k) j • Duj' k j x := by
    intro k hk
    by_cases hm : cube (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k)
        (2 * H) ⊆ Pm
    · refine ae_of_all _ fun x => ?_
      simp only [hDu', cmpADu_masked hm, hmasked k hm]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
        simp [basisVec, Pi.single_eq_of_ne (Ne.symm hj)]]
      simp only [basisVec, Pi.single_eq_same, mul_one]
      rfl
    · refine (hDuj k hk (cmpA_clean_of_not_masked hk hm)).2.1.mono fun x hx => ?_
      simp only [hDu', cmpADu_clean hm, hclean k hm]
      exact hx
  have hYj : ∀ k ∈ cmpCells (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n ν z zc Pm, ∀ j,
      Y k j = ∫ x, cmpCellWeight kit.partition H
          (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k) x *
        vecDot (Duj' k j x) (dat.f ν x) := by
    intro k hk j
    by_cases hm : cube (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k)
        (2 * H) ⊆ Pm
    · have hY0 : Y k = 0 :=
        (hY k).1 fun h => cmpA_not_subset_of_disjoint hH h.1 hm
      have h0 : ∫ x, cmpCellWeight kit.partition H
            (cellCenter (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k) x *
          vecDot (Duj' k j x) (dat.f ν x) = 0 := by
        refine integral_eq_zero_of_ae (hfz.mono fun x hx => ?_)
        change _ * _ = (0 : ℝ)
        by_cases hxQ : x ∈ cube (cellCenter
            (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n z k) (2 * H)
        · rw [hx (Or.inl (hm hxQ))]
          simp [vecDot]
        · rw [D.weight_zero (R := 2 * H) _
            (show 1.4 * H ≤ 2 * H by linarith only [hH]) hxQ, zero_mul]
      rw [h0, hY0]
      rfl
    · rw [hclean k hm j]
      exact (hDuj k hk (cmpA_clean_of_not_masked hk hm)).2.2 j
  -- the equation of `Ψ`
  have hΨ' := hΨ
  rw [UpdateStage3.stage3_testVtilde_eq] at hΨ'
  have hl := (UpdateConcentration.substepRatio_pos
    (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n ν).le
  have hD := (UpdateConcentration.substepD_pos
    (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n ν).le
  have hcov' : Real.sqrt (∫ x in U, vecNormSq (dat.f ν x)) * S ^ (1 - (d : ℝ) / 2) ≤
      Ci * substepRatio (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n ν *
        substepD (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n ν :=
    hcov.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hl) hD)
  have hdepth := cmpA_depth κ.one_le_C ((le_max_left _ _).trans hcD)
    ((le_max_right _ _).trans hcD) n
  have hU : Bornology.IsBounded U := UpdateStage2b.s2b_isBounded_window _ _
  have hmain := cmpA_core D (Cv := Cv') (Cx := Cx) (Cinc := Ci) hCv0
    (zero_le_one.trans hCx1) hvol' tp.a_zero hFw hΨ' Ψ0 (by rw [hπ]; exact hexp) hΨs hsolD
    hsolU hlocal (f := dat.f ν) (cmpA_residual_memLp (by omega) hdat hν.le hU)
    (hfz.mono fun x hx h => hx (Or.inr h)) Duj' Y hDj2 hlin hYj hdepth.1 hdepth.2.1
    hdepth.2.2 (hnum n).2.1 (UpdateCleanCell.delta1_pos_le hd hτ).2 (hQr n) hcov' hl hD
  rw [UpdateStage3.stage3_testVtilde_eq, cmpA_finsum_eq (Pm := Pm) hY tp.F]
  exact hmain

end IsotropicDrift.UpdateCompareA
