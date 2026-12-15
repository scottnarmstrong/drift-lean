/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapDual.CenterEstimate
public import IsotropicDrift.Proofs.UpdateOverlapDual.CellSumDiff
public import IsotropicDrift.Proofs.UpdateOverlapDual.MassSum
public import IsotropicDrift.Proofs.UpdateOverlapDual.GSupBound
public import IsotropicDrift.Proofs.UpdateOverlapDual.PairingBound
public import IsotropicDrift.Proofs.UpdateOverlapDual.AvgBridge
public import IsotropicDrift.Proofs.UpdateOverlapDual.Exponents
public import IsotropicDrift.Proofs.UpdateOverlapDual.CellScale
public import IsotropicDrift.Proofs.UpdateOverlapDual.Numerics
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.UpdateWeights.Scales
import IsotropicDrift.Proofs.UpdateTrialCap.Geometry
import IsotropicDrift.Proofs.UpdateTrialCap.Pass
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The duality half of `e.upd.overlap` (Section 11)

`overlap_dual_bound`: for two trials of substep `ν` with centres `z₀`, `z'` at distance at most
`2.1 S` (`z₀ ∈ ℤ^d ∩ Q_{R_ν + 1.2 S}`), when the substep test `𝒯^sub_{n,ν}(z)` holds,
`X = ‖1_{E_a} u‖_{L̲^q(V₂)} ≤ C e_ov`, `u = φ*_{z'} - φ*_{z₀}`, `E_a = V₂ ∖ H(3.6)`, `q = (2d)'`,
`e_ov = r^{0.99δ₁} l^{-1/2} d_ν`. The ingredients: `e.upd.vector` (in this library), `e.upd.compare`
(a hypothesis, written out, for the test pairs `(φ 1_{V₂}/|V₂|, 0)` of the paragraph),
`e.upd.energy` for the clean cells (a hypothesis, written out: it is the library
`UpdateCells.cell_energy`, whose prefix is different), and the substep test.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE IsotropicDrift.Foundations.NewtonForms
  IsotropicDrift.Foundations

variable {d : ℕ}

open Classical in
/-- **The duality half of `e.upd.overlap`** (Section 11): `‖1_{E_a} u‖_{L̲^q(V₂)} ≤ C e_ov`.

Hypotheses, in the order of the statement: the standing premises of a run of `d.update`
(`IsUpdateData`), the energy bound `e.upd.energy` of the clean cells (`CE` is its constant), the
comparison estimate `e.upd.compare` for the test pairs `(a, 0)` at the centres used, the substep
test, and the two centres. The constant `C` depends on `d`, `κ` and `CE` only. -/
theorem overlap_dual_bound (hd : 3 ≤ d) (κ : KitConstants d) {CE : ℝ} (hCE : 0 ≤ CE) :
    ∃ Ctp C : ℝ, 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
        (Pm : Set (Vec d)) (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      kit.partition = κ.partition → LiftSpec κ p kit.lift → κ.Standing p →
      IsAdmissibleHierarchy T n st.labels → 1 ≤ Λ → InRealizationSpace Λ ω →
      |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm → st.fields.IsRepresentative →
      (∀ x, 0 < st.fields.rho x) → (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      IsUpdateData p kit dat n σ Pm st ω →
      (∀ (z k : Fin d → ℤ), Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
        ∀ (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
          IsCellSolution p kit n st ω (cellCenter p n z k) j u Du →
          eLpNorm (fun x => vecEuclideanNorm (vecIndicator (Vext p st.labels) Du x)) 2
            (volume.restrict (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) ≤
          ENNReal.ofReal (CE * Real.sqrt (p.rShifted (n + 1) ^ d))) →
      ∀ ν < nSub d, ∀ z : Fin d → ℤ,
      let S := substepScale p n (ν + 1)
      (∀ Y : (Fin d → ℤ) → Vec d,
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        ∀ zc : Fin d → ℤ,
        (∃ z₀ : Fin d → ℤ, latticePoint z₀ ∈ cube (latticePoint z)
            (workSide p n ν + 1.2 * S) ∧
          vecEuclideanNorm (latticePoint zc - latticePoint z₀) ≤ 2.1 * S) →
        ∀ tp : TestPair p st σ S Ctp zc, tp.V = (fun _ => 0) →
        ∀ (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d),
        IsDirichletSolution (eBall (latticePoint zc) (6 * S)) (trialCoeff σ Pm st ω)
          (fun x => matVecMul (trialCoeff σ Pm st ω x)
            (testVtilde p st S zc dat.dlam tp.V x)) tp.a (fun _ => 0) (fun _ => 0) Ψ DΨ →
        |(∫ x in eBall (latticePoint zc) (6 * S),
            vecDot (dat.f ν x) (testVtilde p st S zc dat.dlam tp.V x + DΨ x)) -
          ∑ᶠ k, (if inSelector p n ν (latticePoint zc) (cellCenter p n z k) then
            vecDot (testPW p n (cellCenter p n z k) tp.F) (Y k) else 0)| ≤
          p.S.r n ^ (-0.18 * p.K.tau p.α) * substepRatio p n ν * substepD p n ν) →
      substepTest p kit n ν Pm st ω (dat.f ν) z →
      ∀ z₀ z' : Fin d → ℤ,
        latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S →
        avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (eBall (latticePoint z₀) (2 * S))
          ((eBall (latticePoint z₀) (2 * S) \ ballUnion (3.6 * cRad d) st.labels).indicator
            (dat.phi ν z' - dat.phi ν z₀)) ≤
        ENNReal.ofReal (C * (p.S.r n ^ (0.99 * p.K.delta1 p.α) *
          substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν)) := by
  obtain ⟨Ctp, hCtp, hcen⟩ := center_estimate hd κ
  obtain ⟨CL, hCL, hlipC⟩ := greenWeightFormula_lipschitz d hd
  obtain ⟨Cm, hCm, hmassC⟩ := selected_cells_mass hd κ hCE
  refine ⟨Ctp, 4 + 2 * (2 * d * CL * Cm * 18 ^ d), by positivity, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hcen (ForHierarchyScales.and
    (overlapDual_scale_facts hd) (ForHierarchyScales.and weights_scale_margin
    (ForHierarchyScales.and overlapDual_cell_scale (trialCap_obstacles hd)))))
  intro K α T ⟨hc, hexp, hmarg, hcell, hobst⟩ E η Λ kit dat n σ Pm st ω p hkitP hLift hStand hH
    hΛ1 hω hσ hPm hrep hρ hskew hdat henergy ν hν z S hcmp htest z₀ z' hz0 hzz'
  -- the scales
  obtain ⟨hdl, hexp2⟩ := hexp E η Λ n ν
  have hmarg' := hmarg E η Λ n ν
  have hcell' := hcell E η Λ n ν
  have hS : 0 < S := UpdateConcentration.substepScale_pos p n (ν + 1)
  have hs0 : 0 < substepScale p n ν := UpdateConcentration.substepScale_pos p n ν
  have hl0 : 0 < substepRatio p n ν := UpdateConcentration.substepRatio_pos p n ν
  have hD0 : 0 < substepD p n ν := UpdateConcentration.substepD_pos p n ν
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hl1 : 1 ≤ substepRatio p n ν := by
    by_contra h
    have h := not_le.mp h
    nlinarith only [h, hl0, hdl, hd3]
  have hSl : S = substepRatio p n ν * substepScale p n ν := by
    show substepScale p n (ν + 1) = substepRatio p n ν * substepScale p n ν
    unfold substepRatio; field_simp
  have hR1 : 1 ≤ p.S.r n := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have hδ0 : 0 ≤ p.K.delta1 p.α := by
    unfold DimensionalConstants.delta1
    have := hierarchy_tau_pos (K := K) T.one_lt_alpha
    positivity
  set l := substepRatio p n ν with hl
  set D := substepD p n ν with hD
  set e : ℝ := p.S.r n ^ (0.99 * p.K.delta1 p.α) * l ^ (-(1 / 2 : ℝ)) * D with he
  have he0 : 0 ≤ e := by positivity
  -- the finite set of selected cells and its mass
  have hfV : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ Vext p st.labels → dat.f ν x = 0 := by
    obtain ⟨-, -, -, hholes⟩ := hobst E η Λ n st hH
    have hz0f := trialCap_residual_ae_zero_on_holes hdat hν
    filter_upwards [hholes, hz0f] with x hx1 hx2 hxV
    apply hx2; apply hx1
    have hx : x ∈ closure (oldObstacle p st.labels) := by
      by_contra h; exact hxV h
    rw [obstacleSet_oldBalls p st]
    exact hx
  obtain ⟨Y, hY, htY⟩ := htest
  have hzz'' : vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 21 / 10 * S := by
    norm_num at hzz' ⊢; linarith only [hzz']
  have h0norm : vecEuclideanNorm (0 : Vec d) = 0 := by
    simp [vecEuclideanNorm, vecNormSq, vecDot]
  have hself : vecEuclideanNorm (latticePoint z₀ - latticePoint z₀) ≤ 21 / 10 * S := by
    rw [sub_self, h0norm]; positivity
  have hself' : vecEuclideanNorm (latticePoint z₀ - latticePoint z₀) ≤ 2.1 * S := by
    rw [sub_self, h0norm]; positivity
  obtain ⟨T', hTmem, hTmass⟩ := hmassC p kit hkitP n ν Pm st ω (dat.f ν) hfV hcell' z z₀ z'
    hzz' (henergy z) Y hY
  have hHpos : 0 < p.rShifted (n + 1) := UpdateConcentration.rShifted_pos p (n + 1)
  -- the ball `V₂`
  have hpos2 : 0 < 2 * S := by positivity
  rw [HarnackCore.eBall_eq_euclideanBall _ hpos2]
  set V2 := euclideanBall (latticePoint z₀) (2 * S) with hV2
  have hV2m : MeasurableSet V2 := measurableSet_euclideanBall _ _
  have hV0 : 0 < volume V2 := volume_euclideanBall_pos _ hpos2
  have hVt : volume V2 < ⊤ := (volume_euclideanBall_ne_top _ hpos2.le).lt_top
  have hVtr : 0 < (volume V2).toReal := volume_euclideanBall_toReal_pos _ hpos2
  have hV2sub : ∀ c : Fin d → ℤ, vecEuclideanNorm (latticePoint c - latticePoint z₀) ≤ 21 / 10 * S →
      V2 ⊆ eBall (latticePoint c) (6 * S) := by
    intro c hc y hy
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hpos2).mp hy
    have htri := vecEuclideanNorm_add_le (y - latticePoint z₀) (-(latticePoint c - latticePoint z₀))
    rw [vecEuclideanNorm_neg, show y - latticePoint z₀ + -(latticePoint c - latticePoint z₀) =
      y - latticePoint c by abel] at htri
    show vecEuclideanNorm (y - latticePoint c) < 6 * S
    linarith
  set H36 := ballUnion (3.6 * cRad d) st.labels with hH36
  have hH36m : MeasurableSet H36 :=
    (isOpen_biUnion fun β _ => testPair_isOpen_eBall _ _).measurableSet
  have hfill : fillBalls st.labels 3.6 = H36 := by
    ext x
    simp only [fillBalls, hH36, ballUnion, mem_iUnion, mul_assoc]
  -- `u ∈ L²(V₂)`
  have hu2 : ∀ c : Fin d → ℤ, vecEuclideanNorm (latticePoint c - latticePoint z₀) ≤ 21 / 10 * S →
      MemLp (dat.phi ν c) 2 (volume.restrict V2) := fun c hc =>
    (((hdat.2.2.2.2.1 ν hν).1 c).1.2.2.2.1).mono_measure
      (Measure.restrict_mono_set _ (hV2sub c hc))
  have hfin : IsFiniteMeasure (volume.restrict V2) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVt⟩
  have hq2 : ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have hg : MemLp ((V2 \ H36).indicator (dat.phi ν z' - dat.phi ν z₀))
      (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (volumeOn V2) :=
    (((hu2 z' hzz'').sub (hu2 z₀ hself)).mono_exponent hq2).indicator
      (hV2m.diff hH36m)
  -- the weights, the net and the sup bound
  have hmem2 : ∀ x, x ∈ V2 ↔ x ∈ eBall (latticePoint z₀) (2 * S) := fun x =>
    mem_euclideanBall_iff_vecEuclideanNorm_lt hpos2
  have hnet : ∀ x ∈ eBall (latticePoint z₀) (2 * S),
      ∃ x' ∈ latticeNet (latticePoint z₀) S l, x' ∈ eBall (latticePoint z₀) (2 * S) ∧
        vecEuclideanNorm (x - x') ≤ 2 * ((d : ℝ) * S / l ^ 2) := fun x hx => by
    obtain ⟨x', hx'net, hx'ball, hxx'⟩ := exists_net_point hS hdl (by omega) z₀ hx
    exact ⟨x', hx'net, hx'ball, hxx'⟩
  have htestNet : ∀ x' ∈ latticeNet (latticePoint z₀) S l, x' ∈ eBall (latticePoint z₀) (2 * S) →
      |∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x') (Y k)| ≤ e := fun x' hx'net hx'ball =>
    htY _ (Or.inl (isGreenWeight_formula p n ν z z₀ z' x' hz0 hzz' hx'net hx'ball))
  have hclosed : ∀ x ∈ eBall (latticePoint z₀) (2 * S),
      x ∈ euclideanClosedBall (latticePoint z₀) (2 * S) := fun x hx =>
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hpos2.le).mpr (le_of_lt hx)
  have hlip : ∀ x ∈ eBall (latticePoint z₀) (2 * S), ∀ x' ∈ eBall (latticePoint z₀) (2 * S),
      ∀ k, vecEuclideanNorm (greenWeightFormula p n ν z z₀ z' k x -
        greenWeightFormula p n ν z z₀ z' k x') ≤ (CL * S ^ (-(d : ℝ))) * vecEuclideanNorm (x - x') :=
    fun x hx x' hx' k => by
      have := hlipC p n ν z z₀ z' k hmarg' hzz'' x' (hclosed x' hx') x (hclosed x hx)
      exact this
  have hsupp : ∀ x ∈ eBall (latticePoint z₀) (2 * S), ∀ k ∉ T',
      greenWeightFormula p n ν z z₀ z' k x = 0 := fun x _ k hk =>
    greenWeightFormula_eq_zero p n ν z z₀ z' k x (fun h => hk (hTmem k (Or.inl h)))
      (fun h => hk (hTmem k (Or.inr h)))
  have hGsup := sum_weights_le_of_net p n ν z z₀ z' Y T' (e := e)
    (L := CL * S ^ (-(d : ℝ))) (δ := 2 * ((d : ℝ) * S / l ^ 2))
    (M := Cm * (17 * S + substepScale p n ν) ^ d * D / substepScale p n ν)
    (mul_nonneg hCL (Real.rpow_nonneg hS.le _)) (by positivity) hnet htestNet hlip hsupp hTmass
  -- the numbers
  have hmove := move_cost_le (S := S) (s := substepScale p n ν) (l := l) (D := D) (CL := CL)
    (Cm := Cm) (d := d) hs0 hl1 hSl hD0.le hCL hCm
  have hDle : D / l ≤ e := div_le_overlap hR1 hl1 hD0.le (by positivity)
  have herr : p.S.r n ^ (-0.18 * p.K.tau p.α) * l * D ≤ e := err_le_overlap hl0 hD0.le hexp2
  have hK1 : 0 ≤ 2 * (d : ℝ) * CL * Cm * 18 ^ d := by positivity
  have hg0 : e + CL * S ^ (-(d : ℝ)) * (2 * ((d : ℝ) * S / l ^ 2)) *
      (Cm * (17 * S + substepScale p n ν) ^ d * D / substepScale p n ν) ≤
      (1 + 2 * (d : ℝ) * CL * Cm * 18 ^ d) * e := by
    have := mul_le_mul_of_nonneg_left hDle hK1
    nlinarith only [hmove, this]
  refine avgLpNorm_le_of_pairing (by omega) hV0 hVt hg ?_
  intro φ hφ hφ1 hvan
  have hφ0 : ∀ x ∈ fillBalls st.labels 3.6, φ x = 0 := by
    intro x hx
    rw [hfill] at hx
    exact hvan x (indicator_of_notMem (fun h => h.2 hx) _)
  obtain ⟨hint, havg⟩ := avg_abs_le_one hV0 hVt (by omega) hφ hφ1
  have hc' := hc E η Λ kit dat n σ Pm st ω hLift hStand hH hΛ1 hω hσ hPm hrep hρ hskew hdat ν hν
  obtain ⟨F', hF', hFi', hint', hb'⟩ := hc' z z' z₀ Y hzz'
    (hcmp Y hY z' ⟨z₀, hz0, hzz'⟩) φ hφ hφ1 hφ0
  obtain ⟨F₀, hF₀, hFi₀, hint₀, hb₀⟩ := hc' z z₀ z₀ Y hself'
    (hcmp Y hY z₀ ⟨z₀, hz0, hself'⟩) φ hφ hφ1 hφ0
  have hsum := cell_sum_diff hd p n ν z z₀ z' hS hHpos hzz'' hint Y T' hTmem F' F₀ hF' hF₀
    (fun k hk j => hFi' _ (cube_subset_euclideanBall hS hHpos.le hk) j)
    (fun k hk j => hFi₀ _ (cube_subset_euclideanBall hS hHpos.le hk) j)
  have hσ' := abs_le.mp hσ
  have hσh : 1 / 2 ≤ σ := by linarith only [hσ'.1, K.cEff_le]
  have hg00 : 0 ≤ e + CL * S ^ (-(d : ℝ)) * (2 * ((d : ℝ) * S / l ^ 2)) *
      (Cm * (17 * S + substepScale p n ν) ^ d * D / substepScale p n ν) := by positivity
  have hpair := pairing_bound hVtr hV2m hσh hg00 hint havg
    (fun x hx => hGsup x ((hmem2 x).mp hx)) hsum hb' hb₀ hint' hint₀
  -- the pairing with `g` is the pairing with `u`
  have hgu : ∀ x ∈ V2, φ x * (V2 \ H36).indicator (dat.phi ν z' - dat.phi ν z₀) x =
      φ x * (dat.phi ν z' x - dat.phi ν z₀ x) := by
    intro x hx
    by_cases hxH : x ∈ H36
    · have h0 := hvan x (indicator_of_notMem (fun h => h.2 hxH) _)
      rw [h0, zero_mul, zero_mul]
    · rw [indicator_of_mem (show x ∈ V2 \ H36 from ⟨hx, hxH⟩)]
      rfl
  rw [setIntegral_congr_fun hV2m hgu]
  refine (le_abs_self _).trans (hpair.trans ?_)
  have h1 : 2 * (p.S.r n ^ (-0.18 * p.K.tau p.α) * l * D) ≤ 2 * e := by linarith only [herr]
  have h2 := mul_le_mul_of_nonneg_left hg0 (by norm_num : (0 : ℝ) ≤ 2)
  linarith only [h1, h2, he0]

end IsotropicDrift.UpdateOverlapDual

end
