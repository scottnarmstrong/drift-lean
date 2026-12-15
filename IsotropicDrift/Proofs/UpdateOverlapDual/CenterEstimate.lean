/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateOverlapDual.MassTestPair
public import IsotropicDrift.Proofs.UpdateOverlapDual.QstarLp
public import IsotropicDrift.Proofs.UpdateOverlapDual.TestPairField
public import IsotropicDrift.Proofs.UpdateOverlapDual.CenterPairing
public import IsotropicDrift.Proofs.UpdateTestPair.Identity
public import IsotropicDrift.Proofs.UpdateTestPair.Existence
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The estimate at one centre (Section 11)

For `φ ∈ L^{2d}(V₂)` vanishing on `H(3.6)` with `‖φ‖_{L̲^{2d}(V₂)} ≤ 1` and a centre `z_c` with
`|z_c - z₀| ≤ 2.1 S`, the pair `(φ 1_{V₂}/|V₂|, 0)` is a test pair (`massPair_testPair`); the vector
identity `e.upd.vector` with `𝐕 = 0` and the comparison estimate `e.upd.compare` (a hypothesis,
written out) give
`|⨍_{V₂} φ φ*_{z_c} + Σ_{W ∈ 𝒮_{z_c}} p_W·Y_W| ≤ r^{-0.18τ} l d_ν`, with `p_W = ⨍_{3W/2} F`
for the test field `F = ∇Ψ̄`, whose cell averages are those of the Green function.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE IsotropicDrift.Foundations.NewtonForms
  IsotropicDrift.Foundations

variable {d : ℕ}

open Classical in
/-- **The estimate at one centre** (Section 11). The hypothesis `hcmp` is `e.upd.compare`
(Section 11) for the test pairs `(a, 0)` at the centre `z_c`: the cell masses `Y` of the cells
`x_W = z + H k`, `W ∈ 𝒮_{z_c}`. -/
theorem center_estimate (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ Ctp : ℝ, 0 ≤ Ctp ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
        (Pm : Set (Vec d)) (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      1 ≤ Λ → InRealizationSpace Λ ω → |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ (z zc z₀ : Fin d → ℤ) (Y : (Fin d → ℤ) → Vec d),
      let S := substepScale p n (ν + 1)
      vecEuclideanNorm (latticePoint zc - latticePoint z₀) ≤ 2.1 * S →
      (∀ tp : TestPair p st σ S Ctp zc, tp.V = (fun _ => 0) → ∀ (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d),
        IsDirichletSolution (eBall (latticePoint zc) (6 * S)) (trialCoeff σ Pm st ω)
          (fun x => matVecMul (trialCoeff σ Pm st ω x)
            (testVtilde p st S zc dat.dlam tp.V x)) tp.a (fun _ => 0) (fun _ => 0) Ψ DΨ →
        |(∫ x in eBall (latticePoint zc) (6 * S),
            vecDot (dat.f ν x) (testVtilde p st S zc dat.dlam tp.V x + DΨ x)) -
          ∑ᶠ k, (if inSelector p n ν (latticePoint zc) (cellCenter p n z k) then
            vecDot (testPW p n (cellCenter p n z k) tp.F) (Y k) else 0)| ≤
          T.r n ^ (-0.18 * K.tau α) * substepRatio p n ν * substepD p n ν) →
      ∀ φ : Vec d → ℝ,
        MemLp φ (ENNReal.ofReal (2 * (d : ℝ)))
          (volume.restrict (euclideanBall (latticePoint z₀) (2 * S))) →
        eLpMeanNormOn (euclideanBall (latticePoint z₀) (2 * S))
          (ENNReal.ofReal (2 * (d : ℝ))) φ ≤ 1 →
        (∀ x ∈ fillBalls st.labels 3.6, φ x = 0) →
      ∃ F : Vec d → Vec d,
        (∀ {Q : Set (Vec d)}, Q ⊆ euclideanBall (latticePoint zc) (6 * S) → ∀ i,
          integralAverage Q (fun y => F y i) = σ⁻¹ *
            integralAverage (euclideanBall (latticePoint z₀) (2 * S))
              (fun x => φ x * greenCellWeight (latticePoint zc) (6 * S) Q i x)) ∧
        (∀ Q : Set (Vec d), Q ⊆ euclideanBall (latticePoint zc) (6 * S) → ∀ j,
          IntegrableOn (fun y => F y j) Q) ∧
        IntegrableOn (fun x => φ x * dat.phi ν zc x)
          (euclideanBall (latticePoint z₀) (2 * S)) ∧
        |(volume (euclideanBall (latticePoint z₀) (2 * S))).toReal⁻¹ *
              (∫ x in euclideanBall (latticePoint z₀) (2 * S), φ x * dat.phi ν zc x) +
            ∑ᶠ k, (if inSelector p n ν (latticePoint zc) (cellCenter p n z k) then
              vecDot (testPW p n (cellCenter p n z k) F) (Y k) else 0)| ≤
          T.r n ^ (-0.18 * K.tau α) * substepRatio p n ν * substepD p n ν := by
  classical
  obtain ⟨Cm, hCm, hmass⟩ := massPair_testPair hd
  refine ⟨Cm, hCm, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (testPair_vector_identity hd κ)
    (testPair_exists_Psi hd))
  intro K α T ⟨hvec, hΨex⟩ E η Λ kit dat n σ Pm st ω p hLift hStand hH hΛ1 hω hσ hPm hrep hρ
    hskew hdat ν hν z zc z₀ Y S hz hcmp φ hφ hφ1 hφ0
  have hσ' := abs_le.mp hσ
  have hc16 := K.cEff_le
  have hσ0 : 0 < σ := by linarith only [hσ'.1, hc16]
  have hσh : 1 / 2 ≤ σ := by linarith only [hσ'.1, hc16]
  have hSpos : 0 < S := by
    unfold S substepScale ScaleParameters.r
    positivity
  have hz' : vecEuclideanNorm (latticePoint zc - latticePoint z₀) ≤ 21 / 10 * S := by
    norm_num at hz ⊢; linarith only [hz]
  obtain ⟨tp, hV, ha, hF⟩ := hmass p st hSpos hσh z₀ zc hz' hφ hφ1 hφ0
  obtain ⟨Ψ, DΨ, hΨ⟩ := hΨex E η Λ n σ Pm st ω S Cm zc dat.dlam hH hω hΛ1 hσ0 hPm hrep hρ hskew
    hdat.2.2.1 tp
  have hφsol := ((hdat.2.2.2.2.1 ν hν).1 zc).1
  have hq := testQstar_vecMemLp hω hΛ1 hσ0 hPm hrep hρ hskew hdat hν zc
  obtain ⟨-, haφ, -, -, hid⟩ := hvec E η Λ kit n σ Pm st ω ν Cm zc dat.dlam (dat.f ν)
    (dat.phi ν zc) Ψ (dat.dphi ν zc) DΨ hLift hStand hH (hdat.2.1 ν hν.le) hdat.2.2.1 tp hφsol
    hq hΨ
  have hA := vector_identity_of_zero tp hV (dat.phi ν zc) hid
  have hc := hcmp tp hV Ψ DΨ hΨ
  -- the integral over `V₂`
  set V2 := euclideanBall (latticePoint z₀) (2 * S) with hV2
  have hV2m : MeasurableSet V2 := measurableSet_euclideanBall _ _
  have hU : eBall (latticePoint zc) (6 * S) = euclideanBall (latticePoint zc) (6 * S) :=
    HarnackCore.eBall_eq_euclideanBall _ (by positivity)
  have hVA : V2 ⊆ eBall (latticePoint zc) (6 * S) := by
    rw [hU]
    intro y hy
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ?_
    have htri := vecEuclideanNorm_add_le (y - latticePoint z₀) (-(latticePoint zc - latticePoint z₀))
    rw [vecEuclideanNorm_neg, show y - latticePoint z₀ + -(latticePoint zc - latticePoint z₀) =
      y - latticePoint zc by abel] at htri
    rw [vecEuclideanNorm_sub_comm] at hz'
    linarith
  set m : ℝ := (volume V2).toReal with hm
  have e1 : ∀ x, tp.a x * dat.phi ν zc x =
      V2.indicator (fun x => m⁻¹ * (φ x * dat.phi ν zc x)) x := by
    intro x
    rw [ha]
    by_cases hx : x ∈ V2
    · simp only [indicator_of_mem hx, mul_assoc]
    · simp [indicator_of_notMem hx]
  have hI : (∫ x in eBall (latticePoint zc) (6 * S), tp.a x * dat.phi ν zc x) =
      m⁻¹ * ∫ x in V2, φ x * dat.phi ν zc x := by
    simp_rw [e1]
    rw [setIntegral_indicator hV2m, inter_eq_right.mpr hVA, integral_const_mul]
  have hm0 : 0 < m := volume_euclideanBall_toReal_pos _ (by positivity)
  have hint : IntegrableOn (fun x => φ x * dat.phi ν zc x) V2 := by
    have h1 : IntegrableOn (fun x => tp.a x * dat.phi ν zc x) V2 := haφ.mono_set hVA
    refine IntegrableOn.congr_fun (h1.const_mul m) (fun x hx => ?_) hV2m
    simp only [e1, indicator_of_mem hx]
    field_simp
  refine ⟨tp.F, fun {Q} hQ i => hF hQ i, fun Q hQ j => ?_, hint, ?_⟩
  · refine testPair_F_integrableOn tp ?_ j
    rw [hU]; exact hQ
  · rw [← hI]
    have : (∫ x in eBall (latticePoint zc) (6 * S), tp.a x * dat.phi ν zc x) =
        -∫ x in eBall (latticePoint zc) (6 * S),
          vecDot (dat.f ν x) (testVtilde p st S zc dat.dlam tp.V x + DΨ x) := hA
    rw [this]
    rw [abs_sub_comm] at hc
    convert hc using 2
    ring

end IsotropicDrift.UpdateOverlapDual

end
