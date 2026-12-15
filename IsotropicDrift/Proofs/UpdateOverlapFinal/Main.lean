/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapDual.Main
public import IsotropicDrift.Proofs.UpdateOverlapSup.Overlap
import IsotropicDrift.Proofs.KitMonotone.Order
import IsotropicDrift.Proofs.UpdateTrialCap.Pass
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `e.upd.overlap`, complete (Section 11)

`overlap_final`: for two trial centres `z''`, `z₀` at distance at most `2.1 S`, `z₀` in the
admissible region `Q_{R_ν + 1.2 S}` around the centre `z` of the substep, the supremum bound and
the gradient bound of `φ_{z''} - φ_{z₀}` with `e_ov = r^{0.99 δ₁} l^{-1/2} d_ν`.

The two halves are the library `overlap_dual_bound` (duality, `X ≤ C e_ov`) and
`ovSup_overlap_eov` (iteration on the radii, gradient). The Section-8 constants of the second
half are those of the kit `ovSupKit`; the library constants `κ` enter through
`KitConstants.Standing.anti_num`: the standing assumptions for `κ` imply those for every `κ₁`
below it in the numerical order, so the result holds for every `κ` above the fixed `κ₀`.

Hypotheses written out (not hidden in a `def`): the energy bound `e.upd.energy` of the clean
cells with its constant `CE`, the comparison estimate `e.upd.compare` for the test pairs used,
the substep test, the load bound of `e.upd.incoming` (`S ‖f_ν‖_{L̲^{2d}(B_{6S}) } ≤ C₁ l d_ν`)
at both centres, and the cap tests at both centres, so that `φ_z = φ*_z`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlap

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ}

private theorem overlapFinal_f_memLp {p : ConstructionParams d} {kit : Kit d}
    {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (hdat : IsUpdateData p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν < nSub d) (c : Vec d) (r : ℝ) :
    VecMemLp (2 * d : ℕ) (eBall c r) (dat.f ν) := by
  have hsub : eBall c r ⊆ Metric.closedBall c r := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((norm_le_vecEuclideanNorm (x - c)).trans_lt hx).le
  intro i
  exact (hdat.2.1 ν hν.le _ (isCompact_closedBall c r) i).mono_measure
    (Measure.restrict_mono_set _ hsub)

open Classical in
/-- **`e.upd.overlap`, complete** (Section 11): the supremum bound on `V_{1.8}` and the
gradient bound on `V_{1.5}` of `φ_{z''} - φ_{z₀}`, `e_ov = r^{0.99 δ₁} l^{-1/2} d_ν`.
The constant `Cov` depends on `d`, `κ`, `C₁` (the load constant) and `CE` (the energy constant)
only; the test-pair constant `Ctp` of the comparison hypothesis depends on `d` and `κ`. -/
theorem overlap_final (hd : 3 ≤ d) :
    ∃ κ₀ : KitConstants d, ∀ κ : KitConstants d, κ₀.NumLE κ → ∀ C₁ CE : ℝ, 0 < C₁ → 0 ≤ CE →
    ∃ Ctp Cov : ℝ, 0 ≤ Cov ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
        (Pm : Set (Vec d)) (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      kit.partition = κ.partition → LiftSpec κ p kit.lift → κ.Standing p →
      IsAdmissibleHierarchy T n st.labels → 1 ≤ Λ → Λ ≤ 1 + K.c0 → InRealizationSpace Λ ω →
      |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm → st.fields.IsRepresentative →
      (∀ x, 0 < st.fields.rho x) → (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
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
      ∀ z₀ z'' : Fin d → ℤ,
        latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S →
        ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z₀) (6 * S))
            (dat.f ν) ≤ ENNReal.ofReal (C₁ * substepRatio p n ν * substepD p n ν) →
        ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z'') (6 * S))
            (dat.f ν) ≤ ENNReal.ofReal (C₁ * substepRatio p n ν * substepD p n ν) →
        capTheta p dat n σ Pm st ω ν z₀ = 1 → capTheta p dat n σ Pm st ω ν z'' = 1 →
          eLpNorm (fun x => trialPhi p dat n σ Pm st ω ν z'' x - trialPhi p dat n σ Pm st ω ν z₀ x)
              ⊤ (volume.restrict (eBall (latticePoint z₀) (1.8 * S))) +
            ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.5 * S))
              (vecIndicator (Vext p st.labels) fun x =>
                trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x) ≤
          ENNReal.ofReal (Cov * (p.S.r n ^ (0.99 * p.K.delta1 p.α) *
            substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν)) := by
  obtain ⟨κ₁, hov⟩ := ovSup_overlap_eov hd
  refine ⟨κ₁, fun κ hκ C₁ CE hC₁ hCE => ?_⟩
  obtain ⟨Ctp, CD, hCD, hdual⟩ := UpdateOverlapDual.overlap_dual_bound hd κ hCE
  obtain ⟨Cov, hCov, heov⟩ := hov C₁ CD hC₁ hCD.le
  refine ⟨Ctp, Cov, hCov.le, ?_⟩
  refine ForHierarchyScales.mono (ForHierarchyScales.and hdual heov) ?_
  intro K α T ⟨hdual, heov⟩ E η Λ kit dat n σ Pm st ω p hkitP hLift hStand hH hΛ1 hΛ hω hσ hPm
    hrep hρ hskew hH3 hdat henergy ν hν z S hcmp htest z₀ z'' hz0 hzz hl₀ hl'' hcap₀ hcap''
  have hX := hdual E η Λ kit dat n σ Pm st ω hkitP hLift hStand hH hΛ1 hω hσ hPm hrep hρ hskew
    hdat henergy ν hν z hcmp htest z₀ z'' hz0 hzz
  have hStand₁ : κ₁.Standing p := hStand.anti_num hκ
  obtain ⟨-, h⟩ := heov E η Λ n σ Pm st ω hStand₁ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 ν z₀
    z'' hzz (dat.f ν) (overlapFinal_f_memLp hdat hν _ _) (overlapFinal_f_memLp hdat hν _ _)
    (trialCap_residual_ae_zero_on_holes hdat hν) (dat.phi ν z₀) (dat.dphi ν z₀) (dat.phi ν z'')
    (dat.dphi ν z'') ((hdat.2.2.2.2.1 ν hν).1 z₀).1 ((hdat.2.2.2.2.1 ν hν).1 z'').1 hl₀ hl'' hX
  simp only [trialPhi, trialDPhi, hcap₀, hcap'', one_mul, one_smul]
  have e1 : (9 / 5 : ℝ) * S = 1.8 * S := by norm_num
  have e2 : (3 / 2 : ℝ) * S = 1.5 * S := by norm_num
  rw [e1, e2] at h
  exact h

end IsotropicDrift.UpdateOverlap

end
