/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.RecordsBorelInstall.Fields
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.UpdateMeasurable.DataFields
import IsotropicDrift.Proofs.UnitMeasurable.Bounds
import IsotropicDrift.Proofs.UnitMeasurable.Core

/-!
# Measurable versions of the unit solution `u_γ`, `∇u_γ` of the run (Section 13)

The two clauses of `h_inputs` of `recInst_h_meas_state_of_inputs` which give jointly measurable
versions `U(ω, x)`, `DU(ω, x)` of `u_γ` and `∇u_γ` on `W_γ = B_{2R}(x_γ)`, along a measurable
listing `ℓ i ω` of the groups admitted at step `n` (`i ∈ S ω`), for every witness of `d.install`.

The listing is an input (as in `h_inputs`), together with a jointly measurable version of the
cutoffs `θ_γ` (`exists_measurable_theta`).  The measurable versions of `a'_t` and `e'_t` come from
the update being a local field pair (the first conjunct of `p.update`(a)); the existence of the
witnesses from the installation relation of the run; the bounds and coercivity of `a'_t` and the
integrability of `θ_γ e'_t` on `W_γ` from `unit_data_of_update_a`.  The problem on `W_γ` is pulled
back to the unit ball by `y ↦ x_γ + 2R y` (`Pulled.lean`), solved there measurably in the
parameter (`hasMeasVersion_adjointSol`), and pushed forward again (`Core.lean`).
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open IsotropicDrift.Proofs.RecordsBorelInstall IsotropicDrift.Proofs.UnitMeasurable

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ}

/-- **Measurable versions of `u_γ` and `∇u_γ`** (Section 13), in the form of the two clauses of
`h_inputs` of `recInst_h_meas_state_of_inputs`. -/
theorem unitMeas_versions (hd : 3 ≤ d)
    (h_update_a :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
        (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
          (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
        (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
            (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
            (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
          let jj' : PDE.Vec d → PDE.Mat d := fun x =>
            (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
          IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
            ((run.upd n ω).dh i j)) ∧
          (∀ x, IsSkew ((run.upd n ω).h x)) ∧
          (∀ x, 0 < χ x) ∧
          (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
            (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
            A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
                |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ {I : Type} (ℓ : I → RealSpace d p.Lam → GroupBall d) (S : RealSpace d p.Lam → Set I),
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).center) →
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).radius) →
      (∀ i, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ] {ω | i ∈ S ω}) →
      (∀ ω : RealSpace d p.Lam, (fun i => ℓ i ω) '' S ω =
        (recInstCtx p kit run ω).admitted n) →
      (∀ i, ∃ Θ : RealSpace d p.Lam × Vec d → ℝ,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] Θ ∧ ∀ ω, i ∈ S ω →
          ∀ᵐ x ∂(volume : Measure (Vec d)),
            Θ (ω, x) = (recInstCtx p kit run ω).theta n (ℓ i ω) x) →
      (∀ i, ∃ U : RealSpace d p.Lam × Vec d → ℝ,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] U ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x) ∧
      (∀ i, ∃ DU : RealSpace d p.Lam × Vec d → Vec d,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] DU ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x) := by
  have hLam := forConstructionsK_of_forParameters (forParameters_lam_le_c0 (d := d))
  have hall := (h_update_a.and (unit_data_of_update_a h_update_a)).and hLam
  refine hall.mono ?_
  rintro p kit Ω _ P X ⟨⟨hua, hdat⟩, hL1, -⟩ run n hrun hI I ℓ S hℓc hℓr hS himg hθ
  let _ : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  have hRunn : IsRunUpTo p kit P X run n := hrun.restrict (Nat.le_succ n)
  have hstep : ∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω :=
    fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1
  have hupd := (hua run n hRunn hI hstep).1
  have hrep : ∀ ω : RealSpace d p.Lam, (run.upd n ω.1).IsRepresentative := fun ω =>
    hrun.upd_representative n (Nat.lt_succ_self n) ω.1
  have hid : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ,
      realSigmaOn p.Lam (p.S.m (n + 1)) univ] (id : RealSpace d p.Lam → RealSpace d p.Lam) :=
    measurable_id
  have hρ : MeasField fun (ω : RealSpace d p.Lam) x => ((recInstCtx p kit run ω).upd n).rho x :=
    recInst_measField_upd_rho hupd le_rfl hrep hid
  have hh : MeasMatField fun (ω : RealSpace d p.Lam) x => ((recInstCtx p kit run ω).upd n).h x :=
    fun i j => recInst_measField_upd_h hupd le_rfl hrep hid i j
  have hdρ : MeasVecField fun (ω : RealSpace d p.Lam) x =>
      ((recInstCtx p kit run ω).upd n).drho x :=
    recInst_measVecField_upd_drho hupd le_rfl hrep hid (by omega)
  have hdh : ∀ i j, MeasVecField fun (ω : RealSpace d p.Lam) x =>
      ((recInstCtx p kit run ω).upd n).dh i j x :=
    fun i j => recInst_measVecField_upd_dh hupd le_rfl hrep hid (by omega) i j
  have ha : MeasMatField fun (ω : RealSpace d p.Lam) x => (recInstCtx p kit run ω).ω.a x :=
    UpdateMeasurable.measMatField_realSpace_a hL1 hid
  have hb : MeasVecField fun (ω : RealSpace d p.Lam) x =>
      (recInstCtx p kit run ω).ω.b ((recInstCtx p kit run ω).p.S.m (n + 1)) x :=
    UpdateMeasurable.measVecField_realSpace_b hid le_rfl
  have hA := recInst_hasMeasVersion_aNew n (recInstCtx p kit run) ha hρ hh
  have hE := recInst_hasMeasVersion_eNew n (recInstCtx p kit run) ha hb hρ hdρ hdh
  have hnext : ∀ ω : RealSpace d p.Lam,
      (recInstCtx p kit run ω).InstallRel kit n (run.state (n + 1) ω.1).fields := fun ω =>
    (hrun.step n (Nat.lt_succ_self n) ω.1 ω.2).2.2.2
  have hmem : ∀ (ω : RealSpace d p.Lam) i, i ∈ S ω →
      ℓ i ω ∈ (recInstCtx p kit run ω).admitted n := fun ω i hi => by
    rw [← himg ω]
    exact ⟨i, hi, rfl⟩
  have hdata : ∀ i, ∀ ω : RealSpace d p.Lam, i ∈ S ω → 0 < (ℓ i ω).radius ∧
      (∃ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w) ∧
      ∃ κ M : ℝ, 0 < κ ∧
      AEStronglyMeasurable ((recInstCtx p kit run ω).aNew n)
        (volume.restrict (repairBall (ℓ i ω))) ∧
      (∀ᵐ x ∂volume.restrict (repairBall (ℓ i ω)), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul ((recInstCtx p kit run ω).aNew n x) ξ) ≤
          M * vecEuclideanNorm ξ) ∧
      (∀ᵐ x ∂volume.restrict (repairBall (ℓ i ω)), ∀ ξ : Vec d,
        κ * vecNormSq ξ ≤ vecDot ξ (matVecMul ((recInstCtx p kit run ω).aNew n x) ξ)) ∧
      ∀ k : Fin d, MemLp (fun x => ((recInstCtx p kit run ω).theta n (ℓ i ω) x •
        (recInstCtx p kit run ω).eNew n x) k) (2 * d : ℕ)
        (volume.restrict (repairBall (ℓ i ω))) := by
    intro i ω hi
    have h9 := (hmem ω i hi).1
    have h8 : 8 ≤ n := by omega
    obtain ⟨-, w, hw, -⟩ := hnext ω
    obtain ⟨hR, rest⟩ := hdat run n h8 hRunn hI hstep ω.1 ω.2 (ℓ i ω) (hmem ω i hi)
    exact ⟨hR, ⟨w (ℓ i ω), hw _ (hmem ω i hi)⟩, rest⟩
  have key := fun i => unitMeas_core hd n (recInstCtx p kit run) ℓ S i (hℓc i) (hℓr i) (hS i)
    hA hE (hθ i) (hdata i)
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

end IsotropicDrift.Proofs.UnitMeasurable

end
