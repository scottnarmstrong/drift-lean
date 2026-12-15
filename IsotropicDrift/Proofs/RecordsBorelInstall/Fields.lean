/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Proofs.RecordsBorelInstall.GAll
public import IsotropicDrift.Proofs.RecordsBorelInstall.HAddAll
public import IsotropicDrift.Proofs.RecordsBorelInstall.NextFields
public import IsotropicDrift.Proofs.RecordsBorelInstall.PGroupVersion
public import IsotropicDrift.Proofs.RecordsBorelInstall.CurrentVersion
public import IsotropicDrift.Proofs.RecordsBorelInstall.UpdFields
import IsotropicDrift.Proofs.UpdateMeasurable.DataFields

/-!
# The installed fields of a run have measurable local integrals (Section 13)

For a run and a step `n`, the local integrals `∫_E (ρ_{n+1}, h_{n+1})` over bounded Borel sets are
`F_{m_{n+1}}(ℝ^d)`-measurable functions of the realization, from

* the update at step `n` being a local field pair (`p.update`(a));
* a measurable listing of the groups admitted at step `n`, locally finite;
* joint measurability of the quotient distance `dist_n`, of `𝒲_6`, `𝒲_7` as ball configurations and
  of the cutoffs `θ_γ`;
* measurable versions of the unit solutions `u_γ`, `∇u_γ` of `l.unit` on `W_γ` (Section 13).

Everything else — the product `g_all`, the sum `h^add_all` (locally finite, over the listing), the
primitives `𝐏_γ` (Borel clause of `p.sweep`(iv)), the current `𝐉_γ` and the identification with
the installed pair a.e. (`d.install`) — is proved in this directory.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open IsotropicDrift.Proofs.UpdateMeasurable

namespace IsotropicDrift.Proofs.RecordsBorelInstall

variable {d : ℕ}

/-- The history of the step `n` of a run at a realization of the realization space. -/
abbrev recInstCtx (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (ω : RealSpace d p.Lam) : RepairCtx d :=
  RepairCtx.ofRun p (good p kit run) run ω.1

/-- **The installed pair of a run has measurable local integrals.** -/
theorem recInst_measurable_integral_installed {κ : KitConstants d} {p : ConstructionParams d}
    {kit : Kit d} (hp : κ.Standing p) (hkit : SweepSpec κ p kit.sweepQ kit.sweepTheta)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hrun : IsRunUpTo p kit P X run (n + 1)) (hd : 0 < d) (hΛ : 1 ≤ p.Lam)
    (hupd : IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n))
    {I : Type} [Countable I] (ℓ : I → RealSpace d p.Lam → GroupBall d)
    (S : RealSpace d p.Lam → Set I)
    (hℓc : ∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).center)
    (hℓr : ∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).radius)
    (hS : ∀ i, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ] {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => ℓ i ω) (S ω))
    (himg : ∀ ω : RealSpace d p.Lam, (fun i => ℓ i ω) '' S ω = (recInstCtx p kit run ω).admitted n)
    (hfin : ∀ (ω : RealSpace d p.Lam) k,
      (windowIdx S (fun i ω => repairBall (ℓ i ω)) (recInstWindow d k) ω).Finite)
    (hdist : Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] fun q :
      RealSpace d p.Lam × Vec d × Vec d => distN p (run.state n q.1.1).labels q.2.1 q.2.2)
    (hUs : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, ballsSigma] fun ω =>
      dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩)
    (hVs : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, ballsSigma] fun ω =>
      dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩)
    (hpair : ∀ (ω : RealSpace d p.Lam) i, i ∈ S ω → IsIncreasingPairBalls p n
      (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩))
    (hθ : ∀ i, ∃ Θ : RealSpace d p.Lam × Vec d → ℝ,
      Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] Θ ∧ ∀ ω, i ∈ S ω →
        ∀ᵐ x ∂(volume : Measure (Vec d)), Θ (ω, x) = (recInstCtx p kit run ω).theta n (ℓ i ω) x)
    (hin : ∀ (ω : RealSpace d p.Lam) i, i ∈ S ω → ∀ w : InstallWitness d,
      (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
      SweepInput (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩)
        (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩) (ℓ i ω).center
        (1.50 * (ℓ i ω).radius) (.inward (1.8 * (ℓ i ω).radius))
        (activeUnion (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩)
          (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩)
          (ℓ i ω).center (1.50 * (ℓ i ω).radius) (.inward (1.8 * (ℓ i ω).radius))
          ((recInstCtx p kit run ω).current n (ℓ i ω) w))
        ((recInstCtx p kit run ω).current n (ℓ i ω) w))
    (hU : ∀ i, ∃ U : RealSpace d p.Lam × Vec d → ℝ,
      Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] U ∧
      ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x)
    (hDU : ∀ i, ∃ DU : RealSpace d p.Lam × Vec d → Vec d,
      Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] DU ∧
      ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x)
    (E : Set (Vec d)) (o : Option (Fin d × Fin d)) :
    Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
      fun ω : RealSpace d p.Lam => ∫ x in E, (run.state (n + 1) ω.1).fields.values x o := by
  let _ : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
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
    recInst_measVecField_upd_drho hupd le_rfl hrep hid hd
  have hdh : ∀ i j, MeasVecField fun (ω : RealSpace d p.Lam) x =>
      ((recInstCtx p kit run ω).upd n).dh i j x :=
    fun i j => recInst_measVecField_upd_dh hupd le_rfl hrep hid hd i j
  have ha : MeasMatField fun (ω : RealSpace d p.Lam) x => (recInstCtx p kit run ω).ω.a x :=
    measMatField_realSpace_a hΛ hid
  have hb : MeasVecField fun (ω : RealSpace d p.Lam) x =>
      (recInstCtx p kit run ω).ω.b ((recInstCtx p kit run ω).p.S.m (n + 1)) x :=
    measVecField_realSpace_b hid le_rfl
  have hA := recInst_hasMeasVersion_aNew n (recInstCtx p kit run) ha hρ hh
  have hE := recInst_hasMeasVersion_eNew n (recInstCtx p kit run) ha hb hρ hdρ hdh
  have hnext : ∀ ω : RealSpace d p.Lam,
      (recInstCtx p kit run ω).InstallRel kit n (run.state (n + 1) ω.1).fields := fun ω =>
    (hrun.step n (Nat.lt_succ_self n) ω.1 ω.2).2.2.2
  have hG := exists_measurable_gAll n (recInstCtx p kit run) ℓ S hℓc hℓr hS hinj himg hfin hdist hU
  have hex : ∀ (ω : RealSpace d p.Lam) i, i ∈ S ω →
      ∃ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w := by
    intro ω i hi
    obtain ⟨-, w, hw, -⟩ := hnext ω
    exact ⟨w (ℓ i ω), hw _ (by rw [← himg ω]; exact ⟨i, hi, rfl⟩)⟩
  have hP : ∀ i, ∃ P : RealSpace d p.Lam × Vec d → Mat d, Measurable P ∧ ∀ ω, i ∈ S ω →
      ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (eBall (ℓ i ω).center (1.50 * (ℓ i ω).radius))),
          P (ω, x) = (recInstCtx p kit run ω).pGroup kit n (ℓ i ω) w x := by
    intro i
    obtain ⟨J', hJm, hJw⟩ := recInst_exists_measurable_current n (recInstCtx p kit run) ℓ S i hA hE
      (hθ i) (hU i) (hDU i)
    exact exists_measurable_pGroup_version kit hp hkit n (recInstCtx p kit run) (fun ω => rfl)
      ℓ S i (hℓc i) (hℓr i) (hS i) hUs hVs (fun ω hi => hpair ω i hi) (fun ω hi => hex ω i hi)
      (fun ω hi w hw => hin ω i hi w hw) J' hJm hJw
  have hH := exists_measurable_hAddAll kit n (recInstCtx p kit run) ℓ S hℓc hℓr hS hinj himg hfin
    hdist hP
  exact measurable_integral_installed kit n (recInstCtx p kit run)
    (fun ω => (run.state (n + 1) ω.1).fields) hnext hG hH hρ.hasMeasVersion
    (HasMeasVersion.matrix_iff.2 fun i j => (hh i j).hasMeasVersion) E o


end IsotropicDrift.Proofs.RecordsBorelInstall

end
