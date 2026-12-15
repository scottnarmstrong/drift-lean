/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.RecordsBorelInstall.SweepVersion
public import IsotropicDrift.Proofs.RecordsBorelInstall.PGroupCongr
public import IsotropicDrift.Proofs.RecordsBorelInstall.Windows

/-!
# The skew primitive `𝐏_γ` of the admitted groups has a measurable version (Section 13)

Along a measurable listing `ℓ i ω` of the admitted groups, with measurable ball configurations
`𝒲_6`, `𝒲_7` of the dilated balls and a jointly measurable representative `J'` of the currents
`𝐉_γ` on `B_{1.8 R}(x_γ)`, the primitives `𝐏_γ = kit.sweepTheta(…, 𝐉_γ)` have a jointly measurable
version on `B_{1.50 R}(x_γ)` valid for every witness.  The inputs `SweepInput` of the sweeps are
the library `installation_sweep_input`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ}

/-- A measurable function on a measurable subset extends to a measurable function on the whole
space. -/
theorem recInst_exists_measurable_extend {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {T : Set Ω} (hT : MeasurableSet T) (G : T × α → β) (hG : Measurable G)
    (b : β) : ∃ P : Ω × α → β, Measurable P ∧ ∀ (ω : Ω) (h : ω ∈ T) (x : α), P (ω, x) = G (⟨ω, h⟩, x) := by
  classical
  refine ⟨fun q => if h : q.1 ∈ T then G (⟨q.1, h⟩, q.2) else b, ?_, fun ω h x => by simp [h]⟩
  refine Measurable.dite (s := {q : Ω × α | q.1 ∈ T}) (f := fun q => G (⟨q.1.1, q.2⟩, q.1.2))
    (g := fun _ => b) ?_ measurable_const (measurable_fst hT)
  exact hG.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
    (measurable_snd.comp measurable_subtype_coe))

/-- **A jointly measurable version of `𝐏_γ`** on `B_{1.50 R}(x_γ)` along a measurable listing. -/
theorem exists_measurable_pGroup_version {κ : KitConstants d} {p : ConstructionParams d}
    (kit : Kit d) (hp : κ.Standing p) (hkit : SweepSpec κ p kit.sweepQ kit.sweepTheta) (n : ℕ)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (c : Ω → RepairCtx d) (hcp : ∀ ω, (c ω).p = p)
    {I : Type*} (ℓ : I → Ω → GroupBall d) (S : Ω → Set I) (i : I)
    (hℓc : Measurable fun ω => (ℓ i ω).center) (hℓr : Measurable fun ω => (ℓ i ω).radius)
    (hS : MeasurableSet {ω | i ∈ S ω})
    (hUs : Measurable[mΩ, ballsSigma] fun ω =>
      dilatedBalls p n ((c ω).nextLabels n) ⟨6, by decide⟩)
    (hVs : Measurable[mΩ, ballsSigma] fun ω =>
      dilatedBalls p n ((c ω).nextLabels n) ⟨7, by decide⟩)
    (hpair : ∀ ω, i ∈ S ω → IsIncreasingPairBalls p n
      (dilatedBalls p n ((c ω).nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls p n ((c ω).nextLabels n) ⟨7, by decide⟩))
    (hex : ∀ ω, i ∈ S ω → ∃ w : InstallWitness d, (c ω).IsWitness n (ℓ i ω) w)
    (hin : ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (c ω).IsWitness n (ℓ i ω) w →
      SweepInput (dilatedBalls p n ((c ω).nextLabels n) ⟨6, by decide⟩)
        (dilatedBalls p n ((c ω).nextLabels n) ⟨7, by decide⟩) (ℓ i ω).center
        (1.50 * (ℓ i ω).radius) (.inward (1.8 * (ℓ i ω).radius))
        (activeUnion (dilatedBalls p n ((c ω).nextLabels n) ⟨6, by decide⟩)
          (dilatedBalls p n ((c ω).nextLabels n) ⟨7, by decide⟩) (ℓ i ω).center
          (1.50 * (ℓ i ω).radius) (.inward (1.8 * (ℓ i ω).radius)) ((c ω).current n (ℓ i ω) w))
        ((c ω).current n (ℓ i ω) w))
    (J' : Ω × Vec d → Vec d) (hJm : Measurable J')
    (hJw : ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (c ω).IsWitness n (ℓ i ω) w →
      (c ω).current n (ℓ i ω) w =ᵐ[volume.restrict (eBall (ℓ i ω).center (1.8 * (ℓ i ω).radius))]
        fun x => J' (ω, x)) :
    ∃ P : Ω × Vec d → Mat d, Measurable P ∧ ∀ ω, i ∈ S ω →
      ∀ w : InstallWitness d, (c ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (eBall (ℓ i ω).center (1.50 * (ℓ i ω).radius))),
          P (ω, x) = (c ω).pGroup kit n (ℓ i ω) w x := by
  let T : Set Ω := {ω | i ∈ S ω}
  have hmc : Measurable (Subtype.val : T → Ω) := measurable_subtype_coe
  have hJ : ∀ E : Set (Vec d), MeasurableSet E → Bornology.IsBounded E → ∀ k : Fin d,
      Measurable fun ω : T => ∫ x in E, J' (ω.1, x) k := by
    intro E _ _ k
    have h1 : Measurable fun q : Ω × Vec d => J' q k := (measurable_pi_apply k).comp hJm
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict E)).measurable.comp hmc
  have hadm : ∀ ω : T, IsIncreasingPairBalls p n
      (dilatedBalls p n ((c ω.1).nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls p n ((c ω.1).nextLabels n) ⟨7, by decide⟩) ∧
      SweepInput (dilatedBalls p n ((c ω.1).nextLabels n) ⟨6, by decide⟩)
        (dilatedBalls p n ((c ω.1).nextLabels n) ⟨7, by decide⟩) (ℓ i ω.1).center
        (1.50 * (ℓ i ω.1).radius) (.inward (1.8 * (ℓ i ω.1).radius))
        (activeUnion (dilatedBalls p n ((c ω.1).nextLabels n) ⟨6, by decide⟩)
          (dilatedBalls p n ((c ω.1).nextLabels n) ⟨7, by decide⟩) (ℓ i ω.1).center
          (1.50 * (ℓ i ω.1).radius) (.inward (1.8 * (ℓ i ω.1).radius)) (fun x => J' (ω.1, x)))
        (fun x => J' (ω.1, x)) := by
    intro ω
    obtain ⟨w, hw⟩ := hex ω.1 ω.2
    exact ⟨hpair ω.1 ω.2, recInst_sweepInput_inward_congr (hin ω.1 ω.2 w hw) (hJw ω.1 ω.2 w hw)⟩
  obtain ⟨P', hP'm, hP'⟩ := exists_measurable_sweepTheta_version hp hkit n
    (fun ω : T => dilatedBalls p n ((c ω.1).nextLabels n) ⟨6, by decide⟩)
    (fun ω : T => dilatedBalls p n ((c ω.1).nextLabels n) ⟨7, by decide⟩)
    (hUs.comp hmc) (hVs.comp hmc) (fun ω : T => (ℓ i ω.1).center) (hℓc.comp hmc)
    (fun ω : T => 1.50 * (ℓ i ω.1).radius) ((hℓr.comp hmc).const_mul _)
    (fun ω : T => 1.8 * (ℓ i ω.1).radius) ((hℓr.comp hmc).const_mul _)
    (fun ω : T => fun x => J' (ω.1, x)) hJ hadm
  obtain ⟨P, hPm, hP⟩ := recInst_exists_measurable_extend hS P' hP'm 0
  refine ⟨P, hPm, fun ω hω w hw => ?_⟩
  have h1 := recInst_pGroup_ae_eq_datum (c ω) kit n (ℓ i ω) w (κ := κ) (by rw [hcp ω]; exact hp)
    (by rw [hcp ω]; exact hkit) (by rw [hcp ω]; exact hpair ω hω)
    (by rw [hcp ω]; exact hin ω hω w hw) (fun x => J' (ω, x)) (hJw ω hω w hw)
  rw [hcp ω] at h1
  have h2 := hP' ⟨ω, hω⟩
  have h3 : ∀ᵐ x ∂(volume.restrict (eBall (ℓ i ω).center (1.50 * (ℓ i ω).radius))),
      P (ω, x) = P' (⟨ω, hω⟩, x) := Filter.Eventually.of_forall fun x => hP ω hω x
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx3, hx2, hx1]

end IsotropicDrift.Proofs.RecordsBorelInstall

end
