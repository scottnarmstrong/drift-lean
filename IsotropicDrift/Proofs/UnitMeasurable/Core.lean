/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Foundations.MeasFields.Basic
import IsotropicDrift.Foundations.MeasFields.DriftSolutions
import IsotropicDrift.Foundations.MeasFields.Transform
import IsotropicDrift.Foundations.MeasFields.DirichletDomains
import IsotropicDrift.Proofs.UnitMeasurable.Affine
public import IsotropicDrift.Proofs.UnitMeasurable.Data

/-!
# Measurable versions of the unit solution `u_γ` and `∇u_γ` along a listing (Section 13)

Along a measurable listing `ℓ i ω` of the groups admitted at the parameter `ω` (`i ∈ S ω`), with
measurable versions of `a'_t`, `e'_t` and `θ_γ`, the unit solution `u_γ` and its gradient have
jointly measurable versions on `W_γ = B_{2R}(x_γ)`: the problem on the random ball is pulled back
to the unit ball (`Pulled.lean`), solved measurably there (`hasMeasVersion_adjointSol`), and pushed
forward by the inverse of the affine map.
-/

public section

open PDE MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {I : Type*}

omit [MeasurableSpace Ω] in
theorem umCenter_of_mem {ℓ : I → Ω → GroupBall d} {S : Ω → Set I} {i : I} {ω : Ω}
    (hi : i ∈ S ω) : umCenter ℓ S i ω = (ℓ i ω).center := by
  simp [umCenter, hi]

omit [MeasurableSpace Ω] in
theorem umScale_of_mem {ℓ : I → Ω → GroupBall d} {S : Ω → Set I} {i : I} {ω : Ω}
    (hi : i ∈ S ω) : umScale ℓ S i ω = 2 * (ℓ i ω).radius := by
  simp [umScale, hi]

omit [MeasurableSpace Ω] in
theorem repairBall_eq_umBall {ℓ : I → Ω → GroupBall d} {S : Ω → Set I} {i : I} {ω : Ω}
    (hi : i ∈ S ω) :
    repairBall (ℓ i ω) = eBall (umCenter ℓ S i ω) (umScale ℓ S i ω) := by
  rw [umCenter_of_mem hi, umScale_of_mem hi]
  rfl

theorem measurable_umCenter {ℓ : I → Ω → GroupBall d} {S : Ω → Set I} {i : I}
    (hℓc : Measurable fun ω => (ℓ i ω).center) (hS : MeasurableSet {ω | i ∈ S ω}) :
    Measurable (umCenter ℓ S i) := by
  unfold umCenter
  exact Measurable.ite hS hℓc measurable_const

theorem measurable_umScale {ℓ : I → Ω → GroupBall d} {S : Ω → Set I} {i : I}
    (hℓr : Measurable fun ω => (ℓ i ω).radius) (hS : MeasurableSet {ω | i ∈ S ω}) :
    Measurable (umScale ℓ S i) := by
  unfold umScale
  exact Measurable.ite hS (hℓr.const_mul 2) measurable_const

/-- **Measurable versions of the unit solution and its gradient along a listing.** -/
theorem unitMeas_core (hd : 3 ≤ d) (n : ℕ) (c : Ω → RepairCtx d)
    (ℓ : I → Ω → GroupBall d) (S : Ω → Set I) (i : I)
    (hℓc : Measurable fun ω => (ℓ i ω).center) (hℓr : Measurable fun ω => (ℓ i ω).radius)
    (hS : MeasurableSet {ω | i ∈ S ω})
    (hA : HasMeasVersion volume fun ω x => (c ω).aNew n x)
    (hE : HasMeasVersion volume fun ω x => (c ω).eNew n x)
    (hθ : ∃ Θ : Ω × Vec d → ℝ, Measurable Θ ∧ ∀ ω, i ∈ S ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), Θ (ω, x) = (c ω).theta n (ℓ i ω) x)
    (hdata : ∀ ω, i ∈ S ω → 0 < (ℓ i ω).radius ∧
      (∃ w : InstallWitness d, (c ω).IsWitness n (ℓ i ω) w) ∧ ∃ κ M : ℝ, 0 < κ ∧
      AEStronglyMeasurable ((c ω).aNew n) (volume.restrict (repairBall (ℓ i ω))) ∧
      (∀ᵐ x ∂volume.restrict (repairBall (ℓ i ω)), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul ((c ω).aNew n x) ξ) ≤ M * vecEuclideanNorm ξ) ∧
      (∀ᵐ x ∂volume.restrict (repairBall (ℓ i ω)), ∀ ξ : Vec d,
        κ * vecNormSq ξ ≤ vecDot ξ (matVecMul ((c ω).aNew n x) ξ)) ∧
      ∀ k : Fin d, MemLp (fun x => ((c ω).theta n (ℓ i ω) x • (c ω).eNew n x) k) (2 * d : ℕ)
        (volume.restrict (repairBall (ℓ i ω)))) :
    (∃ U : Ω × Vec d → ℝ, Measurable U ∧ ∀ ω, i ∈ S ω → ∀ w : InstallWitness d,
      (c ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x) ∧
    (∃ DU : Ω × Vec d → Vec d, Measurable DU ∧ ∀ ω, i ∈ S ω → ∀ w : InstallWitness d,
      (c ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x) := by
  classical
  have hz := measurable_umCenter hℓc hS
  have hs := measurable_umScale hℓr hS
  have hspos : ∀ ω, 0 < umScale ℓ S i ω := fun ω => umScale_pos fun h => (hdata ω h).1
  have hs0 : ∀ ω, umScale ℓ S i ω ≠ 0 := fun ω => (hspos ω).ne'
  have hSq : MeasurableSet {q : Ω × Vec d | i ∈ S q.1} := measurable_fst hS
  choose κ M U hκ hcB heB htr hsol hid using fun ω =>
    um_exists_solution hd n c ℓ S i ω (hdata ω)
  have hCver : HasMeasVersion (volume.restrict (eBall (0 : Vec d) 1)) (umCoeff n c ℓ S i) := by
    obtain ⟨G, hGm, hG⟩ := hA.comp_affine hz hs hs0
    refine ⟨fun q => if i ∈ S q.1 then G q else 1, Measurable.ite hSq hGm measurable_const,
      fun ω => ?_⟩
    by_cases hi : i ∈ S ω
    · filter_upwards [ae_restrict_of_ae (hG ω)] with y hy
      simp only [hi, ite_true, umCoeff, hy]
      rfl
    · refine Filter.Eventually.of_forall fun y => ?_
      simp [umCoeff, hi]
  obtain ⟨Θ, hΘm, hΘ⟩ := hθ
  have hDver : HasMeasVersion (volume.restrict (eBall (0 : Vec d) 1)) (umDrift n c ℓ S i) := by
    have h1 : HasMeasVersion volume fun ω x => Θ (ω, x) • (c ω).eNew n x :=
      (HasMeasVersion.of_measurable (F := fun ω x => Θ (ω, x)) hΘm).smul hE
    have h2 := (h1.comp_affine hz hs hs0)
    have h3 := (HasMeasVersion.of_param (μ := (volume : Measure (Vec d))) hs).smul h2
    obtain ⟨G, hGm, hG⟩ := h3
    refine ⟨fun q => if i ∈ S q.1 then G q else 0, Measurable.ite hSq hGm measurable_const,
      fun ω => ?_⟩
    by_cases hi : i ∈ S ω
    · have hΘ' : ∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)),
          Θ (ω, affMap (umCenter ℓ S i ω) (umScale ℓ S i ω) y) =
            (c ω).theta n (ℓ i ω) (affMap (umCenter ℓ S i ω) (umScale ℓ S i ω) y) :=
        (ae_affMap_iff (P := fun x => Θ (ω, x) = (c ω).theta n (ℓ i ω) x) (umCenter ℓ S i ω)
          (hspos ω)).2 (ae_restrict_of_ae (hΘ ω hi))
      filter_upwards [ae_restrict_of_ae (hG ω), hΘ'] with y hy hy'
      simp only [hi, ite_true, umDrift, hy]
      rw [← affMap_apply, hy']
    · refine Filter.Eventually.of_forall fun y => ?_
      simp [umDrift, hi]
  obtain ⟨⟨V, hVm, hV⟩, ⟨DV, hDVm, hDV⟩⟩ := hasMeasVersion_adjointSol hd
    (unitMeas_isOpen_eBall (0 : Vec d) 1) (isBounded_eBall (0 : Vec d) 1) hCver hDver U hκ hcB heB
    (fun ω => htr ω) hsol
  let Φ : Ω × Vec d → Ω × Vec d := fun q =>
    (q.1, (umScale ℓ S i q.1)⁻¹ • (q.2 - umCenter ℓ S i q.1))
  have hΦ : Measurable Φ := measurable_fst.prodMk
    (((hs.inv).comp measurable_fst).smul (measurable_snd.sub (hz.comp measurable_fst)))
  have hΦT : ∀ ω y, Φ (ω, affMap (umCenter ℓ S i ω) (umScale ℓ S i ω) y) = (ω, y) := by
    intro ω y
    simp only [Φ, affMap_apply, add_sub_cancel_left, inv_smul_smul₀ (hs0 ω)]
  refine ⟨⟨fun q => V (Φ q), hVm.comp hΦ, fun ω hi w hw => ?_⟩,
    ⟨fun q => (umScale ℓ S i q.1)⁻¹ • DV (Φ q), ((hs.inv).comp measurable_fst).smul
      (hDVm.comp hΦ), fun ω hi w hw => ?_⟩⟩
  · rw [repairBall_eq_umBall hi, ← ae_affMap_iff (P := fun x => V (Φ (ω, x)) = w.u x)
      (umCenter ℓ S i ω) (hspos ω)]
    filter_upwards [hV ω, (hid ω hi w hw).1] with y h1 h2
    rw [hΦT, h1, h2]
  · rw [repairBall_eq_umBall hi, ← ae_affMap_iff
      (P := fun x => (umScale ℓ S i ω)⁻¹ • DV (Φ (ω, x)) = w.du x) (umCenter ℓ S i ω) (hspos ω)]
    filter_upwards [hDV ω, (hid ω hi w hw).2] with y h1 h2
    rw [hΦT, h1, h2, inv_smul_smul₀ (hs0 ω)]

end IsotropicDrift.Proofs.UnitMeasurable

end
