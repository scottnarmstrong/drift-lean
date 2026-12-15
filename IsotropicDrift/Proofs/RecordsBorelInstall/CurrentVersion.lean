/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Foundations.MeasFields.Weak
public import IsotropicDrift.Construction.RepairBasics

/-!
# The gauged coefficient, the incoming residual and the current have measurable versions
(Section 13)

From the measurable random fields `a`, `b_m` and `(ρ', ∇ρ', h', ∇h')`:

* `a'_t = ρ' a - h'` and `e'_t = aᵗ∇ρ' + ρ' b_m - ∇·h'` have jointly measurable versions;
* given measurable versions of the cutoff `θ_γ` and of the unit solution `(u, ∇u)` on `W_γ`, the
  current `𝐉_γ = (a'_t)ᵗ∇u + u θ_γ e'_t` has a jointly measurable representative `J'` on `W_γ`.
-/

public section

open MeasureTheory Set PDE IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.RecordsBorelInstall

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `a'_t` has a measurable version. -/
theorem recInst_hasMeasVersion_aNew (n : ℕ) (c : Ω → RepairCtx d)
    (ha : MeasMatField fun ω x => (c ω).ω.a x)
    (hρ : MeasField fun ω x => ((c ω).upd n).rho x)
    (hh : MeasMatField fun ω x => ((c ω).upd n).h x) :
    HasMeasVersion volume fun ω x => (c ω).aNew n x :=
  HasMeasVersion.matrix_iff.2 fun i j =>
    (((hρ.hasMeasVersion).mul (ha i j).hasMeasVersion).sub (hh i j).hasMeasVersion).congr
      fun ω => Filter.Eventually.of_forall fun x => by
        simp only [RepairCtx.aNew, gaugedCoeff, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- `e'_t` has a measurable version. -/
theorem recInst_hasMeasVersion_eNew (n : ℕ) (c : Ω → RepairCtx d)
    (ha : MeasMatField fun ω x => (c ω).ω.a x)
    (hb : MeasVecField fun ω x => (c ω).ω.b ((c ω).p.S.m (n + 1)) x)
    (hρ : MeasField fun ω x => ((c ω).upd n).rho x)
    (hdρ : MeasVecField fun ω x => ((c ω).upd n).drho x)
    (hdh : ∀ i j, MeasVecField fun ω x => ((c ω).upd n).dh i j x) :
    HasMeasVersion volume fun ω x => (c ω).eNew n x := by
  have h1 : HasMeasVersion volume fun ω x => matVecMul ((c ω).ω.a x).transpose
      (((c ω).upd n).drho x) :=
    (HasMeasVersion.matrix_transpose (MeasMatField.hasMeasVersion ha)).matVecMul hdρ.hasMeasVersion
  refine HasMeasVersion.pi_iff.2 fun j => ?_
  refine (((HasMeasVersion.pi_iff.1 h1 j).add (hρ.hasMeasVersion.mul (hb j).hasMeasVersion)).sub
    (HasMeasVersion.finsetSum Finset.univ fun i _ => (hdh i j i).hasMeasVersion)).congr
      fun ω => Filter.Eventually.of_forall fun x => ?_
  simp only [RepairCtx.eNew, FieldPair.residual, gaugedDrift]

/-- `B_{1.8 R}(x) ⊆ B_{2 R}(x)`. -/
theorem recInst_eBall_subset_repairBall (z : Vec d) (r : ℝ) :
    eBall z (1.8 * r) ⊆ eBall z (2 * r) := by
  intro x hx
  have h : vecEuclideanNorm (x - z) < 1.8 * r := hx
  have h0 := vecEuclideanNorm_nonneg (x - z)
  change vecEuclideanNorm (x - z) < 2 * r
  linarith only [h, h0]

/-- **A jointly measurable representative of the current `𝐉_γ`** on `B_{1.8 R}(x_γ)`. -/
theorem recInst_exists_measurable_current (n : ℕ) (c : Ω → RepairCtx d) {I : Type*}
    (ℓ : I → Ω → GroupBall d) (S : Ω → Set I) (i : I)
    (hA : HasMeasVersion volume fun ω x => (c ω).aNew n x)
    (hE : HasMeasVersion volume fun ω x => (c ω).eNew n x)
    (hθ : ∃ Θ : Ω × Vec d → ℝ, Measurable Θ ∧ ∀ ω, i ∈ S ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), Θ (ω, x) = (c ω).theta n (ℓ i ω) x)
    (hU : ∃ U : Ω × Vec d → ℝ, Measurable U ∧ ∀ ω, i ∈ S ω → ∀ w : InstallWitness d,
      (c ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x)
    (hDU : ∃ DU : Ω × Vec d → Vec d, Measurable DU ∧ ∀ ω, i ∈ S ω → ∀ w : InstallWitness d,
      (c ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x) :
    ∃ J' : Ω × Vec d → Vec d, Measurable J' ∧ ∀ ω, i ∈ S ω → ∀ w : InstallWitness d,
      (c ω).IsWitness n (ℓ i ω) w →
        (c ω).current n (ℓ i ω) w =ᵐ[volume.restrict (eBall (ℓ i ω).center (1.8 * (ℓ i ω).radius))]
          fun x => J' (ω, x) := by
  obtain ⟨U, hUm, hUw⟩ := hU
  obtain ⟨DU, hDUm, hDUw⟩ := hDU
  obtain ⟨Θ, hΘm, hΘw⟩ := hθ
  have hJf : HasMeasVersion volume fun ω x => matVecMul ((c ω).aNew n x).transpose (DU (ω, x)) +
      (U (ω, x) * Θ (ω, x)) • (c ω).eNew n x := by
    refine HasMeasVersion.pi_iff.2 fun k => ?_
    have h1 := HasMeasVersion.matVecMul (HasMeasVersion.matrix_transpose hA)
      (HasMeasVersion.of_measurable (F := fun ω x => DU (ω, x)) hDUm)
    exact (HasMeasVersion.pi_iff.1 h1 k).add
      ((((HasMeasVersion.of_measurable (F := fun ω x => U (ω, x)) hUm).mul
        (HasMeasVersion.of_measurable (F := fun ω x => Θ (ω, x)) hΘm)).mul
        (HasMeasVersion.pi_iff.1 hE k)))
  obtain ⟨G, hGm, hGF⟩ := hJf
  refine ⟨G, hGm, fun ω hω w hw => ?_⟩
  have hsub : volume.restrict (eBall (ℓ i ω).center (1.8 * (ℓ i ω).radius)) ≤
      volume.restrict (repairBall (ℓ i ω)) :=
    Measure.restrict_mono (recInst_eBall_subset_repairBall _ _) le_rfl
  have h1 : ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x := hUw ω hω w hw
  have h2 : ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x := hDUw ω hω w hw
  have h3 : ∀ᵐ x ∂(volume.restrict (eBall (ℓ i ω).center (1.8 * (ℓ i ω).radius))),
      G (ω, x) = matVecMul ((c ω).aNew n x).transpose (DU (ω, x)) +
        (U (ω, x) * Θ (ω, x)) • (c ω).eNew n x :=
    ae_restrict_of_ae (hGF ω)
  have h4 : ∀ᵐ x ∂(volume.restrict (eBall (ℓ i ω).center (1.8 * (ℓ i ω).radius))),
      Θ (ω, x) = (c ω).theta n (ℓ i ω) x := ae_restrict_of_ae (hΘw ω hω)
  filter_upwards [ae_mono hsub h1, ae_mono hsub h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx3, hx1, hx2, hx4]
  rfl

end IsotropicDrift.Proofs.RecordsBorelInstall

end
