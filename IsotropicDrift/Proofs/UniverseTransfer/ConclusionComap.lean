/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UniverseTransfer.Conclusion
public import IsotropicDrift.Proofs.UniverseTransfer.HypothesesAE
public import IsotropicDrift.Proofs.UniverseTransfer.Covariant
public import IsotropicDrift.Proofs.UniverseTransfer.Moments
public import IsotropicDrift.Proofs.UniverseTransfer.DriftCongr

/-!
# Pulling the conclusion of the structure theorem back along `π : Ω → Ω₁`

If the conclusion holds on `(Ω₁, P.map π, a₁, bs₁, b₁)` with `b₁ = driftOn hsurj b`, it holds on
`(Ω, P, a, bs, b)`: the data are composed with `π`, covariance, joint stationarity, tails and
moments are pulled back, and the almost-sure clauses use `b ω =ᵐ b₁ (π ω)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.UniverseTransfer

open IsotropicDrift.Construction

variable {d : ℕ} {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {π : Ω → Ω₁}
  {P : Measure Ω} {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
  {a₁ : Ω₁ → PDE.Vec d → PDE.Mat d} {bs₁ : ℕ → Ω₁ → PDE.Vec d → PDE.Vec d}

private theorem tail_comp (hπ : Measurable π) {X : Ω₁ → ℝ} (hX : Measurable X) (R : ℝ) :
    P {ω | R < X (π ω)} = (P.map π) {ω₁ | R < X ω₁} :=
  (Measure.map_apply hπ (measurableSet_lt measurable_const hX)).symm

/-- **Pullback of the conclusion.** -/
theorem structureConclusion_comap {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {C c C₀ : ℝ} (hd : 1 ≤ d) (hπ : Measurable π)
    (hsurj : Function.Surjective π) (ha : ∀ ω, a₁ (π ω) = a ω)
    (hb : ∀ m ω, bs₁ m (π ω) = bs m ω) (h₁ : IsRandomEnvironment a₁ bs₁)
    {Z : Set Ω} {Z' : Set Ω₁} (hZ : Z = π ⁻¹' Z') (hP : P Z = 0)
    {b : Ω → PDE.Vec d → PDE.Vec d}
    (hgood : ∀ ω, ω ∉ Z → AEStronglyMeasurable (b ω) volume ∧ ∀ R : ℝ,
      Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (bs m ω x - b ω x)) (2 * d : ℕ)
        (volume.restrict (cube 0 R))) atTop (𝓝 0))
    (h : StructureConclusion S C c C₀ (P.map π) a₁ bs₁ (driftOn hsurj b)) :
    StructureConclusion S C c C₀ P a bs b := by
  have hbae : ∀ᵐ ω ∂P, b ω =ᵐ[volume] driftOn hsurj b (π ω) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hP] with ω hω
    exact driftLimit_ae_eq hd hsurj hb hZ hgood hω
  unfold StructureConclusion at h ⊢
  obtain ⟨ρbar, ahom, h1, h2, h3, h4, Xbd, X, hXbd, hX, hXX, htail, σ, ρ, Dρ, hh, Dh, H, hstage,
    hi, hii, hiii, ρinv, Dρinv, hρinvm, hρinvcov, hjs, hae, hint, hdm⟩ := h
  have hm1 : ∀ n, Measurable (Function.uncurry fun ω x => ρ n (π ω) x) := fun n =>
    (hstage n).1.comp (hπ.prodMap measurable_id)
  refine ⟨ρbar, ahom, h1, h2, h3, h4, fun ω => Xbd (π ω), fun ω => X (π ω), hXbd.comp hπ,
    hX.comp hπ, fun ω => hXX (π ω), ?_, σ, fun n ω => ρ n (π ω), fun n ω => Dρ n (π ω),
    fun n ω => hh n (π ω), fun n ω => Dh n (π ω), fun n ω => H n (π ω), ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨t1, t2⟩ := htail R hR
    exact ⟨by rw [tail_comp hπ hXbd]; exact t1, by rw [tail_comp hπ hX]; exact t2⟩
  · intro n
    obtain ⟨m1, m2, c1, c2, c3, st⟩ := hstage n
    exact ⟨hm1 n, m2.comp (hπ.prodMap measurable_id), isCovariantField_comp ha hb c1,
      isCovariantField_comp ha hb c2, isCovariantHierarchy_comp ha hb c3, fun ω => st (π ω)⟩
  · intro n
    obtain ⟨i1, i2⟩ := hi n
    have hc : ∀ᵐ ω₁ ∂(P.map π), Continuous (ρ n ω₁) ∧ ∀ x, 0 < ρ n ω₁ x :=
      Filter.Eventually.of_forall fun ω₁ =>
        ⟨((hstage n).2.2.2.2.2 ω₁).2.2.1, ((hstage n).2.2.2.2.2 ω₁).2.2.2.1⟩
    refine ⟨?_, ?_⟩
    · rw [densityMoment_comp hπ (hstage n).1 hc]
      exact i1
    · rw [lintegral_cube_comp hπ (hstage n).1]
      exact i2
  · filter_upwards [ae_of_ae_map hπ.aemeasurable hii, hbae] with ω h1 h2 m hm hXm
    have h3 := h1 m hm hXm
    rw [ha ω] at h3
    exact structureBoundsAt_congr_drift h2.symm h3
  · filter_upwards [ae_of_ae_map hπ.aemeasurable hiii, hbae] with ω h1 h2 m hm hXm
    have h3 := h1 m hm hXm
    rw [ha ω] at h3
    exact structureSourceBoundsAt_congr_drift h2.symm h3
  · refine ⟨fun ω => ρinv (π ω), fun ω => Dρinv (π ω), hρinvm.comp (hπ.prodMap measurable_id),
      isCovariantField_comp ha hb hρinvcov, ?_, ?_, ?_, ?_⟩
    · have hF : ∀ i, Measurable (Function.uncurry (Sum.elim (fun n : ℕ => ρ n)
          (Sum.elim (fun (q : ℕ × Fin d × Fin d) ω x => hh q.1 ω x q.2.1 q.2.2)
            (fun _ : Unit => ρinv)) i)) := by
        intro i
        rcases i with n | q | u
        · exact (hstage n).1
        · exact (measurable_pi_apply q.2.2).comp
            ((measurable_pi_apply q.2.1).comp (hstage q.1).2.1)
        · exact hρinvm
      have := isJointlyStationary_comp (P := P) hπ ha hb h₁ hF hjs
      convert this using 1
      funext i ω
      rcases i with n | q | u <;> rfl
    · filter_upwards [ae_of_ae_map hπ.aemeasurable hae, hbae] with ω h1 h2
      obtain ⟨t1, t2, t3, t4, t5⟩ := h1
      refine ⟨t1, t2, t3, t4, fun φ => ?_⟩
      obtain ⟨i1, i2⟩ := t5 φ
      have hfun : (fun x => PDE.vecDot
          (PDE.matVecMul (a ω x).transpose (Dρinv (π ω) x) + ρinv (π ω) x • b ω x)
          (fun i => φ.partialDeriv i x)) =ᵐ[volume] (fun x => PDE.vecDot
          (PDE.matVecMul (a₁ (π ω) x).transpose (Dρinv (π ω) x) +
            ρinv (π ω) x • driftOn hsurj b (π ω) x) (fun i => φ.partialDeriv i x)) := by
        filter_upwards [h2] with x hx
        rw [ha ω, hx]
      exact ⟨(integrable_congr hfun).2 i1, by rw [integral_congr_ae hfun]; exact i2⟩
    · rw [lintegral_cube_comp hπ hρinvm]
      exact hint
    · have hc : ∀ᵐ ω₁ ∂(P.map π), Continuous (ρinv ω₁) ∧ ∀ x, 0 < ρinv ω₁ x := by
        filter_upwards [hae] with ω₁ hω₁
        exact ⟨hω₁.2.1, hω₁.2.2.1⟩
      rw [densityMoment_comp hπ hρinvm hc]
      exact hdm

end IsotropicDrift.UniverseTransfer

end
