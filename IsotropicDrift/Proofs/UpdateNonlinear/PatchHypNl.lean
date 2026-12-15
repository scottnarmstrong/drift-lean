/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.NlW1
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Realization
import IsotropicDrift.Proofs.UpdateSolve.Gauged
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Sobolev.W1p.Basic
import PDEFoundation.Ambient.EllipticNormalization

/-!
# The premises of `l.patch` at a hole, for a generation pair `(ρ_g, h_g)` (Section 11)

`patchHyp_of_nl`: `PatchHyp` for continuous `(ρ, h)` with `ρ > 0`, `h` skew, locally bounded with
gradients in `L^{2d}_loc` (`NlW1`), the floor `ρ ≥ (2C)⁻¹ r^{-δ₁}` on `D`, and
`|ρ a - h - Id| ≤ 2 c_eff` on `B_{1.8 r_D}(x_D) ∖ 𝒲_tr`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

theorem nlMemLp_of_continuous {B : Set (Vec d)} (hBm : MeasurableSet B)
    (hBb : Bornology.IsBounded B)
    {q : ℝ≥0∞} {f : Vec d → ℝ} (hf : Continuous f) : MemLp f q (volume.restrict B) := by
  have hfin : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hBb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hBm).mpr (Filter.Eventually.of_forall fun x hx => hC x (subset_closure hx)))

private theorem nl_memLp_restrict {B : Set (Vec d)} (hBb : Bornology.IsBounded B) {q : ℝ≥0∞}
    {f : Vec d → ℝ} (hf : MemLpLocOn univ q f) : MemLp f q (volume.restrict B) := by
  have h := hf (closure B) hBb.isCompact_closure (subset_univ _)
  exact h.mono_measure (Measure.restrict_mono_set _ subset_closure)

theorem nlIsBounded_eBall (c : Vec d) {r : ℝ} (hr : 0 < r) : Bornology.IsBounded (eBall c r) :=
  (Foundations.HarnackCore.eBall_closure_compact c hr).isBounded.subset subset_closure

/-- A locally bounded `W^{1,2d}_loc` function is `W^{1,2d}` on a bounded open set. -/
theorem nlW1_to_w1pFunction {B : Set (Vec d)} (hBo : IsOpen B) (hBb : Bornology.IsBounded B)
    {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d} (hρ : NlW1 ρ Dρ) (hρc : Continuous ρ) :
    ∃ u : W1pFunction B (2 * d : ℕ), u.toFun = ρ ∧ u.grad = Dρ := by
  refine ⟨⟨ρ, Dρ, nlMemLp_of_continuous hBo.measurableSet hBb hρc,
    fun i => nl_memLp_restrict hBb (hρ.2 i), hρ.1.1.weak.restrict hBo (Set.subset_univ _)⟩, rfl, rfl⟩

theorem nlW1_to_isW1pMat {B : Set (Vec d)} (hBo : IsOpen B) (hBb : Bornology.IsBounded B)
    {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d} (hhc : Continuous h)
    (hh : ∀ i j, NlW1 (fun x => h x i j) (Dh i j)) : IsW1pMat (2 * d : ℕ) B h Dh :=
  ⟨fun i j => nlMemLp_of_continuous hBo.measurableSet hBb (hhc.matrix_elem i j),
    fun i j => (hh i j).1.1.weak.restrict hBo (Set.subset_univ _),
    fun i j k => nl_memLp_restrict hBb ((hh i j).2 k)⟩

/-- Qualitative bound and coercivity of `ρ a - h` for continuous `ρ > 0` and continuous skew `h`. -/
theorem nl_coeff_bounded_coercive {B : Set (Vec d)} (hBo : IsOpen B)
    (hBb : Bornology.IsBounded B) {Λ : ℝ} {ω : Realization d} (hω : InRealizationSpace Λ ω)
    (hΛ : 1 ≤ Λ) {ρ : Vec d → ℝ} {h : Vec d → Mat d} (hρc : Continuous ρ)
    (hhc : Continuous h) (hρ : ∀ x, 0 < ρ x) (hskew : ∀ x, (h x).transpose = -h x) :
    (∃ M : ℝ, ∀ᵐ x ∂volume.restrict B, OpNormLe (gaugedCoeff ω.a ρ h x) M) ∧
    ∃ μ : ℝ, 0 < μ ∧ ∀ᵐ x ∂volume.restrict B, ∀ ξ : Vec d,
      μ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (gaugedCoeff ω.a ρ h x)) ξ) := by
  have hK := hBb.isCompact_closure
  obtain ⟨Ci, hCi⟩ := hK.exists_bound_of_continuousOn
    (hρc.inv₀ fun x => (hρ x).ne').continuousOn
  obtain ⟨Cr, hCr⟩ := hK.exists_bound_of_continuousOn hρc.continuousOn
  obtain ⟨Ch, hCh0, hCh⟩ := exists_opNormLe_of_continuous hK hhc
  have hCr' : ∀ y ∈ closure B, ρ y ≤ max Cr 0 := fun y hy => by
    have := hCr y hy
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hC1 : 0 < max Ci 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hρlow : ∀ y ∈ closure B, (max Ci 1)⁻¹ ≤ ρ y := fun y hy => by
    rw [inv_le_comm₀ hC1 (hρ y)]
    have := hCi y hy
    simp only [Pi.inv_apply, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hell : ∀ᵐ x ∂volume.restrict B, IsEllipticMatrix 1 Λ (ω.a x) :=
    ae_restrict_of_ae (hω.ae_isEllipticMatrix hΛ)
  refine ⟨⟨max Cr 0 * Λ + Ch, ?_⟩, ⟨(max Ci 1)⁻¹, inv_pos.mpr hC1, ?_⟩⟩
  · filter_upwards [hell, ae_restrict_mem hBo.measurableSet] with x ha hx
    have hx' := subset_closure hx
    refine (gauged_opNormLe (hρ x) ha (hCh x hx')).mono ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hCr' x hx') hΛ0.le) _
  · filter_upwards [hell, ae_restrict_mem hBo.measurableSet] with x ha hx ξ
    have hx' := subset_closure hx
    rw [vecDot_symmPart_matVecMul]
    refine le_trans ?_ (gauged_coercive (hρ x) (by
      have := ha.coercive ξ
      rwa [one_mul] at this) (hskew x))
    exact mul_le_mul_of_nonneg_right (hρlow x hx') (vecNormSq_nonneg ξ)

/-- **The premises of `l.patch` at a hole `D`** for a generation pair `(ρ, h)`. -/
theorem patchHyp_of_nl {p : ConstructionParams d} {C : ℝ} {n tr : ℕ}
    {H : Set (Label d)} {D : Hole d} {ω : Realization d} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
    {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hR : 0 < D.rootRadius) (hρc : Continuous ρ) (hρ : ∀ x, 0 < ρ x) (hρw : NlW1 ρ Dρ)
    (hhc : Continuous h) (hskew : ∀ x, IsSkew (h x)) (hhw : ∀ i j, NlW1 (fun x => h x i j) (Dh i j))
    (hfloor : ∀ᵐ x ∂(volume.restrict D.carrier : Measure (Vec d)),
      (2 * C)⁻¹ * p.S.r n ^ (-(p.K.delta1 p.α)) ≤ ρ x)
    (hclose : ∀ᵐ x ∂(volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \
        ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩)) : Measure (Vec d)),
      OpNormLe (gaugedCoeff ω.a ρ h x - 1) (2 * p.K.cEff)) :
    PatchHyp p C n H tr D ω.a ρ Dρ h Dh := by
  have hBo : IsOpen (eBall D.rootCenter (1.8 * D.rootRadius)) :=
    Foundations.HarnackCore.isOpen_eBall _ (by linarith only [hR])
  have hBb : Bornology.IsBounded (eBall D.rootCenter (1.8 * D.rootRadius)) :=
    (Foundations.HarnackCore.eBall_closure_compact D.rootCenter
      (by linarith only [hR] : 0 < 1.8 * D.rootRadius)).isBounded.subset subset_closure
  obtain ⟨hM, hμ⟩ := nl_coeff_bounded_coercive hBo hBb hω hΛ1 hρc hhc hρ hskew
  unfold PatchHyp
  dsimp only
  refine ⟨hω.1.mono_measure Measure.restrict_le_self, ?_, nlW1_to_w1pFunction hBo hBb hρw hρc,
    hρc, hρ, nlW1_to_isW1pMat hBo hBb hhc hhw, hskew, hM, hμ, ?_, hclose⟩
  · refine ae_restrict_of_ae (hω.2.1.mono fun x hx ξ => ⟨(hx ξ).1, ?_⟩)
    refine le_trans ?_ (hx ξ).2
    have hΛpos : 0 < p.Lam := lt_of_lt_of_le one_pos hΛ1
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hΛpos hΛ) (vecNormSq_nonneg ξ)
  · filter_upwards [ae_restrict_of_ae (hω.ae_isEllipticMatrix hΛ1), hfloor] with x ha hx ξ
    rw [vecDot_symmPart_matVecMul]
    refine le_trans ?_ (gauged_coercive (hρ x) (by
      have := ha.coercive ξ
      rwa [one_mul] at this) (hskew x))
    exact mul_le_mul_of_nonneg_right hx (vecNormSq_nonneg ξ)

end IsotropicDrift.Construction

end
