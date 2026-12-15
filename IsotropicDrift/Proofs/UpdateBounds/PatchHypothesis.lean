/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateSolve.Gauged
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Sobolev.W1p.Basic
import PDEFoundation.Ambient.EllipticNormalization
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# The hypotheses of `l.patch` at a selected hole (Section 11)

The data `(a, ρ_n, h_n)` of the linear corrections on a selected hole `D` satisfy `PatchHyp` for
the triple `(𝒲_0, 𝒲_1, 𝒲_2)`: the regularity of the stage fields, the quadratic form of the gauged
coefficient (`σ_𝐜 ≥ ρ_n ≥ r^{-δ₁}` on `D`), and `|𝐜 - Id| ≤ 2 c_eff` off `𝒰_n = 𝒲_0`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem memLp_of_continuousOn_bounded {B : Set (Vec d)} (hBm : MeasurableSet B)
    (hBb : Bornology.IsBounded B)
    {q : ℝ≥0∞} {f : Vec d → ℝ} (hf : Continuous f) : MemLp f q (volume.restrict B) := by
  have hfin : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hBb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hBm).mpr (Filter.Eventually.of_forall fun x hx => hC x (subset_closure hx)))

/-- The stage scalar field is a `W^{1,2d}` function on a bounded open set. -/
theorem stage_rho_w1p {B : Set (Vec d)} (hBo : IsOpen B) (hBb : Bornology.IsBounded B)
    {F : FieldPair d} (hF : F.IsRepresentative) :
    ∃ u : W1pFunction B (2 * d : ℕ), u.toFun = F.rho ∧ u.grad = F.drho := by
  refine ⟨⟨F.rho, F.drho, memLp_of_continuousOn_bounded hBo.measurableSet hBb hF.1,
    fun i => (hF.2.2.2.2 B hBb).1 i, hF.2.2.1.restrict hBo (Set.subset_univ _)⟩, rfl, rfl⟩

/-- The stage skew field is a `W^{1,2d}` matrix field on a bounded open set. -/
theorem stage_h_w1p {B : Set (Vec d)} (hBo : IsOpen B) (hBb : Bornology.IsBounded B)
    {F : FieldPair d} (hF : F.IsRepresentative) : IsW1pMat (2 * d : ℕ) B F.h F.dh :=
  ⟨fun i j => memLp_of_continuousOn_bounded hBo.measurableSet hBb (hF.2.1.matrix_elem i j),
    fun i j => (hF.2.2.2.1 i j).restrict hBo (Set.subset_univ _),
    fun i j k => (hF.2.2.2.2 B hBb).2 i j k⟩

/-- Qualitative bound and coercivity of the gauged coefficient `ρ_n a - h_n` on a bounded set. -/
theorem stage_coeff_bounded_coercive {B : Set (Vec d)} (hBo : IsOpen B)
    (hBb : Bornology.IsBounded B) {Λ : ℝ} {ω : Realization d} (hω : InRealizationSpace Λ ω)
    (hΛ : 1 ≤ Λ) {st : State d} (hρc : Continuous st.fields.rho)
    (hhc : Continuous st.fields.h) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x) :
    (∃ M : ℝ, ∀ᵐ x ∂volume.restrict B, OpNormLe (gaugedCoeff ω.a st.fields.rho st.fields.h x) M) ∧
    ∃ μ : ℝ, 0 < μ ∧ ∀ᵐ x ∂volume.restrict B, ∀ ξ : Vec d,
      μ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart
        (gaugedCoeff ω.a st.fields.rho st.fields.h x)) ξ) := by
  have hK := hBb.isCompact_closure
  obtain ⟨Ci, hCi⟩ := hK.exists_bound_of_continuousOn
    (hρc.inv₀ fun x => (hρ x).ne').continuousOn
  obtain ⟨Cr, hCr⟩ := hK.exists_bound_of_continuousOn hρc.continuousOn
  obtain ⟨Ch, hCh0, hCh⟩ := exists_opNormLe_of_continuous hK hhc
  have hCr' : ∀ y ∈ closure B, st.fields.rho y ≤ max Cr 0 := fun y hy => by
    have := hCr y hy
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hC1 : 0 < max Ci 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hρlow : ∀ y ∈ closure B, (max Ci 1)⁻¹ ≤ st.fields.rho y := fun y hy => by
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

/-- Off `𝒰_n`, `|a_n - Id| ≤ 2 c_eff` for the gauged coefficient (Section 11, `e.ellipticity.sk` and
`(H3)`). -/
theorem stage_coeff_near_identity (hd : 0 < d) {p : ConstructionParams d} {n : ℕ}
    {st : State d} {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam)
    (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels →
      OpNormLe (gaugedCoeff ω.a st.fields.rho st.fields.h x - 1) (2 * p.K.cEff) := by
  have hE := p.K.cEff_pos
  have hE1 := p.K.cEff_le
  filter_upwards [hω.ae_isEllipticMatrix hΛ1, hH3] with x hax hh3 hxU
  have hA : OpNormLe (ω.a x - 1) (p.K.cEff / 8) :=
    opNormLe_sub_one_of_isEllipticMatrix hax hΛ (p.K.c0_le.trans (by norm_num)) (by positivity)
      (by have := p.K.c0_le_cEff; nlinarith [p.K.cEff_pos])
  have hh := hh3 hxU
  set ρ := st.fields.rho x with hρ
  have h2 : (0 : ℝ) ≤ 2 ^ (-((n : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
  have h5 : 0 ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 1)) := mul_nonneg hE.le h2
  have hbound : 0 ≤ p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |ρ - 1| := by
    have h0 := hh (basisVec (⟨0, hd⟩ : Fin d))
    rw [vecEuclideanNorm_basisVec, mul_one] at h0
    exact (vecEuclideanNorm_nonneg _).trans h0
  have hr1 : |ρ - 1| ≤ p.K.cEff / 2 := by linarith only [hbound, h5]
  have hρle : ρ ≤ 2 := by
    have := (abs_le.mp hr1).2
    linarith only [this, hE1]
  have hρ0 : 0 ≤ ρ := by
    have := (abs_le.mp hr1).1
    linarith only [this, hE1]
  have hid : gaugedCoeff ω.a st.fields.rho st.fields.h x - 1 =
      ρ • (ω.a x - 1) + (ρ - 1) • (1 : Mat d) + -st.fields.h x := by
    simp only [gaugedCoeff]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
    ring
  rw [hid]
  have hb1 : OpNormLe (ρ • (ω.a x - 1)) (ρ * (p.K.cEff / 8)) := by
    have := hA.smul ρ
    rwa [abs_of_nonneg hρ0] at this
  have hb2 : OpNormLe ((ρ - 1) • (1 : Mat d)) |ρ - 1| := opNormLe_smul_one _
  have hb3 : OpNormLe (-st.fields.h x)
      (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |ρ - 1|) := OpNormLe.neg hh
  refine ((hb1.add hb2).add hb3).mono ?_
  nlinarith only [hρle, hE, hE1, h5, hρ0]

private theorem removedSet_subset_dilated (p : ConstructionParams d) (n : ℕ) (H : Set (Label d)) :
    removedSet p n H ⊆ ballsSet (dilatedBalls p n H ⟨0 % 8, Nat.mod_lt _ (by decide)⟩) := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_ballsUnion_iff.mp hx
  exact mem_iUnion₂_of_mem (show B.toLabel ∈
    dilatedBalls p n H ⟨0 % 8, Nat.mod_lt _ (by decide)⟩ from
      ⟨B, (by simpa [wBalls, enlargementPhases] using hB), rfl⟩) hxB

/-- **The premises of `l.patch` at a selected hole** (Section 11): `PatchHyp` for the stage data
`(a, ρ_n, h_n)` on the hole `D`, `ρ_n ≥ r^{-δ₁}` on `D`, for the triple `(𝒲_0, 𝒲_1, 𝒲_2)`. -/
theorem patchHyp_of_state (hd : 3 ≤ d) {p : ConstructionParams d} {C : ℝ} (hC : 1 ≤ C)
    {n : ℕ} {st : State d} {ω : Realization d} {D : Hole d}
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hrep : st.fields.IsRepresentative) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hDo : IsOpen D.carrier) (hR : 0 < D.rootRadius)
    (hDρ : ∀ x ∈ D.carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ st.fields.rho x) :
    PatchHyp p C n st.labels 0 D ω.a st.fields.rho st.fields.drho st.fields.h st.fields.dh := by
  have hd0 : 0 < d := by omega
  have hBo : IsOpen (eBall D.rootCenter (1.8 * D.rootRadius)) :=
    Foundations.HarnackCore.isOpen_eBall _ (by linarith only [hR])
  have hBb : Bornology.IsBounded (eBall D.rootCenter (1.8 * D.rootRadius)) :=
    (Foundations.HarnackCore.eBall_closure_compact D.rootCenter
      (by linarith only [hR] : 0 < 1.8 * D.rootRadius)).isBounded.subset subset_closure
  obtain ⟨hM, hμ⟩ := stage_coeff_bounded_coercive hBo hBb hω hΛ1 hrep.1 hrep.2.1 hρ hskew
  have hclose := stage_coeff_near_identity hd0 hω hΛ1 hΛ hH3
  unfold PatchHyp
  dsimp only
  refine ⟨hω.1.mono_measure Measure.restrict_le_self, ?_, stage_rho_w1p hBo hBb hrep, hrep.1, hρ,
    stage_h_w1p hBo hBb hrep, hskew, hM, hμ, ?_, ?_⟩
  · refine ae_restrict_of_ae (hω.2.1.mono fun x hx ξ => ⟨(hx ξ).1, ?_⟩)
    refine le_trans ?_ (hx ξ).2
    have hΛpos : 0 < p.Lam := lt_of_lt_of_le one_pos hΛ1
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hΛpos hΛ) (vecNormSq_nonneg ξ)
  · filter_upwards [ae_restrict_of_ae (hω.ae_isEllipticMatrix hΛ1),
      ae_restrict_mem hDo.measurableSet] with x ha hx ξ
    rw [vecDot_symmPart_matVecMul]
    refine le_trans ?_ (gauged_coercive (hρ x) (by
      have := ha.coercive ξ
      rwa [one_mul] at this) (hskew x))
    have h1 : (2 * C)⁻¹ * p.S.r n ^ (-(p.K.delta1 p.α)) ≤ st.fields.rho x := by
      refine le_trans ?_ (hDρ x hx)
      have hpos : 0 < p.S.r n ^ (-(p.K.delta1 p.α)) := by
        have : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
        positivity
      have : (2 * C)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hC])
      exact mul_le_of_le_one_left hpos.le this
    exact mul_le_mul_of_nonneg_right h1 (vecNormSq_nonneg ξ)
  · filter_upwards [ae_restrict_of_ae hclose,
      ae_restrict_mem (hBo.measurableSet.diff (isOpen_biUnion fun β _ =>
        Foundations.ConstitutiveCore.isOpen_eBall β.center β.radius).measurableSet)]
      with x hx hxm
    exact hx fun hxU => hxm.2 (removedSet_subset_dilated p n st.labels hxU)

end IsotropicDrift.Construction

end
