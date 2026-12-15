/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UnitB.HarnackCenter
public import PDEFoundation.PDE.WeakDivergenceForm
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.UnitB.HarnackAlg
import IsotropicDrift.Proofs.UnitB.HarnackGeom
import IsotropicDrift.Proofs.UnitB.HarnackRescale

/-!
# The local Harnack inequality near every point (Section 13)

After removing the constant skew part of the coefficient and dividing by `b`, the coefficient is
within `cEff / 2` of the identity, and the equation falls under `t.harnack` with the empty
hierarchy.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem harnack_eLpNorm_scaled_norm_le {V : Set (Vec d)} {c N : ℝ} (hc : 0 < c) {D : Vec d → Vec d}
    {bN : ℝ} (hDN : avgLpNorm (2 * d : ℕ) V (fun w => vecEuclideanNorm (D w)) ≤
      ENNReal.ofReal bN) (hN : c * bN = N) :
    avgLpNorm (2 * d : ℕ) V (fun w => vecEuclideanNorm (c • D w)) ≤ ENNReal.ofReal N := by
  have hfun : (fun w => vecEuclideanNorm (c • D w)) =
      c • (fun w => vecEuclideanNorm (D w)) := by
    funext w
    simp [vecEuclideanNorm_smul, abs_of_pos hc]
  rw [hfun]
  unfold avgLpNorm at hDN ⊢
  rw [eLpNorm_const_smul, ← hN, ENNReal.ofReal_mul hc.le]
  rw [Real.enorm_eq_ofReal hc.le]
  exact mul_le_mul_right hDN _

/-- Near-identity coefficient: the core of the local Harnack input. -/
theorem harnack_near_core {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α} {CH : ℝ}
    (hS : HarnackAt CH S) {cEff : ℝ} (hce : cEff ≤ 1) {W : Set (Vec d)} {a : CoeffField d}
    (ha : AEStronglyMeasurable a (volumeOn W)) {x : Vec d} {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    {k : Mat d} (hk : k.transpose = -k) {V : Set (Vec d)} (hV : V = eBall x (2 * s))
    (hVW : V ⊆ W)
    (hcl : ∀ᵐ w ∂volumeOn V, ∀ ξ, vecEuclideanNorm (matVecMul (a w - b • (1 + k)) ξ) ≤
      (cEff / 2) * b * vecEuclideanNorm ξ)
    {N₁ : ℝ} (hN₁ : 0 ≤ N₁) (v : H1Function V) (D : Vec d → Vec d)
    (hD : ∀ i : Fin d, MemLp (fun w => D w i) (2 * d : ℕ) (volumeOn V))
    (hDN : avgLpNorm (2 * d : ℕ) V (fun w => vecEuclideanNorm (D w)) ≤ ENNReal.ofReal (b * N₁))
    (hpos : ∀ᵐ w ∂volumeOn V, 0 < v w)
    (hsol : IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) V v 0
      (fun w => v w • D w)) :
    ∃ lo hi : ℝ, hi - lo ≤ CH * (1 + s * N₁) ∧
      ∀ᵐ w ∂volume.restrict (eBall x (s / 2)), lo ≤ Real.log (v w) ∧ Real.log (v w) ≤ hi := by
  subst hV
  set c : ℝ := 1 / b with hc
  have hcpos : 0 < c := by positivity
  have hcb : c * b = 1 := by rw [hc]; field_simp
  have hcl' : ∀ᵐ w ∂volumeOn (eBall x (2 * s)), ∀ ξ,
      vecEuclideanNorm (matVecMul (c • a w - k - 1) ξ) ≤ (cEff / 2) * vecEuclideanNorm ξ := by
    filter_upwards [hcl] with w hw ξ
    have e : c • a w - k - 1 = c • (a w - b • (1 + k)) := by
      rw [smul_sub, smul_smul, hcb, one_smul]
      abel
    rw [e, harnack_matVecMul_smul', vecEuclideanNorm_smul, abs_of_pos hcpos]
    calc c * vecEuclideanNorm (matVecMul (a w - b • (1 + k)) ξ)
        ≤ c * ((cEff / 2) * b * vecEuclideanNorm ξ) := mul_le_mul_of_nonneg_left (hw ξ) hcpos.le
      _ = (cEff / 2) * vecEuclideanNorm ξ := by
        have : c * ((cEff / 2) * b * vecEuclideanNorm ξ) =
          (c * b) * ((cEff / 2) * vecEuclideanNorm ξ) := by ring
        rw [this, hcb, one_mul]
  have hsh : ∀ᵐ w ∂volumeOn (eBall x (2 * s)),
      (∀ ξ, vecEuclideanNorm (matVecMul (c • a w - k) ξ) ≤ 2 * vecEuclideanNorm ξ) ∧
      ∀ ξ, 1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (c • a w - k)) ξ) :=
    hcl'.mono fun w hw => harnack_near_identity_sharp (by linarith) hw
  have hDN' : avgLpNorm (2 * d : ℕ) (eBall x (2 * s))
      ((closure (ballUnion 2.10 (∅ : Set (Label d))))ᶜ.indicator fun w =>
        vecEuclideanNorm ((c • D w))) ≤ ENNReal.ofReal N₁ := by
    rw [harnack_ballUnion_empty, closure_empty, compl_empty, indicator_univ]
    exact harnack_eLpNorm_scaled_norm_le hcpos hDN (by rw [← mul_assoc, hcb, one_mul])
  obtain ⟨lo, hi, hband, hlog⟩ := hS 8 ∅ (harnack_isAdmissibleHierarchy_empty S 8) x s hs
    (by simp) (1 / 2) (by norm_num) (by norm_num) (fun w => c • a w - k) (fun w => c • D w) v
    ((ha.mono_measure (Measure.restrict_mono_set volume hVW)).const_smul c |>.sub
      aestronglyMeasurable_const)
    ⟨2, hsh.mono fun w hw => harnack_matOpNorm_le_of (by norm_num) hw.1⟩
    (hsh.mono fun w hw => hw.2)
    (hsh.mono fun w hw _ => ⟨harnack_matOpNorm_le_of (by norm_num) hw.1, hw.2⟩)
    (fun i => (hD i).const_mul c) hpos (harnack_solution_rescale_skew hk c hsol) N₁ 0 hN₁ le_rfl hDN'
    (by
      rw [harnack_ballUnion_empty, closure_empty, compl_empty]
      simp [avgLpNorm])
  refine ⟨lo, hi, ?_, hlog⟩
  simpa using hband

/-- The first Harnack input of `unit_trace_core`: the local Harnack inequality near every point,
for positive solutions with drift `D`, `|D| ≤ |F|`. -/
@[expose] def HarnackNearStmt (d : ℕ) (cEff : ℝ) : Prop :=
  ∀ (W : Set (Vec d)) (a : CoeffField d), AEStronglyMeasurable a (volumeOn W) →
    (∀ x ∈ W, ∃ s b : ℝ, 0 < s ∧ 0 < b ∧ euclideanBall x s ⊆ W ∧
      ∃ k : Mat d, k.transpose = -k ∧
        ∀ᵐ w ∂volumeOn (euclideanBall x s), ∀ ξ,
          vecEuclideanNorm (matVecMul (a w - b • (1 + k)) ξ) ≤
            (cEff / 2) * b * vecEuclideanNorm ξ) →
    ∀ F : Vec d → Vec d, (∀ i : Fin d, MemLp (fun x => F x i) (2 * d : ℕ) (volumeOn W)) →
    ∀ x ∈ W, ∃ s C₀ : ℝ, 0 < s ∧ euclideanBall x (2 * s) ⊆ W ∧
      ∀ (v : H1Function (euclideanBall x (2 * s))) (D : Vec d → Vec d),
        (∀ i : Fin d, MemLp (fun w => D w i) (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))) →
        (∀ᵐ w ∂volumeOn (euclideanBall x (2 * s)), vecEuclideanNorm (D w) ≤ vecEuclideanNorm (F w)) →
        (∀ᵐ w ∂volumeOn (euclideanBall x (2 * s)), 0 < v w) →
        IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) (euclideanBall x (2 * s))
          v 0 (fun w => v w • D w) →
        ∃ lo hi, hi - lo ≤ C₀ ∧
          ∀ᵐ w ∂volumeOn (euclideanBall x (s / 2)), Real.log (v w) ∈ Icc lo hi

theorem harnack_near {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α} {CH : ℝ}
    (hS : HarnackAt CH S) (hce : K.cEff ≤ 1) : HarnackNearStmt d K.cEff := by
  intro W a ha hcoef F hF x hx
  obtain ⟨sE, b, hsE, hb, hsub, k, hk, hcl⟩ := hcoef x hx
  obtain ⟨s, rfl⟩ : ∃ s, sE = 2 * s := ⟨sE / 2, by ring⟩
  have hs : 0 < s := by linarith
  have hVeq := harnack_euclideanBall_eq_eBall (x := x) hsE
  have hFV : ∀ i, MemLp (fun w => F w i) (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s))) :=
    fun i => (hF i).mono_measure (Measure.restrict_mono_set volume hsub)
  have hexp : ((2 * d : ℕ) : ℝ≥0∞) = Foundations.RoughDrift.driftExponent d := by
    rw [Foundations.RoughDrift.driftExponent, ← ENNReal.ofReal_natCast]
    push_cast
    ring_nf
  have hFM := Foundations.RoughDrift.memDriftLpOn_of_components hFV
  have hA : avgLpNorm (2 * d : ℕ) (euclideanBall x (2 * s))
      (fun w => vecEuclideanNorm (F w)) < ∞ :=
    harnack_avgLpNorm_lt_top_of_memLp (volume_euclideanBall_pos x hsE) (hexp ▸ hFM.2)
  set A := avgLpNorm (2 * d : ℕ) (euclideanBall x (2 * s)) (fun w => vecEuclideanNorm (F w))
    with hAdef
  have hN₁ : 0 ≤ A.toReal / b := div_nonneg ENNReal.toReal_nonneg hb.le
  refine ⟨s, CH * (1 + s * (A.toReal / b)), hs, hsub, ?_⟩
  intro v D hD hDF hpos hsol
  have hDN : avgLpNorm (2 * d : ℕ) (euclideanBall x (2 * s)) (fun w => vecEuclideanNorm (D w)) ≤
      ENNReal.ofReal (b * (A.toReal / b)) := by
    rw [mul_div_cancel₀ _ hb.ne', ENNReal.ofReal_toReal hA.ne]
    rw [hAdef]
    unfold avgLpNorm
    refine eLpNorm_mono_ae (f := fun w => vecEuclideanNorm (D w))
      (g := fun w => vecEuclideanNorm (F w))
      ((Foundations.RoughDrift.memDriftLpOn_of_components hD).2.aestronglyMeasurable.smul_measure _)
      ?_
    exact Measure.ae_smul_measure (hDF.mono fun w hw => by
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
        Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]; exact hw) _
  have := harnack_near_core hS hce ha hs hb hk hVeq hsub hcl hN₁ v D hD hDN hpos hsol
  rw [harnack_euclideanBall_eq_eBall (x := x) (r := s / 2) (by positivity)]
  exact this

end IsotropicDrift.Construction

end
