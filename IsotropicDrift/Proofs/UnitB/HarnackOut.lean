/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UnitB.HarnackCenter
public import IsotropicDrift.Foundations.UnitCore.CoefficientExtension
import IsotropicDrift.Proofs.UnitB.HarnackAlg
import IsotropicDrift.Proofs.UnitB.HarnackGeom

/-!
# The Harnack inequality for the extended harmonic functions (Section 13)

Harnack's inequality for `v ∈ H¹(V)` harmonic with respect to `extendAdjointCoefficient Ω a`, on balls
`V = B_{0.8 D}(x)`, with the drift `b = 0`.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.UnitCore Foundations.RoughDrift

variable {d : ℕ}

/-- Core of the exterior input: zero drift, coefficient given on the ball. -/
theorem harnack_out_core {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α} {CH : ℝ}
    (hS : HarnackAt CH S) {n : ℕ} {old : Set (Label d)} (hold : IsAdmissibleHierarchy S n old)
    {x : Vec d} {s : ℝ} (hs : 0 < s) {V : Set (Vec d)} (hV : V = eBall x (2 * s))
    {A : CoeffField d} {lam M : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hmeas : AEStronglyMeasurable A (volumeOn V))
    (hM : ∀ᵐ w ∂volumeOn V, matOpNorm (A w) ≤ M)
    (hEll : ∀ᵐ w ∂volumeOn V, ∀ ξ, lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (A w)) ξ))
    (hSharp : ∀ᵐ w ∂volumeOn V, w ∈ (closure (ballUnion 1.60 old))ᶜ → matOpNorm (A w) ≤ 2 ∧
      ∀ ξ, 1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (A w)) ξ))
    (hrad : ∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty →
      β.radius ≤ s / 10 ^ 3)
    (v : H1Function V) (hpos : ∀ᵐ w ∂volumeOn V, 0 < v w)
    (hsol : IsWeakDivergenceFormHarmonicOn (fun w => (A w).transpose) V v) :
    ∃ lo hi : ℝ, hi - lo ≤ CH ∧
      ∀ᵐ w ∂volume.restrict (eBall x (s / 2)), lo ≤ Real.log (v w) ∧ Real.log (v w) ≤ hi := by
  subst hV
  have hzero : vecEuclideanNorm (0 : Vec d) = 0 := by
    simp [vecEuclideanNorm, vecNormSq, vecDot]
  have hv0 : ∀ y : Vec d, vecDot (0 : Vec d) y = 0 := fun y => by simp [vecDot]
  have hsol' : IsWeakDivergenceFormSolutionOn (fun w => (A w).transpose) (eBall x (2 * s)) v 0
      (fun w => v w • (fun _ => (0 : Vec d)) w) := by
    have e : (fun w => v w • (fun _ => (0 : Vec d)) w) = 0 := funext fun w => smul_zero _
    rw [e]
    exact hsol
  obtain ⟨lo, hi, hband, hlog⟩ := hS n old hold x s hs hrad lam hlam hlam1 A (fun _ => 0) v
    hmeas ⟨M, hM⟩ hEll hSharp (fun i => by simp) hpos hsol' 0 0 le_rfl le_rfl
    (by simp [hzero, avgLpNorm]) (by simp [avgLpNorm, hv0])
  refine ⟨lo, hi, ?_, hlog⟩
  simpa using hband

theorem harnack_extendAdjointCoefficient_transpose_of_mem {Ω : Set (Vec d)} {a : CoeffField d} {w : Vec d}
    (hw : w ∈ Ω) : (extendAdjointCoefficient Ω a w).transpose = a w := by
  rw [extendAdjointCoefficient_of_mem hw, Matrix.transpose_transpose]

theorem harnack_extendAdjointCoefficient_of_notMem {Ω : Set (Vec d)} {a : CoeffField d} {w : Vec d}
    (hw : w ∉ Ω) : extendAdjointCoefficient Ω a w = 1 := by
  classical
  unfold extendAdjointCoefficient
  rw [piecewise_eq_of_notMem Ω _ _ hw]

/-- Third Harnack input of `unit_trace_core`. -/
@[expose] def HarnackOutStmt {K : DimensionalConstants d} {α : ℝ} (CH : ℝ)
    (S : ScaleParameters K α) : Prop :=
  ∀ n : ℕ, ∀ old : Set (Label d), IsAdmissibleHierarchy S n old →
    ∀ (z : Vec d) (R : ℝ), 0 < R →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ →
      AEStronglyMeasurable a (volumeOn (euclideanBall z (2 * R))) →
      (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)),
        ∀ ξ, vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ) →
      (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)),
        ∀ ξ, κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
      (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)), x ∉ ballUnion 1.60 old → ∀ ξ,
        (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
    ∀ Ω : Set (Vec d), MeasurableSet Ω → Ω ⊆ euclideanBall z (2 * R) →
    ∀ x ∈ euclideanBall z (2 * R), ∀ D : ℝ, 0 < D → D ≤ 4 * R →
      let V := euclideanBall x (0.8 * D)
      let aExt := extendAdjointCoefficient Ω a
      (∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.0004 * D) →
      ∀ v : H1Function V, IsWeakDivergenceFormHarmonicOn aExt V v →
        (∀ᵐ w ∂volumeOn V, 0 < v w) →
        ∃ lo hi, hi - lo ≤ CH ∧
          ∀ᵐ w ∂volumeOn (euclideanBall x (0.2 * D)), Real.log (v w) ∈ Icc lo hi

theorem harnack_out {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α} {CH : ℝ}
    (hS : HarnackAt CH S) : HarnackOutStmt CH S := by
  intro n old hold z R hR a κ M hκ ha hM hEll hSharp Ω hΩ hΩW x hx D hD hD4
    V aExt hrad v hharm hpos
  have hR2 : 0 < 2 * R := by positivity
  have hWB : euclideanBall z (2 * R) ⊆ euclideanBall z (8 * R) :=
    euclideanBall_mono hR2.le (by linarith)
  have haB := isBoundedCoercive_of ha hM hEll
  have haExt := isBoundedCoercive_piecewise_transpose hΩ hΩW (hΩW.trans hWB) haB
  have haT := isBoundedCoercive_transpose haExt
  have hVB : V ⊆ euclideanBall z (8 * R) := by
    intro w hw
    have hw1 : vecEuclideanNorm (w - x) < 0.8 * D :=
      (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hw
    have hx1 : vecEuclideanNorm (x - z) < 2 * R :=
      (mem_euclideanBall_iff_vecEuclideanNorm_lt hR2).mp hx
    have h := vecEuclideanNorm_add_le (w - x) (x - z)
    rw [show (w - x) + (x - z) = w - z by abel] at h
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)]
    linarith
  have hmono := Measure.restrict_mono_set volume hVB
  set A : CoeffField d := fun w => (aExt w).transpose with hAdef
  have hs : 0 < 0.4 * D := by positivity
  have hVeq : V = eBall x (2 * (0.4 * D)) := by
    show euclideanBall x (0.8 * D) = _
    rw [harnack_euclideanBall_eq_eBall (by positivity)]
    congr 1
    ring
  have hSh : ∀ᵐ w ∂volume, w ∈ euclideanBall z (2 * R) → w ∉ ballUnion 1.60 old → ∀ ξ,
      (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a w) ξ) ∧
      vecEuclideanNorm (matVecMul (a w) ξ) ≤ 2 * vecEuclideanNorm ξ :=
    (ae_restrict_iff' (isOpen_euclideanBall z (2 * R)).measurableSet).1 hSharp
  have hSharpV : ∀ᵐ w ∂volumeOn V, w ∈ (closure (ballUnion 1.60 old))ᶜ → matOpNorm (A w) ≤ 2 ∧
      ∀ ξ, 1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (A w)) ξ) := by
    filter_upwards [ae_restrict_of_ae (s := V) hSh] with w hw hmem
    by_cases hΩw : w ∈ Ω
    · have hA : A w = a w := harnack_extendAdjointCoefficient_transpose_of_mem hΩw
      have h := hw (hΩW hΩw) (fun h => hmem (subset_closure h))
      rw [hA]
      exact ⟨harnack_matOpNorm_le_of (by norm_num) fun ξ => (h ξ).2,
        fun ξ => by rw [harnack_vecDot_symmPart]; exact (h ξ).1⟩
    · have hA : A w = 1 := by
        simp only [hAdef, aExt]
        rw [harnack_extendAdjointCoefficient_of_notMem hΩw, Matrix.transpose_one]
      rw [hA]
      exact ⟨harnack_matOpNorm_le_of (by norm_num) fun ξ => by
          rw [harnack_matVecMul_one']; linarith [vecEuclideanNorm_nonneg ξ],
        fun ξ => by
          rw [harnack_vecDot_symmPart, harnack_matVecMul_one']
          change 1 / 2 * vecNormSq ξ ≤ vecNormSq ξ
          linarith [vecNormSq_nonneg ξ]⟩
  have hAm : AEStronglyMeasurable A (volumeOn V) := by
    have : AEMeasurable (fun w i j => A w i j) (volumeOn V) :=
      aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
        ((haT.meas i j).mono_measure hmono).aemeasurable
    have h2 : AEStronglyMeasurable (fun w i j => A w i j) (volumeOn V) :=
      this.aestronglyMeasurable
    exact h2
  have hbV : ∀ᵐ w ∂volumeOn V, matOpNorm (A w) ≤ max (max M 0) 1 := by
    have h : ∀ᵐ w ∂volumeOn V, ∀ ξ, vecEuclideanNorm (matVecMul (A w) ξ) ≤
        max (max M 0) 1 * vecEuclideanNorm ξ := ae_mono hmono haT.bound
    exact h.mono fun w hw => harnack_matOpNorm_le_of (le_max_of_le_right zero_le_one) hw
  have hcV : ∀ᵐ w ∂volumeOn V, ∀ ξ, min κ 1 * vecNormSq ξ ≤
      vecDot ξ (matVecMul (symmPart (A w)) ξ) := by
    have h : ∀ᵐ w ∂volumeOn V, ∀ ξ, min κ 1 * vecNormSq ξ ≤ vecDot ξ (matVecMul (A w) ξ) :=
      ae_mono hmono haT.coercive
    exact h.mono fun w hw ξ => by rw [harnack_vecDot_symmPart]; exact hw ξ
  have e : (fun w => (A w).transpose) = aExt := funext fun w => Matrix.transpose_transpose _
  obtain ⟨lo, hi, hband, hlog⟩ := harnack_out_core hS hold hs hVeq (A := A) (lam := min κ 1)
    (M := max (max M 0) 1) (lt_min hκ one_pos) (min_le_right _ _)
    hAm hbV hcV
    hSharpV (fun β hβ hne => by have := hrad β hβ hne; linarith) v hpos
    (by rw [e]; exact hharm)
  refine ⟨lo, hi, hband, ?_⟩
  rw [harnack_euclideanBall_eq_eBall (x := x) (r := 0.2 * D) (by positivity)]
  have e2 : 0.4 * D / 2 = 0.2 * D := by ring
  rw [e2] at hlog
  exact hlog

end IsotropicDrift.Construction

end
